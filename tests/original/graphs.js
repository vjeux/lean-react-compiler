// Writes down what React Compiler makes of each function after each of its passes, for `lake exe react-compiler-check original <output>`.
//
//   node tests/original/graphs.js <compiler> <inputs> <output>
//
// <compiler> is the file that one gets React Compiler from: node_modules/babel-plugin-react-compiler/dist/index.js, or that of a build of React's sources. @babel/core is taken from there, too.
// <inputs> is a directory of modules. React Compiler's own are in compiler/packages/babel-plugin-react-compiler/src/__tests__/fixtures/compiler of React's sources.
// <output> gets one file of JSON for each of them.

const fs = require('fs'), path = require('path');
const [compiler, inputs, output] = process.argv.slice(2).map(p => path.resolve(p));
const babel = require(require.resolve('@babel/core', {paths: [path.dirname(compiler), process.cwd()]}));
const {default: plugin, parseConfigPragmaForTests} = require(compiler);

// ---- variables ----

// What is known of the variables of the function that is being written down.
let vars = new Map();
// The scope whose range a variable has. Two that were put into one scope at first share it for good.
let owners = new Map();

function variable(i) {
  vars.set(i.id, i);
  if (i.scope && !owners.has(i.scope.range)) owners.set(i.scope.range, i.scope.id);
  return i;
}
const span = l => typeof l === 'symbol' || l == null ? [0, 0] : l.loc != null ? [l.loc.start.index, l.loc.end.index] : l.start?.index !== undefined ? [l.start.index, l.end.index] : [0, 0];
const ident = i => i == null ? null : [variable(i).id, i.declarationId, '', 0, 0, 0];
const place = x => x == null ? null : [variable(x.identifier).id, x.identifier.declarationId, x.effect.startsWith('<') ? '' : x.effect, x.reactive ? 1 : 0, ...span(x.loc)];

function signature(env, t) {
  const s = env.getFunctionSignature(t);
  return s == null ? '' : '{' + [s.positionalParams.join(' '), s.restParam ?? '', s.calleeEffect, s.returnValueKind, s.hookKind ?? ''].join(',') + '}';
}
function type(env, t, depth = 0) {
  switch (t.kind) {
    case 'Primitive': case 'Poly': case 'ObjectMethod': case 'Type': return t.kind;
    case 'Object': return 'Object ' + (t.shapeId == null ? '' : t.shapeId.startsWith('<') ? '?' : t.shapeId);
    case 'Function': return (t.isConstructor ? 'new ' : '') + 'Function' + signature(env, t) + '(' + (depth > 9 ? '...' : type(env, t.return, depth + 1)) + ')';
    case 'Phi': return 'Phi[' + (depth > 9 ? '...' : t.operands.map(o => type(env, o, depth + 1)).join(', ')) + ']';
    default: return t.kind;
  }
}

// ---- what an instruction does with its values ----

function effect(e) {
  const id = x => x.identifier.id;
  switch (e.kind) {
    case 'Create': return `create ${id(e.into)} ${e.value} ${e.reason}`;
    case 'CreateFunction': return `function ${id(e.into)} [${e.captures.map(id).join(' ')}]`;
    case 'Apply': return `apply ${id(e.receiver)} ${id(e.function)} [${e.args.map(a => a.kind === 'Hole' ? '_' : a.kind === 'Spread' ? '...' + id(a.place) : id(a)).join(' ')}] ${id(e.into)}`;
    case 'Freeze': return `freeze ${id(e.value)} ${e.reason}${e.alreadyFrozen ? ' again' : ''}`;
    case 'Mutate': case 'MutateConditionally': case 'MutateTransitive': case 'MutateTransitiveConditionally': return `${e.kind} ${id(e.value)}`;
    case 'MutateFrozen': case 'MutateGlobal': case 'Impure': case 'Render': return `${e.kind} ${id(e.place)}`;
    default: return `${e.kind} ${id(e.from)} ${id(e.into)}`;
  }
}

// ---- instructions ----

const number = v => typeof v === 'number' ? (Object.is(v, -0) ? '-0' : String(v)) : v;
function argument(a, shape, args) {
  if (a.kind === 'Identifier') { shape.push('.'); args.push(place(a)); }
  else if (a.kind === 'Spread') { shape.push('...'); args.push(place(a.place)); }
  else shape.push('hole');
}
function pattern(p) {
  const shape = [], targets = [];
  if (p.kind === 'ArrayPattern') { for (const i of p.items) argument(i, shape, targets); return ['array', shape, targets]; }
  for (const q of p.properties) {
    if (q.kind === 'Spread') { shape.push('...'); targets.push(place(q.place)); }
    else { shape.push(q.key.kind === 'computed' ? 'computed' : 'name ' + q.key.name); targets.push(place(q.place)); }
  }
  return ['object', shape, targets];
}
// The kind, then what it is beside its operands, and the operands.
function instruction(v) {
  const op = (kind, shape, args, more) => ({op: kind, shape: shape.map(String), args, ...more});
  const shape = [], args = [];
  switch (v.kind) {
    case 'LoadLocal': return {load: place(v.place)};
    case 'StoreLocal': return {store: v.lvalue.kind, to: place(v.lvalue.place), from: place(v.value)};
    case 'DeclareLocal': return {declare: v.lvalue.kind, to: place(v.lvalue.place)};
    case 'DeclareContext': return op(v.kind, [v.lvalue.kind], [place(v.lvalue.place)]);
    case 'LoadContext': return op(v.kind, [], [place(v.place)]);
    case 'StoreContext': return op(v.kind, [v.lvalue.kind], [place(v.lvalue.place), place(v.value)]);
    case 'PrefixUpdateContext': case 'PostfixUpdateContext': return op(v.kind, [v.operation], [place(v.lvalue)]);
    case 'PrefixUpdateLocal': case 'PostfixUpdateLocal': return op(v.kind, [v.operation], [place(v.value)], {targets: [place(v.lvalue)]});
    case 'Destructure': { const [kind, s, targets] = pattern(v.lvalue.pattern); return op(v.kind, [kind, ...s], [place(v.value)], {kind: v.lvalue.kind, targets}); }
    case 'Primitive': return op(v.kind, [v.value === null ? 'null' : typeof v.value, number(v.value)], []);
    case 'JSXText': return op(v.kind, [v.value], []);
    case 'BinaryExpression': return op(v.kind, [v.operator], [place(v.left), place(v.right)]);
    case 'UnaryExpression': return op(v.kind, [v.operator], [place(v.value)]);
    case 'NewExpression': case 'CallExpression': args.push(place(v.callee)); for (const x of v.args) argument(x, shape, args); return op(v.kind, shape, args);
    case 'MethodCall': args.push(place(v.receiver), place(v.property)); for (const x of v.args) argument(x, shape, args); return op(v.kind, shape, args);
    case 'TypeCastExpression': case 'Await': return op(v.kind, [], [place(v.value)]);
    case 'JsxExpression':
      if (v.tag.kind === 'Identifier') { shape.push('.'); args.push(place(v.tag)); } else shape.push(v.tag.name);
      for (const x of v.props) { if (x.kind === 'JsxAttribute') { shape.push(x.name); args.push(place(x.place)); } else { shape.push('...'); args.push(place(x.argument)); } }
      for (const x of v.children ?? []) args.push(place(x));
      return op(v.kind, shape, args);
    case 'JsxFragment': return op(v.kind, [], v.children.map(place));
    case 'ObjectExpression':
      for (const q of v.properties) {
        if (q.kind === 'Spread') { shape.push('...'); args.push(place(q.place)); continue; }
        if (q.key.kind === 'computed') args.push(place(q.key.name));
        shape.push(q.key.kind === 'computed' ? 'computed' : 'name ' + q.key.name);
        args.push(place(q.place));
      }
      return op(v.kind, shape, args);
    case 'ArrayExpression': for (const x of v.elements) argument(x, shape, args); return op(v.kind, shape, args);
    case 'ObjectMethod': case 'FunctionExpression': return op(v.kind, [], v.loweredFunc.func.context.map(place), {function: graph(v.loweredFunc.func)});
    case 'RegExpLiteral': return op(v.kind, [v.pattern, v.flags], []);
    case 'MetaProperty': return op(v.kind, [v.meta, v.property], []);
    case 'PropertyStore': return op(v.kind, [v.property, typeof v.property], [place(v.object), place(v.value)]);
    case 'PropertyLoad': case 'PropertyDelete': return op(v.kind, [v.property, typeof v.property], [place(v.object)]);
    case 'ComputedStore': return op(v.kind, [], [place(v.object), place(v.property), place(v.value)]);
    case 'ComputedLoad': case 'ComputedDelete': return op(v.kind, [], [place(v.object), place(v.property)]);
    case 'LoadGlobal': return op(v.kind, [v.binding.kind, v.binding.name, v.binding.module ?? '', v.binding.imported ?? ''], []);
    case 'StoreGlobal': return op(v.kind, [v.name], [place(v.value)]);
    case 'TaggedTemplateExpression': return op(v.kind, [v.value.raw], [place(v.tag)]);
    case 'TemplateLiteral': return op(v.kind, v.quasis.map(q => q.cooked === undefined ? q.raw : q.cooked), v.subexprs.map(place));
    case 'GetIterator': return op(v.kind, [], [place(v.collection)]);
    case 'IteratorNext': return op(v.kind, [], [place(v.iterator), place(v.collection)]);
    case 'NextPropertyOf': return op(v.kind, [], [place(v.value)]);
    case 'StartMemoize': {
      const deps = v.deps ?? [], at = l => l == null ? '' : span(l).join(' ');
      return op(v.kind, [v.manualMemoId, at(v.depsLoc), ...deps.map(d => [d.root.kind === 'Global' ? 'outside ' + d.root.identifierName : d.root.constant ? 'constant' : 'variable', at(d.loc), ...d.path.map(p => (p.optional ? '?' : '.') + p.property)].join('\n'))],
        deps.filter(d => d.root.kind === 'NamedLocal').map(d => place(d.root.value)));
    }
    case 'FinishMemoize': return op(v.kind, [v.manualMemoId], [place(v.decl)]);
    default: return op(v.kind, [], []);
  }
}

// ---- graphs ----

const scope = s => ({id: s.id, start: s.range.start, end: s.range.end,
  dependencies: [...s.dependencies].map(d => [ident(d.identifier), d.path.map(q => [String(q.property), q.optional])]), declarations: [...s.declarations].map(([, d]) => [ident(d.identifier), d.scope.id]),
  reassignments: [...s.reassignments].map(ident), earlyReturn: s.earlyReturnValue ? [ident(s.earlyReturnValue.value), s.earlyReturnValue.label] : null, merged: [...s.merged]});
const params = f => f.params.map(x => x.kind === 'Identifier' ? [place(x), false] : [place(x.place), true]);
function terminal(t) {
  const r = {kind: t.kind, id: t.id};
  for (const k of ['fallthrough', 'block', 'consequent', 'alternate', 'loop', 'update', 'init', 'continuation', 'handler', 'optional', 'variant', 'returnVariant']) if (t[k] != null) r[k] = t[k];
  if (t.test !== undefined) r.test = typeof t.test === 'number' ? t.test : place(t.test);
  for (const k of ['value', 'handlerBinding']) if (t[k] != null) r[k] = place(t[k]);
  if (t.cases) r.cases = t.cases.map(c => [place(c.test), c.block]);
  if (t.scope) r.scope = scope(t.scope);
  if (t.effects) r.effects = t.effects.map(effect);
  return r;
}
function graph(f) {
  return {name: f.id, kind: f.fnType, async: f.async, generator: f.generator, params: params(f), context: f.context.map(place), returns: place(f.returns), entry: f.body.entry,
    effects: f.aliasingEffects ? f.aliasingEffects.map(effect) : null,
    blocks: [...f.body.blocks.values()].map(b => ({id: b.id, kind: b.kind, preds: [...b.preds], phis: [...b.phis].map(q => [place(q.place), [...q.operands].map(([p, x]) => [p, place(x)])]),
      instrs: b.instructions.map(i => ({id: i.id, loc: span(i.loc), lvalue: place(i.lvalue), ...instruction(i.value), ...(i.effects ? {effects: i.effects.map(effect)} : {})})), last: terminal(b.terminal)}))};
}

// ---- trees ----

function value(v) {
  switch (v.kind) {
    case 'LogicalExpression': return {logical: v.operator, left: value(v.left), right: value(v.right)};
    case 'ConditionalExpression': return {conditional: value(v.test), yes: value(v.consequent), no: value(v.alternate)};
    case 'SequenceExpression': return {sequence: v.instructions.map(step), value: value(v.value)};
    case 'OptionalExpression': return {optional: v.optional, value: value(v.value)};
    default: return instruction(v);
  }
}
const step = i => ({id: i.id, loc: span(i.loc), lvalue: place(i.lvalue), value: value(i.value)});
const statements = b => b.map(s => {
  if (s.kind === 'instruction') return {instr: step(s.instruction)};
  if (s.kind !== 'terminal') return {[s.kind]: scope(s.scope), body: statements(s.instructions)};
  const t = s.terminal, r = {terminal: t.kind, id: t.id, label: s.label ? [s.label.id, s.label.implicit] : null};
  for (const k of ['target', 'targetKind']) if (t[k] !== undefined) r[k] = t[k];
  for (const k of ['value', 'handlerBinding']) if (t[k] != null) r[k] = place(t[k]);
  if (t.test !== undefined) r.test = t.test.kind === 'Identifier' ? place(t.test) : value(t.test);
  for (const k of ['init', 'update']) if (t[k] != null) r[k] = value(t[k]);
  for (const k of ['loop', 'block', 'consequent', 'handler', 'alternate']) if (t[k] != null) r[k] = statements(t[k]);
  if (t.cases) r.cases = t.cases.map(c => [place(c.test), statements(c.block ?? [])]);
  return r;
});

// ---- all of it ----

function stage(name, kind, f) {
  vars = new Map();
  const made = kind === 'hir' ? {graph: graph(f)} : {tree: {name: f.id, params: params(f), body: statements(f.body)}};
  const known = [...vars.values()].map(i => [i.id, i.declarationId, i.name ? i.name.value : null, type(f.env, i.type), i.mutableRange.start, i.mutableRange.end, owners.get(i.mutableRange) ?? null, i.scope ? i.scope.id : null]);
  return {name, ...made, vars: known, scopes: [...owners].map(([r, id]) => [id, r.start, r.end])};
}
const files = d => fs.readdirSync(d, {withFileTypes: true}).flatMap(e => e.isDirectory() ? files(path.join(d, e.name)) : [path.join(d, e.name)]);
// A complaint: what it is about, the reason, the description, and what is said of which place. A hint has no place.
const complaint = d => [d.category, d.reason, d.description ?? null, d.details ? d.details.map(e => [e.kind === 'hint' ? null : span(e.loc), e.message ?? '']) : [[span(d.loc), d.reason]]];
let written = 0;
const all = files(inputs).filter(f => /\.(js|jsx|ts|tsx)$/.test(f)).sort();
for (const file of all) {
  const source = fs.readFileSync(file, 'utf8'), first = source.split('\n')[0];
  const options = parseConfigPragmaForTests ? parseConfigPragmaForTests(first, {compilationMode: 'all'}) : {compilationMode: 'all'};
  const compile = (environment, panicThreshold, logger) => {
    try {
      babel.transformSync(source, {babelrc: false, configFile: false, filename: file, sourceType: /@script/.test(first) ? 'script' : 'module', code: false, ast: false,
        parserOpts: {plugins: ['jsx', /@flow/.test(first) ? 'flow' : 'typescript'], allowReturnOutsideFunction: true},
        plugins: [[plugin, {...options, panicThreshold, logger, enableReanimatedCheck: false, target: '19', environment}]]});
    } catch {}
  };
  // What stops the compiler before the end is left out as far as possible.
  const environment = {...options.environment, validateHooksUsage: false, validateNoCapitalizedCalls: null, validateNoSetStateInRender: false, validateRefAccessDuringRender: false, validatePreserveExistingMemoizationGuarantees: false};
  const functions = [];
  compile(environment, 'all_errors', {logEvent() {}, debugLogIRs(v) {
    if (v.name === 'EnvironmentConfig') { owners = new Map(); functions.push([]); }
    else if (v.kind === 'hir' || v.kind === 'reactive') { if (!v.name.startsWith('AnalyseFunction ')) functions.at(-1).push(stage(v.name, v.kind, v.value)); }
  }});
  // Once more with all of that, for what it says about each function.
  const says = [];
  compile(options.environment, 'none', {debugLogIRs(v) { if (v.name === 'EnvironmentConfig') says.push([]); }, logEvent(_, e) { if (e.kind === 'CompileError' && says.length) says.at(-1).push(complaint(e.detail)); }});
  const on = options.environment ?? {};
  const config = Object.fromEntries([...Object.entries(environment).filter(([, v]) => typeof v === 'boolean'), ...(environment.customMacros ?? []).map(m => ['customMacros ' + m, true]),
    ...['validateHooksUsage', 'validateRefAccessDuringRender', 'validateNoSetStateInRender', 'enableUseKeyedState'].map(k => [k, on[k] ?? k !== 'enableUseKeyedState']),
    ['validateExhaustiveMemoizationDependencies', on.validateExhaustiveMemoizationDependencies ?? true], ['validateExhaustiveEffectDependencies ' + (on.validateExhaustiveEffectDependencies ?? 'off'), true],
    ['lint', options.outputMode === 'lint'],
    ...(on.validateNoCapitalizedCalls ? ['validateNoCapitalizedCalls', ...on.validateNoCapitalizedCalls.map(n => 'validateNoCapitalizedCalls ' + n)] : []).map(k => [k, true])]);
  // What people see: the text in the file beside the input.
  const stem = file.replace(/\.[^.]*$/, ''), expected = fs.existsSync(stem + '.expect.md') ? fs.readFileSync(stem + '.expect.md', 'utf8').split('## Error\n\n```\n')[1]?.split('\n```\n')[0] : undefined;
  const printed = expected === undefined ? {} : {source, file: path.basename(stem) + '.ts', expected};
  if (functions.some(f => f.length)) { written++; fs.writeFileSync(path.join(output, path.relative(inputs, file).replace(/[\/\\]/g, '__') + '.json'), JSON.stringify({config, functions, says, ...printed})); }
}
console.log(`${all.length} files, ${written} with functions`);
