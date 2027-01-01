import ReactCompiler.Code.Compile

/-!
# Without React

A module whose components need no React (spec 003). The JavaScript of a component stays, with the blocks that it remembers. Each piece of JSX becomes a template and its values:
`jsx("p", { title: a, children: ["Hi ", b] })` is `element(t, [a, b])`, where `t` is `["p", { title: 0 }, ["Hi ", 1]]`, once for the module. `direct/index.js` makes the elements of a template
once, and writes only the values that have changed.

`whyNot` says for which constructs that isn't done yet. It looks at the source, where a component still has its name. Nobody has to trust any of this: whether the page shows the same is decided by
the check of the whole page (spec 003 FR1).
-/

namespace ReactCompiler.Direct

open Facts.Syntax
open Code (Global topsOf compileModule readText Mode Verdict)

/-- Where the code for the page comes from. -/
def runtime : String := "react-compiler/direct"

/-! ## What is JSX -/

def isJsxModule (m : String) : Bool := m == "react/jsx-runtime" || m == "react/jsx-dev-runtime"

/-- A call that JSX became: what is made, its properties, and its key. -/
structure Jsx where
  tag : Expr
  props : Expr
  key : Option Expr

def jsx? (outside : String → Global) : Expr → Option Jsx
  | .call (.name f) false (.expr tag :: .expr props :: more) => match outside f with
    | .importSpecifier _ m x =>
      if !isJsxModule m || !["jsx", "jsxs", "jsxDEV"].contains x then none else match more with
      | [] => some ⟨tag, props, none⟩
      | .expr (.unary .void _) :: _ => some ⟨tag, props, none⟩
      | .expr k :: _ => some ⟨tag, props, some k⟩
      | _ => none
    | _ => none
  | _ => none

/-- The properties of an element, when each has a name that is written out. -/
def named? : List Facts.Syntax.Property → Option (List (String × Expr))
  | [] => some []
  | .value (.name x) e :: ps => (named? ps).map ((x, e) :: ·)
  | .value (.computed (.str x)) e :: ps => (named? ps).map ((Facts.Source.toText x, e) :: ·)
  | _ => none

/-! ## What isn't done yet -/

/-- What `direct/index.js` has of each module of React, under the same name. -/
def has (m : String) : List String :=
  if m == "react" then ["useState", "useReducer", "useRef", "useMemo", "useCallback", "useEffect", "useLayoutEffect", "useInsertionEffect", "useContext", "createContext", "memo", "Fragment",
    "StrictMode", "createElement", "cloneElement", "isValidElement", "Children", "createRef", "forwardRef", "Component", "PureComponent", "useImperativeHandle", "useSyncExternalStore", "useId",
    "useDebugValue", "startTransition", "use", "version"]
  else if m == "react-dom" then ["createPortal", "flushSync", "unstable_batchedUpdates", "version"]
  else if m == "react-dom/client" then ["createRoot"]
  else if m == "react/compiler-runtime" then ["c"]
  else if isJsxModule m then ["jsx", "jsxs", "jsxDEV", "Fragment"]
  else []

def isReact (m : String) : Bool := !(has m).isEmpty

/-! ### Elements, attributes and events

`direct/index.js` has a function for each way in which React DOM writes an attribute, and a module brings only those that it uses. -/

/-- What is the page itself, or has an element class of its own. -/
def isSpecialTag (t : String) : Bool := ["html", "head", "body"].contains t || t.contains '-'

/-- A field whose value React keeps as the component says. -/
def isField (t : String) : Bool := ["input", "textarea", "select"].contains t

def flags : List String := ["allowFullScreen", "async", "autoPlay", "controls", "credentialless", "default", "defer", "disabled", "disablePictureInPicture", "disableRemotePlayback", "formNoValidate",
  "hidden", "inert", "itemScope", "loop", "noModule", "noValidate", "open", "playsInline", "readOnly", "required", "reversed", "scoped", "seamless"]

/-- Attributes of SVG with hyphens in the page, and a few others. -/
def hyphenated : List String := ["acceptCharset", "httpEquiv", "accentHeight", "alignmentBaseline", "arabicForm", "baselineShift", "capHeight", "clipPath", "clipRule", "colorInterpolation",
  "colorInterpolationFilters", "colorProfile", "colorRendering", "dominantBaseline", "enableBackground", "fillOpacity", "fillRule", "floodColor", "floodOpacity", "fontFamily", "fontSize",
  "fontSizeAdjust", "fontStretch", "fontStyle", "fontVariant", "fontWeight", "glyphName", "glyphOrientationHorizontal", "glyphOrientationVertical", "horizAdvX", "horizOriginX", "imageRendering",
  "letterSpacing", "lightingColor", "markerEnd", "markerMid", "markerStart", "maskType", "overlinePosition", "overlineThickness", "paintOrder", "pointerEvents", "renderingIntent", "shapeRendering",
  "stopColor", "stopOpacity", "strikethroughPosition", "strikethroughThickness", "strokeDasharray", "strokeDashoffset", "strokeLinecap", "strokeLinejoin", "strokeMiterlimit", "strokeOpacity",
  "strokeWidth", "textAnchor", "textDecoration", "textRendering", "transformOrigin", "underlinePosition", "underlineThickness", "unicodeBidi", "unicodeRange", "unitsPerEm", "vAlphabetic",
  "vHanging", "vIdeographic", "vMathematical", "vectorEffect", "vertAdvY", "vertOriginX", "vertOriginY", "wordSpacing", "writingMode", "xHeight"]

def withHyphens (x : String) : String := String.ofList (x.toList.flatMap fun c => if c.isUpper then ['-', c.toLower] else [c])

/-- How an attribute gets into the page: what it's called there, the function of `direct/index.js` that writes it, and the one that does something more when the new element is in the page. -/
structure Attribute where
  name : String
  writer : Option String := none
  mount : Option String := none

def attributeOf (x : String) : Attribute :=
  -- React leaves out what can't be the name of an attribute
  if !(x.toList.head?.any fun c => c.isAlpha || c == ':' || c == '_') || x.toList.any fun c => !(c.isAlphanum || ":_.-".toList.contains c) then ⟨x, some "nothing", none⟩
  else if x == "className" then ⟨"class", none, none⟩
  else if x == "htmlFor" then ⟨"for", none, none⟩
  else if x == "tabIndex" then ⟨"tabindex", none, none⟩
  else if x == "crossOrigin" then ⟨"crossorigin", none, none⟩
  else if x == "xmlnsXlink" then ⟨"xmlns:xlink", none, none⟩
  else if x == "selected" then ⟨x, some "chosen", none⟩
  else if flags.contains x then ⟨x, some "flag", none⟩
  else if ["contentEditable", "draggable", "spellCheck", "value", "autoReverse", "externalResourcesRequired", "focusable", "preserveAlpha"].contains x then ⟨x, some "said", none⟩
  else if x == "capture" || x == "download" then ⟨x, some "flagOrText", none⟩
  else if ["cols", "rows", "size", "span"].contains x then ⟨x, some "positive", none⟩
  else if x == "rowSpan" || x == "start" then ⟨x, some "number", none⟩
  else if x == "multiple" || x == "muted" then ⟨x, some "property", none⟩
  else if x == "src" then ⟨x, some "url", some "load"⟩
  else if x == "srcSet" then ⟨x, none, some "loadSet"⟩
  else if ["href", "action", "formAction", "data"].contains x then ⟨x, some "url", none⟩
  else if x == "style" then ⟨x, some "style", none⟩
  else if x == "dangerouslySetInnerHTML" then ⟨x, some "html", none⟩
  else if x == "autoFocus" then ⟨x, some "nothing", some "focus"⟩
  else if ["suppressContentEditableWarning", "suppressHydrationWarning", "defaultValue", "defaultChecked", "innerHTML", "innerText", "textContent"].contains x then ⟨x, some "nothing", none⟩
  else if ["Actuate", "Arcrole", "Href", "Role", "Show", "Title", "Type"].any (x == "xlink" ++ ·) then ⟨"xlink:" ++ (x.drop 5).toString.toLower, some "spaced", none⟩
  else if ["Base", "Lang", "Space"].any (x == "xml" ++ ·) then ⟨"xml:" ++ (x.drop 3).toString.toLower, some "spaced", none⟩
  else if hyphenated.contains x then ⟨withHyphens x, none, none⟩
  else ⟨x, none, none⟩

/-- What a listener needs: nothing but that the root waits for this event, or also that it comes from an element that it doesn't go up from, or a function that makes it out of others. -/
inductive Listens where
  | goesUp (type : String)
  | alone (type : String)
  | by (f : String)

/-- The name without `Capture`. -/
def ofEvent (x : String) : String := if x.endsWith "Capture" && x != "onGotPointerCapture" && x != "onLostPointerCapture" then (x.dropEnd 7).toString else x

def event? (x : String) : Option Listens :=
  let x := ofEvent x
  let type := (x.drop 2).toString.toLower
  if x == "onChange" then some (.by "forms")
  else if x == "onKeyPress" then some (.by "keys")
  else if ["onMouseEnter", "onMouseLeave", "onPointerEnter", "onPointerLeave"].contains x then some (.by "hover")
  else if x == "onDoubleClick" then some (.goesUp "dblclick")
  else if x == "onFocus" then some (.goesUp "focusin")
  else if x == "onBlur" then some (.goesUp "focusout")
  else if ["onAuxClick", "onClick", "onContextMenu", "onCopy", "onCut", "onPaste", "onDrag", "onDragEnd", "onDragEnter", "onDragExit", "onDragLeave", "onDragOver", "onDragStart", "onDrop", "onInput",
      "onKeyDown", "onKeyUp", "onMouseDown", "onMouseMove", "onMouseOut", "onMouseOver", "onMouseUp", "onPointerCancel", "onPointerDown", "onPointerMove", "onPointerOut", "onPointerOver",
      "onPointerUp", "onGotPointerCapture", "onLostPointerCapture", "onReset", "onSubmit", "onTouchCancel", "onTouchEnd", "onTouchMove", "onTouchStart", "onWheel", "onFullscreenChange",
      "onFullscreenError", "onAnimationEnd", "onAnimationIteration", "onAnimationStart", "onTransitionCancel", "onTransitionEnd", "onTransitionRun", "onTransitionStart", "onCompositionEnd",
      "onCompositionStart", "onCompositionUpdate"].contains x then some (.goesUp type)
  else if ["onAbort", "onBeforeToggle", "onCancel", "onCanPlay", "onCanPlayThrough", "onClose", "onDurationChange", "onEmptied", "onEncrypted", "onEnded", "onError", "onInvalid", "onLoad",
      "onLoadedData", "onLoadedMetadata", "onLoadStart", "onPause", "onPlay", "onPlaying", "onProgress", "onRateChange", "onResize", "onScroll", "onScrollEnd", "onSeeked", "onSeeking", "onStalled",
      "onSuspend", "onTimeUpdate", "onToggle", "onVolumeChange", "onWaiting"].contains x then some (.alone type)
  else none

/-- Written like a listener. React DOM writes none of these as an attribute, whatever they are. -/
def isListener (x : String) : Bool := x.length > 2 && (x.toLower.startsWith "on")

/-- This value is surely no function. -/
def isNoFunction : Expr → Bool
  | .str _ | .num _ | .bool _ | .null | .template .. => true
  | _ => false

def whyProperty (t x : String) (v : Expr) : Option String :=
  -- with a `precedence` React has each style sheet only once, and it waits for it. So it does for a script that is `async`
  if x == "is" || t == "input" && x == "children" || (t == "link" || t == "style") && x == "precedence" || t == "script" && x == "async" then some s!"the attribute {x} of <{t}>"
  -- with a function here React sends the form itself
  else if (x == "action" || x == "formAction") && !isNoFunction v then some s!"the attribute {x} of <{t}>, when its value isn't written out"
  else if ["onSelect", "onBeforeInput"].contains (ofEvent x) then some s!"the listener {x} of <{t}>"
  else if t == "textarea" && x == "children" then some "the text of a <textarea>"
  else none

/-- What an element needs React for. Without a list of its properties it goes through `jsx` of `direct/index.js`, and that can only say so when the page runs. -/
def whyElement (t : String) (props : Expr) : List String :=
  (if isSpecialTag t then [s!"<{t}>"] else []) ++ match props with
  | .object ps => match named? ps with
    | some ps => ps.filterMap fun (x, v) => whyProperty t x v
    | none => []
  | _ => []

/-- Whether nothing is known of a property in what an element or a component gets, or it's there. -/
def mayHave (x : String) : Expr → Bool
  | .object ps => ((named? ps).map fun ps => ps.any (·.1 == x)).getD true
  | _ => true

/-- The module that a value comes from. -/
def moduleOf? (outside : String → Global) : Expr → Option String
  | .name x | .member (.name x) _ _ => match outside x with
    | .importDefault _ m | .importNamespace _ m | .importSpecifier _ m _ => some m
    | _ => none
  | _ => none

/-- The module of React and the name there that an expression stands for. `withOwnNames` has made `useState` of `React.useState`. -/
def ofReact? (outside : String → Global) : Expr → Option (String × String)
  | .name x => match outside x with
    | .importSpecifier _ m y => if isReact m then some (m, y) else none
    | _ => none
  | _ => none

/-- All names that get a value somewhere, each with that value, when it's a constant, a function or a class. The blocks write the type of a piece of JSX so: `const t1 = Row;`. -/
partial def givenVisit (_ : Unit) : Visit (StateM (List (String × Option Expr))) where
  expr e := do
    if let .func f := e then modify (f.name.toList.map (·, some e) ++ ·)
    (givenVisit ()).inExpr e
  stmt s := do
    match s with
    | .decl .const ds =>
      for d in ds do match d with
        | .slot (.target (.name x)) init => modify ((x, init) :: ·); discard (init.mapM (givenVisit ()).expr)
        | d => discard ((givenVisit ()).slots [d])
      return s
    | .func f => modify (f.name.toList.map (·, some (.func f)) ++ ·); (givenVisit ()).inStmt s
    | .class_ c => modify (c.name.toList.map (·, some (.class_ c)) ++ ·); (givenVisit ()).inStmt s
    | s => (givenVisit ()).inStmt s
  stmts ss := ss.mapM (givenVisit ()).stmt
  target
    | .name x => do modify ((x, none) :: ·); return .name x
    | e => (givenVisit ()).inExpr e

/-! ## The names of React

In a bundle an import of React has a short name, and functions have variables with the same one. So have the constants of the blocks, like `t10`. From here on everything of React is imported once,
under a name that stands for nothing else, and `React.useState` and `r.useState` are `useState`. -/

section
open Code.Scopes (boundIn boundInAll lexical varNames)

/-- One of the exports of a module of React, or all of that module. -/
structure OfReact where
  module_ : String
  name : Option String
deriving DecidableEq

/-- What an expression stands for, when nothing of `its` is hidden. Libraries that are no ES modules have `require("react")`, and a bundler that leaves React outside calls that `__require`. -/
def importOf? (its : Std.HashMap String OfReact) : Expr → Option OfReact
  | .name x => its[x]?
  | .call (.name f) false [.expr (.str m)] =>
    let m := Facts.Source.toText m
    if (f == "require" || f == "__require") && isReact m then some ⟨m, none⟩ else none
  | .member e false (.name x) => match importOf? its e with
    | some ⟨m, none⟩ => some ⟨m, if x == "default" then none else some x⟩
    | _ => none
  | _ => none

/-- Writes `to i` in the place of each import `i` of React. `its` has those that no variable hides, and the state has those that were met. -/
partial def importsVisit (to : OfReact → String) (its : Std.HashMap String OfReact) : Visit (StateM (List OfReact)) where
  expr e := match importOf? its e, e with
    | some i, _ => .name <$> use i
    | none, .call (.seq [.num _, f]) o args => match importOf? its f with
      -- `(0, r.useState)(x)`. None of these asks for its `this`
      | some i => return .call (.name (← use i)) o (← args.mapM (importsVisit to its).item)
      | none => (importsVisit to its).inExpr e
    | none, .func f => .func <$> func f.name.toList f
    | none, .object ps => .object <$> ps.mapM fun
      | .method k kind f => return .method (← (importsVisit to its).key k) kind (← func [] f)
      | p => (importsVisit to its).property p
    | none, .class_ c => .class_ <$> class_ c
    | none, e => (importsVisit to its).inExpr e
  stmt s := match s with
    | .func f => .func <$> func [] f
    | .class_ c => .class_ <$> class_ c
    | .for_ (some (.decl kind ds)) .. => if kind == .var then (importsVisit to its).inStmt s else (importsVisit to (hide (boundInAll ds))).inStmt s
    | .forIn (.decl kind p _) .. | .forOf _ (.decl kind p _) .. => if kind == .var then (importsVisit to its).inStmt s else (importsVisit to (hide (boundIn p))).inStmt s
    | .switch e cases => do
      let inner := importsVisit to (hide ((lexical (cases.flatMap (·.body))).map (·.1)))
      return .switch (← (importsVisit to its).expr e) (← cases.mapM fun c => return ⟨← maybe inner.expr c.test, ← c.body.mapM inner.stmt⟩)
    | .try_ body handler finalizer => do
      let v := importsVisit to its
      let body ← v.stmts body
      let handler ← handler.mapM fun h => do
        let inner := importsVisit to (hide (h.param.elim [] boundIn))
        return ⟨← inner.patternMaybe h.param, ← inner.stmts h.body⟩
      return .try_ body handler (← finalizer.mapM v.stmts)
    | .exportNames names none as => return .exportNames (← names.mapM fun (x, y) => return (← (its[x]?).elim (pure x) use, y)) none as
    | s => (importsVisit to its).inStmt s
  stmts ss := ss.mapM (importsVisit to (hide ((lexical ss).map (·.1)))).stmt
  target
    | .name x => return .name x
    | e => (importsVisit to its).inExpr e
where
  use (i : OfReact) : StateM (List OfReact) String := do
    modify fun is => if is.contains i then is else is ++ [i]
    return to i
  hide (xs : List String) : Std.HashMap String OfReact := if xs.any its.contains then xs.foldl (·.erase ·) its else its
  func (own : List String) (f : Func) : StateM (List OfReact) Func :=
    (importsVisit to (hide (own ++ boundInAll f.params ++ f.rest.elim [] boundIn ++ (lexical f.body).map (·.1) ++ f.body.flatMap varNames))).func f
  class_ (c : Class) : StateM (List OfReact) Class := do
    let v := importsVisit to (hide c.name.toList)
    return { c with
      extends_ := ← maybe v.expr c.extends_
      elements := ← c.elements.mapM fun
        | .method s k kind f => return .method s (← v.key k) kind (← func c.name.toList f)
        | e => v.element e }

/-- What all of a module of React is called in `direct/index.js`. -/
def wholeOf (m : String) : String :=
  if m == "react" then "React" else if m == "react-dom" then "ReactDOM" else if m == "react-dom/client" then "ReactDOMClient" else if m == "react/compiler-runtime" then "ReactCompilerRuntime"
  else "ReactJSX"

def withOwnNames (module_ : Script) : Script :=
  let its : Std.HashMap String OfReact := .ofList <| module_.flatMap fun
    | .importFrom names m _ => if !isReact m then [] else
      (names.default_.toList ++ names.all.toList).map (·, ⟨m, none⟩) ++ (names.some_.getD []).map fun (x, y) => (y, ⟨m, if x == "default" then none else some x⟩)
    | _ => []
  let taken := Code.namesIn module_
  let given : Std.HashSet String := .ofList (((module_.mapM (givenVisit ()).stmt).run []).2.map (·.1))
  let to (i : OfReact) : String :=
    let x := i.name.getD (wholeOf i.module_)
    -- its own name is right when that isn't there for anything else
    ((x :: (List.range 1000).map fun n => s!"{x}_{n}").find? fun y => !given.contains y && (!taken.contains y || its[y]? == some i)).getD x
  let (out, used) := ((module_.filter fun | .importFrom _ m _ => !isReact m | _ => true).mapM (importsVisit to its).stmt).run []
  let (ds, ss) := out.span (· matches .directive _)
  ds ++ ((used.map (·.module_)).eraseDups.map fun m =>
    let here := used.filter (·.module_ == m)
    let some_ := here.filterMap fun i => i.name.map (·, to i)
    .importFrom { default_ := (here.find? (·.name.isNone)).map to, all := none, some_ := if some_.isEmpty then none else some some_ } m []) ++ ss

end

section
variable (outside : String → Global)

/-- A component of another module could do anything with its elements, and it could need React. What comes from within this one is looked at where it is. -/
def whyComponent (tag props : Expr) : List String := match ofReact? outside tag with
  | some (_, "Fragment") => match props with
    | .object ps => if ((named? ps).map fun ps => ps.any (·.1 == "ref")).getD false then ["a fragment with a ref"] else []
    | _ => []
  | some (m, x) => if (has m).contains x then [] else [x]
  | none => match moduleOf? outside tag with
    | some m => [match tag with | .name c => s!"<{c}> of {m}" | .member (.name c) _ (.name x) => s!"<{c}.{x}> of {m}" | _ => s!"a component of {m}"]
    | none => []

partial def whyVisit : Visit (StateM (List String)) where
  expr e := do
    let say (why : List String) : StateM (List String) Unit := modify (· ++ why)
    if let some j := jsx? outside e then
      match j.tag with
      | .str t => say (whyElement (Facts.Source.toText t) j.props)
      | tag =>
        say (whyComponent outside tag j.props)
        -- what makes the component can need React itself
        unless tag matches .name _ | .member (.name _) _ (.name _) do discard (whyVisit.expr tag)
      for x in j.props :: j.key.toList do discard (whyVisit.expr x)
      return e
    if let some (m, x) := ofReact? outside e then
      unless (has m).contains x do say [x]
      return e
    match e with
    | .call f _ args => do
      if let some m := moduleOf? outside f then
        if !isReact m && Code.Entry.isHook f then say [s!"a hook from {m}"]
      if (ofReact? outside f).any (·.2 == "useContext") then if let .expr c :: _ := args then if let some m := moduleOf? outside c then say [s!"a context from {m}"]
      if (ofReact? outside f).any (·.2 == "createElement") then if let .expr tag :: props := args then say <| match tag, props with
        | .str t, .expr (.object ps) :: _ => whyElement (Facts.Source.toText t) (.object ps)
        | .str t, _ => if isSpecialTag (Facts.Source.toText t) then [s!"<{Facts.Source.toText t}>"] else []
        | tag, .expr props :: _ => whyComponent outside tag props
        | tag, _ => whyComponent outside tag (.object [])
      whyVisit.inExpr e
    | e => whyVisit.inExpr e
  stmt s := whyVisit.inStmt s
  stmts ss := ss.mapM whyVisit.stmt
  target
    | .name x => return .name x
    | e => whyVisit.inExpr e

end

/-- The constants of a module with their values, and its functions. -/
def constants (module_ : Script) : List (String × Expr) := module_.flatMap fun s => match (match s with | .exportDecl s | .exportDefault s => s | s => s) with
  | .decl .const ds => ds.filterMap fun
    | .slot (.target (.name x)) (some e) => some (x, e)
    | _ => none
  | .func f => f.name.toList.map (·, .func f)
  | _ => []

/-- What a call of a function of React gets. -/
def calls? (outside : String → Global) (name : String) : Expr → Option (List Item)
  | .call f _ args => if ofReact? outside f == some ("react", name) then some args else none
  | _ => none

/-- What a module needs that has all of React as a value and reads one of these of something. Nobody knows whether that's React: `const safe = { ...React }; safe.useTransition`. -/
partial def readsVisit (_ : Unit) : Visit (StateM (List String)) where
  expr e := do
    if let .member _ _ (.name x) := e then
      if ["Suspense", "SuspenseList", "Activity", "ViewTransition", "useTransition", "useDeferredValue", "useOptimistic", "useActionState", "useEffectEvent"].contains x then
        modify fun xs => if xs.contains x then xs else xs ++ [x]
    (readsVisit ()).inExpr e
  stmt s := (readsVisit ()).inStmt s
  stmts ss := ss.mapM (readsVisit ()).stmt
  target e := (readsVisit ()).inTarget e

/-- What a module uses that isn't done yet, with the function in which it is. -/
def whyNot (module_ : Script) : List (String × String) :=
  let tops := Code.Entry.Outside.of module_
  let outside := tops.find
  let hasAll := module_.any fun | .importFrom { default_ := some _, .. } "react" _ => true | _ => false
  let others := module_.flatMap fun
    | .importFrom _ m _ => if m.startsWith "react-dom" && !isReact m then [m] else []
    | .exportNames _ (some m) _ | .exportAll _ m _ => if isReact m || m.startsWith "react-dom" then [s!"what it exports of {m}"] else []
    | .exportNames names none _ => names.flatMap fun (x, _) => match outside x with
      | .importDefault _ m | .importNamespace _ m => if isReact m then [s!"what it exports of {m}"] else []
      | .importSpecifier _ m _ => if isJsxModule m then [s!"what it exports of {m}"] else []
      | _ => []
    | _ => []
  others.map ("the module", ·) ++ module_.flatMap fun s =>
    let owner := ((topsOf [s]).head?.bind (·.name)).getD "the module"
    ((((whyVisit outside).stmt s).run []).2 ++ (if hasAll then (((readsVisit ()).stmt s).run []).2 else [])).eraseDups.map (owner, ·)

/-! ## Templates -/

/-- What a module has to bring from `direct/index.js`, beside `element`. -/
inductive Need where
  /-- A function that writes an attribute: `writers.disabled = flag`. -/
  | writes (name f : String)
  | mounts (name f : String)
  | listens (type name : String)
  /-- `alone("load", "onLoad")` -/
  | alone (type name : String)
  /-- `forms()`, `svg()`, `head()`, `scripts()`, `hover()`, `keys()`, `keepsFocus()` -/
  | calls (f : String)
  /-- What React calls an attribute, for a module in which somebody looks at elements: `reactNames.class = "className"`. -/
  | named (name react : String)
deriving DecidableEq

structure State where
  /-- All templates so far. -/
  templates : List Expr := []
  /-- Whether a component gets `{...properties}`. -/
  spreads : Bool := false
  /-- Whether an element gets them, or nobody knows what is made. -/
  isOpen : Bool := false
  /-- Whether somebody can look at elements. -/
  looks : Bool := false
  needs : List Need := []

/-- What a property of an element is called in its template, and what it needs. -/
def propertyOf (t x : String) : String × List Need :=
  if isListener x then
    let y := ofEvent x
    (x, match event? x with
      | some (.goesUp type) => [.listens type y]
      | some (.alone type) => [.alone type y]
      | some (.by f) => [.calls f]
      | none => [])
  else if x == "ref" || isField t && ["type", "name", "value", "defaultValue", "checked", "defaultChecked", "multiple"].contains x then (x, [])
  else
    let a := attributeOf x
    (a.name, a.writer.toList.map (.writes a.name) ++ a.mount.toList.map (.mounts a.name) ++ if a.name == x then [] else [.named a.name x])

/-- What an element needs by itself. The focus is given back when something that can have it is moved. -/
def needsOf (t : String) (ps : List (String × Expr)) : List Need :=
  (if isField t then [.calls "forms"] else []) ++ (if t == "svg" || t == "math" then [.calls "svg"] else []) ++ (if t == "script" then [.calls "scripts"] else []) ++
  (if ["title", "meta", "link", "noscript"].contains t then [.calls "head"] else []) ++
    if isField t || ["button", "a", "iframe", "summary", "audio", "video", "object", "embed", "area"].contains t || ps.any (fun p => p.1 == "tabIndex" || p.1 == "contentEditable") then
      [.calls "keepsFocus"] else []

/-- The children that are written out, when there are several. With `...` among them nobody knows how many there are, and they're one value. So is an array with one child: for React that isn't the
same as the child alone. -/
def childrenOf : Expr → List Expr
  | .array items => if items.length < 2 then [.array items] else (items.mapM fun | Item.expr e => some e | _ => none).getD [.array items]
  | e => [e]

/-- The name of a property. It's a plain one when it can be. -/
def keyOf (x : String) : Key := if (x.toList.head?.any (·.isAlpha)) && x.toList.all (·.isAlphanum) then .name x else .computed (.text x)

/-- A property of a template. -/
def property (x : String) (e : Expr) : Facts.Syntax.Property := .value (keyOf x) e

/-- An image gets its source last, as in React. -/
def inOrder (t : String) (ps : List (String × Expr)) : List (String × Expr) :=
  if t == "img" then ps.filter (fun p => p.1 != "src" && p.1 != "srcSet") ++ ps.filter (·.1 == "srcSet") ++ ps.filter (·.1 == "src") else ps

/-- What a template has in the place of something, the values that it gets so far, and what it needs. -/
partial def part (outside : String → Global) (e : Expr) : StateM (List Expr × List Need) Expr := do
  let value (e : Expr) : StateM (List Expr × List Need) Expr := modifyGet fun (vs, ns) => (.num vs.length.toFloat, vs ++ [e], ns)
  match e with
  | .str s => if s.length == 0 then value e else return e
  | e => match jsx? outside e with
    | some ⟨.str tag, .object ps, none⟩ =>
      let some ps := named? ps | value e
      let t := Facts.Source.toText tag
      modify fun (vs, ns) => (vs, ns ++ needsOf t ps)
      let mut attributes : List Facts.Syntax.Property := []
      let mut children : List Item := []
      for (x, v) in inOrder t ps do
        if x == "children" then children := (← (childrenOf v).mapM (part outside)).map Item.expr
        else
          let (name, needs) := propertyOf t x
          modify fun (vs, ns) => (vs, ns ++ needs)
          let hole ← match v with
            | .str _ => pure v
            | v => value v
          attributes := attributes ++ [property name hole]
      return .array [.expr (.str tag), .expr (.object attributes), .expr (.array children)]
    | _ => value e

/-- The same call without its key. -/
def withoutKey : Expr → Expr
  | .call f o (tag :: props :: _) => .call f o [tag, props]
  | e => e

/-- For each name the values that it gets. -/
abbrev Given := Std.HashMap String (List (Option Expr))

def givenIn (ss : List Stmt) : Given := ((ss.mapM (givenVisit ()).stmt).run []).2.foldl (fun m (x, e) => m.insert x (e :: (m[x]?).getD [])) {}

/-- Whether the type of a piece of JSX is surely no name of an element, in one statement at the top of the module: a component, a part of a context, or a fragment. A name is one when each value that
it gets is one, in all of the module. So it doesn't matter which of several variables with this name is meant. `all` is from the whole module, and `here` from this statement. -/
def isKnownIn (outside : String → Global) (all here : Given) (e : Expr) : Bool :=
  let isContext (e : Expr) : Bool := (calls? outside "createContext" e).isSome
  let isMade (e : Expr) : Bool := ["memo", "forwardRef"].any (fun f => (calls? outside f e).isSome) || isContext e || (match e with | .func _ | .class_ _ => true | _ => false)
  let values (m : Given) (x : String) (isOne : Expr → Bool) : Bool := ((m[x]?).getD [none]).all fun e => e.any isOne
  let isOne (e : Expr) : Bool := match e with
    | .name c => (ofReact? outside e).any (fun (_, x) => x == "Fragment" || x == "StrictMode") && !all.contains c || values all c isMade
    | .member (.name c) _ (.name x) => (x == "Provider" || x == "Consumer") && values all c isContext
    | _ => false
  isOne e || (match e with | .name x => values here x isOne | _ => false)

/-- `name` is that of a template, by its number. `isKnown` says of the type of a piece of JSX that it's no element. -/
partial def visit (outside : String → Global) (isKnown : Expr → Bool) (element : String) (name : Nat → String) : Visit (StateM State) where
  expr e := match jsx? outside e with
    | some ⟨.str tag, props, key⟩ => do
      -- the key belongs to the piece as a whole
      let (t, values, needs) := (part outside (withoutKey e)).run ([], [])
      if !(t matches .array _) then
        modify fun s => { s with isOpen := true }
        let all ← (props :: key.toList).mapM (visit outside isKnown element name).expr
        return .call (.name (element ++ "Jsx")) false ((.str tag :: all).map .expr)
      modify fun s => { s with needs := s.needs ++ needs }
      let values ← values.mapM (visit outside isKnown element name).expr
      let key ← key.mapM (visit outside isKnown element name).expr
      let n ← modifyGet fun s => match s.templates.findIdx? (· == t) with
        | some n => (n, s)
        | none => (s.templates.length, { s with templates := s.templates ++ [t] })
      return .call (.name element) false (.expr (.name (name n)) :: .expr (.array (values.map .expr)) :: key.toList.map .expr)
    | some ⟨tag, props, key⟩ => do
      let all ← (tag :: props :: key.toList).mapM (visit outside isKnown element name).expr
      -- React looks for a key among the properties, too. Babel writes `{...{ key }}` as `{ key }`
      let hasKey := mayHave "key" props
      modify fun s => if !isKnown tag then { s with isOpen := true } else if hasKey then { s with spreads := true } else s
      return .call (.name (if !isKnown tag then element ++ "Jsx" else if hasKey then element ++ "Spread" else element)) false (all.map .expr)
    | none => (visit outside isKnown element name).inExpr e
  stmt s := (visit outside isKnown element name).inStmt s
  stmts ss := ss.mapM (visit outside isKnown element name).stmt
  target
    | .name x => return .name x
    | e => (visit outside isKnown element name).inExpr e

/-- The properties that an element has for a program, and the functions of React that look at one. A module with one of these gets elements as React has them. That costs something, and a mistake here
is no wrong page: the check says no. -/
partial def looksVisit (outside : String → Global) : Visit (StateM Bool) where
  expr e := do
    match e with
    | .member _ _ (.name x) => if ["props", "$$typeof", "_owner"].contains x then set true
    -- `child.type === Tab`, and not `action.type === "add"`
    | .binary _ (.member _ _ (.name "type")) b => if isComponent b then set true
    | .binary _ a (.member _ _ (.name "type")) => if isComponent a then set true
    | _ => pure ()
    if let some (_, x) := ofReact? outside e then if ["cloneElement", "isValidElement", "Children", "createElement"].contains x then set true
    -- who has all of React can look at elements with it
    if let .name x := e then if let .importDefault _ "react" := outside x then set true
    (looksVisit outside).inExpr e
  stmt s := (looksVisit outside).inStmt s
  stmts ss := ss.mapM (looksVisit outside).stmt
  target e := (looksVisit outside).inTarget e
where
  isComponent (e : Expr) : Bool := (ofReact? outside e).isSome || match e with
    | .name x | .member _ _ (.name x) => Code.Entry.isComponentName x
    | _ => false

/-- The module with templates for its JSX. What it has of React comes from `runtime`. -/
def convert (module_ : Script) : Script :=
  let tops := Code.Entry.Outside.of module_
  let outside := tops.find
  let taken := Code.namesIn module_
  let fresh (x : String) : String := ((x :: (List.range 1000).map fun i => s!"{x}{i}").find? (!taken.contains ·)).getD x
  let element := fresh "_element"
  let prefix_ := fresh "_t"
  let name (n : Nat) : String := fresh s!"{prefix_}{n}_"
  -- a component of this module, a part of a context, and what comes from another module are never the name of an element
  let all := givenIn module_
  let looks := ((module_.mapM (looksVisit outside).stmt).run false).2
  let (out, s) := (module_.mapM fun s => let here := givenIn [s]; (visit outside (isKnownIn outside all here) element name).stmt s).run { looks }
  let local_ (x : String) : String := fresh ("_" ++ x)
  -- what is still used of React, under the same name. For JSX that's `jsx`, where somebody has it as a value
  let (imports, out) := out.partition fun | .importFrom _ m _ => isReact m | _ => false
  let used := Code.namesIn out
  let ofReact := (imports.flatMap fun
    | .importFrom names m _ => names.default_.toList.map (wholeOf m, ·) ++ (names.some_.getD []).map fun (x, y) => (if isJsxModule m && x != "Fragment" then "jsx" else x, y)
    | _ => []).filter fun (_, y) => used.contains y
  let (ds, ss) := out.span (· matches .directive _)
  let put (object x y : String) : Stmt := .expr (.assign none (.target (.member (.name (local_ object)) false (keyOf x))) (.name (local_ y)))
  let all := (s.needs.eraseDups.filter fun n => s.looks || !(n matches .named ..)).map fun
    | .named x y => (["reactNames"], .expr (.assign none (.target (.member (.name (local_ "reactNames")) false (keyOf x))) (.text y)))
    | .writes x f => (["writers", f], put "writers" x f)
    | .mounts x f => (["mounts", f], put "mounts" x f)
    | .listens type x => (["events"], .expr (.assign none (.target (.member (.name (local_ "events")) false (.name type))) (.text x)))
    | .alone type x => (["alone"], .expr (.call (.name (local_ "alone")) false [.expr (.text type), .expr (.text x)]))
    | .calls f => ([f], .expr (.call (.name (local_ f)) false []))
  let all := if s.looks then (["looks"], .expr (.call (.name (local_ "looks")) false [])) :: all else all
  let names := ("element", element) :: (if s.spreads then [("spread", element ++ "Spread")] else []) ++ (if s.isOpen then [("jsx", element ++ "Jsx")] else []) ++
    (all.flatMap (·.1)).eraseDups.map (fun x => (x, local_ x)) ++ ofReact
  let templates := s.templates.zipIdx.map fun (t, n) => .decl .const [.slot (.target (.name (name n))) (some t)]
  ds ++ .importFrom { default_ := none, all := none, some_ := some names } runtime [] :: templates ++ all.map (·.2) ++ ss

/-- What came of a module. -/
inductive Outcome where
  | direct (text : String)
  /-- It needs React, for these constructs, each with the function that it is in. -/
  | react (why : List (String × String))

/-- A module as text, and what it becomes: first its blocks, and then its templates. -/
def compileText (mode : Mode) (source : String) : Except String (Outcome × List (String × Verdict)) := do
  let (isModule, script) ← readText (Facts.Source.ofString source)
  let script := withOwnNames script
  let o := compileModule mode isModule script
  let why := whyNot script
  if !why.isEmpty then return (.react why, o.said)
  let out := convert o.out
  let text := Facts.Syntax.print out
  unless (readText text).toOption == some (isModule, out) do throw "the module that comes out can't be read again"
  return (.direct (Facts.Source.toText text), o.said)

end ReactCompiler.Direct
