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
    | .importSpecifier _ m "jsx" | .importSpecifier _ m "jsxs" | .importSpecifier _ m "jsxDEV" =>
      if !isJsxModule m then none else match more with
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

/-- What `direct/index.js` has of React. -/
def has : List String :=
  ["useState", "useReducer", "useRef", "useMemo", "useCallback", "useEffect", "useLayoutEffect", "useInsertionEffect", "useContext", "createContext", "memo", "Fragment", "StrictMode"]

/-! ### Elements, attributes and events

`direct/index.js` has a function for each way in which React DOM writes an attribute, and a module brings only those that it uses. -/

/-- What goes to the head of the page, or is the page, or has an element class of its own. -/
def isSpecialTag (t : String) : Bool := ["title", "meta", "link", "script", "html", "head", "body", "noscript"].contains t || t.contains '-'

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
  if x == "is" || t == "input" && x == "children" then some s!"the attribute {x} of <{t}>"
  -- with a function here React sends the form itself
  else if (x == "action" || x == "formAction") && !isNoFunction v then some s!"the attribute {x} of <{t}>, when its value isn't written out"
  else if ["onSelect", "onBeforeInput", "onKeyPress"].contains (ofEvent x) then some s!"the listener {x} of <{t}>"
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

section
variable (outside : String → Global) (isComponent isContext : String → Bool)

def whyComponent (tag props : Expr) : List String := match tag with
  | .name c => match outside c with
    | .importSpecifier _ "react" "StrictMode" => []
    | .importSpecifier _ m "Fragment" =>
      if !isJsxModule m && m != "react" then [s!"<{c}>, which comes from {m}"]
      else if mayHave "ref" props then ["a fragment with a ref"] else []
    | .moduleLocal _ => if isComponent c || isContext c then [] else [s!"<{c}>, which is no function of this module"]
    | .importDefault _ m | .importNamespace _ m | .importSpecifier _ m _ => [s!"<{c}> of {m}"]
    | .global _ => []
  | .member (.name c) false (.name x) => if isContext c && (x == "Provider" || x == "Consumer") then [] else match outside c with
    | .importDefault _ m | .importNamespace _ m | .importSpecifier _ m _ => [s!"<{c}.{x}> of {m}"]
    | _ => []
  | _ => []

partial def whyVisit : Visit (StateM (List String)) where
  expr e := do
    let say (why : List String) : StateM (List String) Unit := modify (· ++ why)
    if let some j := jsx? outside e then
      match j.tag with
      | .str t => say (whyElement (Facts.Source.toText t) j.props)
      | tag => say (whyComponent outside isComponent isContext tag j.props)
      for x in j.props :: j.key.toList do discard (whyVisit.expr x)
      return e
    match e with
    | .name x => do
      match outside x with
      | .importSpecifier _ m y => if m == "react" && !has.contains y then say [y] else if isJsxModule m && y != "Fragment" then say [s!"{y}, which isn't called here"]
      | .importDefault _ "react" | .importNamespace _ "react" => say ["all of React as a value"]
      | _ => pure ()
      return e
    | .member (.name r) _ (.name x) => match outside r with
      | .importDefault _ "react" | .importNamespace _ "react" => say [s!"React.{x}"]; return e
      | _ => whyVisit.inExpr e
    | .call f _ args => do
      if let some m := moduleOf? outside f then
        if m != "react" && Code.Entry.isHook f then say [s!"a hook from {m}"]
        if let .name f := f then if outside f matches .importSpecifier _ "react" "useContext" then if let .expr c :: _ := args then if let some m := moduleOf? outside c then say [s!"a context from {m}"]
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
  | .call (.name f) _ args => if (match outside f with | .importSpecifier _ "react" x => x == name | _ => false) then some args else none
  | _ => none

/-- The variables of a module with a context. -/
def contextsOf (module_ : Script) : List String :=
  (constants module_).filterMap fun (x, e) => (calls? (Code.Entry.outside module_) "createContext" e).map fun _ => x

/-- Those with a component: a function, or what `memo` gives for one. -/
def componentsOf (module_ : Script) : List String :=
  let all := constants module_
  let functions := all.filterMap fun (x, e) => if e matches .func _ then some x else none
  functions ++ all.filterMap fun (x, e) => match calls? (Code.Entry.outside module_) "memo" e with
    | some (.expr (.func _) :: _) => some x
    | some (.expr (.name f) :: _) => if functions.contains f then some x else none
    | _ => none

def isReact (m : String) : Bool := m == "react" || m == "react-dom/client" || m == "react/compiler-runtime" || isJsxModule m

/-- What a module uses that isn't done yet, with the function in which it is. -/
def whyNot (module_ : Script) : List (String × String) :=
  let outside := Code.Entry.outside module_
  let names := componentsOf module_
  let others := module_.flatMap fun
    | .importFrom names m _ =>
      if m == "react-dom/client" then ((names.some_.getD []).map (·.1)).filter (· != "createRoot") ++ names.default_.toList ++ names.all.toList
      else if m.startsWith "react-dom" then [m] else []
    | .exportNames _ (some m) _ | .exportAll _ m _ => if isReact m || m.startsWith "react-dom" then [s!"what it exports of {m}"] else []
    | _ => []
  others.map ("the module", ·) ++ module_.flatMap fun s =>
    let owner := ((topsOf [s]).head?.bind (·.name)).getD "the module"
    ((((whyVisit outside names.contains (contextsOf module_).contains).stmt s).run []).2.eraseDups).map (owner, ·)

/-! ## Templates -/

/-- What a module has to bring from `direct/index.js`, beside `element`. -/
inductive Need where
  /-- A function that writes an attribute: `writers.disabled = flag`. -/
  | writes (name f : String)
  | mounts (name f : String)
  | listens (type name : String)
  /-- `alone("load", "onLoad")` -/
  | alone (type name : String)
  /-- `forms()`, `svg()`, `hover()`, `keepsFocus()` -/
  | calls (f : String)
deriving DecidableEq

structure State where
  /-- All templates so far. -/
  templates : List Expr := []
  /-- Whether a component gets `{...properties}`. -/
  spreads : Bool := false
  /-- Whether an element gets them, or nobody knows what is made. -/
  isOpen : Bool := false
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
    (a.name, a.writer.toList.map (.writes a.name) ++ a.mount.toList.map (.mounts a.name))

/-- What an element needs by itself. The focus is given back when something that can have it is moved. -/
def needsOf (t : String) (ps : List (String × Expr)) : List Need :=
  (if isField t then [.calls "forms"] else []) ++ (if t == "svg" || t == "math" then [.calls "svg"] else []) ++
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

/-- All names that get a value somewhere, each with that value, when it's a constant or a function. The blocks write the type of a piece of JSX so: `const t1 = Row;`. -/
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
    | .class_ c => modify (c.name.toList.map (·, none) ++ ·); (givenVisit ()).inStmt s
    | s => (givenVisit ()).inStmt s
  stmts ss := ss.mapM (givenVisit ()).stmt
  target
    | .name x => do modify ((x, none) :: ·); return .name x
    | e => (givenVisit ()).inExpr e

/-- Whether the type of a piece of JSX is surely no name of an element, in one statement at the top of the module: a component, a part of a context, or a fragment. A name is one when each value that
it gets is one, in all of the module. So it doesn't matter which of several variables with this name is meant. -/
def isKnownIn (outside : String → Global) (module_ : Script) : Stmt → Expr → Bool :=
  let given (ss : List Stmt) : Std.HashMap String (List (Option Expr)) :=
    ((ss.mapM (givenVisit ()).stmt).run []).2.foldl (fun m (x, e) => m.insert x (e :: (m[x]?).getD [])) {}
  let all := given module_
  let isContext (e : Expr) : Bool := (calls? outside "createContext" e).isSome
  let isMade (e : Expr) : Bool := (calls? outside "memo" e).isSome || isContext e || (match e with | .func _ => true | _ => false)
  let isImported (c : String) : Bool := match outside c with | .importSpecifier _ _ x => x == "Fragment" || x == "StrictMode" | _ => false
  let values (m : Std.HashMap String (List (Option Expr))) (x : String) (isOne : Expr → Bool) : Bool := ((m[x]?).getD [none]).all fun e => e.any isOne
  let isOne (e : Expr) : Bool := match e with
    | .name c => isImported c && !all.contains c || values all c isMade
    | .member (.name c) _ (.name x) => (x == "Provider" || x == "Consumer") && values all c isContext
    | _ => false
  fun s =>
    let here := given [s]
    fun e => isOne e || (match e with | .name x => values here x isOne | _ => false)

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

/-- The module with templates for its JSX. What it has of React comes from `runtime`. -/
def convert (module_ : Script) : Script :=
  let outside := Code.Entry.outside module_
  let taken := Code.namesIn module_
  let fresh (x : String) : String := ((x :: (List.range 1000).map fun i => s!"{x}{i}").find? (!taken.contains ·)).getD x
  let element := fresh "_element"
  let prefix_ := fresh "_t"
  let name (n : Nat) : String := fresh s!"{prefix_}{n}_"
  -- a component of this module, a part of a context, and what comes from another module are never the name of an element
  let isKnown := isKnownIn outside module_
  let (out, s) := (module_.mapM fun s => (visit outside (isKnown s) element name).stmt s).run {}
  let out := out.filterMap fun
    | .importFrom names m as => if !isReact m then some (.importFrom names m as) else
      match (names.some_.getD []).filter fun (x, _) => !["jsx", "jsxs", "jsxDEV"].contains x with
      | [] => none
      | xs => some (.importFrom { default_ := none, all := none, some_ := some xs } runtime [])
    | s => some s
  let (ds, ss) := out.span (· matches .directive _)
  let local_ (x : String) : String := fresh ("_" ++ x)
  let put (object x y : String) : Stmt := .expr (.assign none (.target (.member (.name (local_ object)) false (keyOf x))) (.name (local_ y)))
  let all := s.needs.eraseDups.map fun
    | .writes x f => (["writers", f], put "writers" x f)
    | .mounts x f => (["mounts", f], put "mounts" x f)
    | .listens type x => (["events"], .expr (.assign none (.target (.member (.name (local_ "events")) false (.name type))) (.text x)))
    | .alone type x => (["alone"], .expr (.call (.name (local_ "alone")) false [.expr (.text type), .expr (.text x)]))
    | .calls f => ([f], .expr (.call (.name (local_ f)) false []))
  let names := ("element", element) :: (if s.spreads then [("spread", element ++ "Spread")] else []) ++ (if s.isOpen then [("jsx", element ++ "Jsx")] else []) ++
    (all.flatMap (·.1)).eraseDups.map fun x => (x, local_ x)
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
  let o := compileModule mode isModule script
  let why := whyNot script
  if !why.isEmpty then return (.react why, o.said)
  let out := convert o.out
  let text := Facts.Syntax.print out
  unless (readText text).toOption == some (isModule, out) do throw "the module that comes out can't be read again"
  return (.direct (Facts.Source.toText text), o.said)

end ReactCompiler.Direct
