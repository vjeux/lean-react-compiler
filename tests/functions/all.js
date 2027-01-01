// Each kind of function that a graph can make. What they give to Object.is is compared.
function all(p) {
  Object.is(() => p); Object.is((a, b = 1, c) => p); Object.is(function () { return p; }); Object.is(function named(a) { return p; });
  const arrow = (...r) => r, o = { m(a, b) { return p; }, [p + "k"](a) { return p; }, f: () => 1, g: function () {} };
  function decl(a, b) { return p; }
  Object.is(arrow); Object.is(o.m); Object.is(o[p + "k"]); Object.is(o.f); Object.is(o.g); Object.is(decl);
  Object.is(function () { "use strict"; return 1; }); Object.is(() => { "use strict"; return 1; });
}
all(1);
