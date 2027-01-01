// The app of tea.jsx without React, as the compiler should write it (spec 003): the elements are made once, and a click changes only what depends on the step. Written by hand.
const names = ["Boil the water", "Steep the tea", "Enjoy"];
let step = 0;
const element = (name, ...children) => {
  const e = document.createElement(name);
  children.forEach((child) => e.appendChild(typeof child === "string" ? document.createTextNode(child) : child));
  return e;
};
const items = names.map((name) => element("li", name));
const show = (i) => {
  const li = items[i];
  li.textContent = "";
  li.appendChild(i === step ? element("strong", names[i]) : document.createTextNode(names[i]));
  if (i < step) li.appendChild(document.createTextNode(" (done)"));
};
show(0);
const app = element("div", element("h1", "Tea", ": "), element("ul", ...items));
app.addEventListener("click", () => {
  const before = step;
  step = step === 2 ? 0 : step + 1;
  if (step) { show(before); show(step); } else names.forEach((_, i) => show(i));
});
root.appendChild(app);
