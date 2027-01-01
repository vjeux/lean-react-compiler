// A small app with each library, and what somebody does in it. A step is JavaScript in the page: `$` finds an element, `click` clicks one, `type` writes into a field and `press` presses a key in
// one. `LOG` in an app is for what happens. The next library is the next entry, and its version is in package.json.
module.exports = [
  {
    library: "zustand",
    app: `
      import { create } from "zustand";
      const useStore = create((set) => ({ n: 0, text: "a", up: () => set((state) => ({ n: state.n + 1 })) }));
      useStore.subscribe((state) => LOG("store " + state.n));
      window.store = useStore;
      function Count() { const n = useStore((state) => state.n); LOG("count " + n); return <b>{n}</b>; }
      function Text() { const text = useStore((state) => state.text); LOG("text " + text); return <i>{text}</i>; }
      function Up() { const up = useStore((state) => state.up); return <button onClick={() => { up(); up(); }}>up</button>; }
      export default <div><Count /><Text /><Up /></div>;`,
    steps: ["click('button')", "click('button')", "store.setState({ text: 'b' })", "store.setState({ n: 4 })"],
  },
  {
    library: "jotai",
    app: `
      import { Provider, atom, useAtom, useAtomValue, useSetAtom } from "jotai";
      const count = atom(1), double = atom((get) => get(count) * 2), add = atom(null, (get, set, by) => set(count, get(count) + by));
      function One() { const [n, setN] = useAtom(count); return <button id="one" onClick={() => setN((n) => n + 1)}>{n}</button>; }
      function Double() { LOG("double"); return <i>{useAtomValue(double)}</i>; }
      function Ten() { const addTo = useSetAtom(add); return <button id="ten" onClick={() => addTo(10)}>+10</button>; }
      export default <Provider><One /><Double /><Ten /></Provider>;`,
    steps: ["click('#one')", "click('#ten')", "click('#one')"],
  },
  {
    library: "react-redux",
    app: `
      import { createStore } from "redux";
      import { Provider, connect, useDispatch, useSelector } from "react-redux";
      const store = createStore((state = { n: 0, items: ["a"] }, action) => {
        switch (action.type) {
          case "up": return { ...state, n: state.n + 1 };
          case "add": return { ...state, items: [...state.items, action.item] };
          default: return state;
        }
      });
      window.store = store;
      const Items = connect((state) => ({ items: state.items }), { add: (item) => ({ type: "add", item }) })(
        ({ items, add, title }) => <ul title={title} onClick={() => add("item " + items.length)}>{items.map((item) => <li key={item}>{item}</li>)}</ul>);
      function Count() { const n = useSelector((state) => state.n), dispatch = useDispatch(); LOG("count " + n); return <button onClick={() => dispatch({ type: "up" })}>{n}</button>; }
      function Around() { const title = useSelector((state) => state.n > 1 ? "many" : "few"); LOG("around " + title); return <Items title={title} />; }
      export default <Provider store={store}><Count /><Around /></Provider>;`,
    steps: ["click('button')", "click('button')", "click('ul')", "store.dispatch({ type: 'add', item: 'from outside' })", "click('button')"],
  },
  {
    library: "swr",
    app: `
      import useSWR from "swr";
      let count = 0;
      function User({ id }) {
        const { data, isLoading, mutate } = useSWR("/user/" + id, () => Promise.resolve("user " + id + ", " + count++));
        LOG(data + " " + isLoading);
        return <p id={"user-" + id} onClick={() => mutate()}>{isLoading ? "loading" : data}</p>;
      }
      export default <div><User id={1} /><User id={2} /><User id={1} /></div>;`,
    steps: ["click('#user-2')", "click('#user-1')"],
  },
  {
    library: "@tanstack/react-query",
    app: `
      import { QueryClient, QueryClientProvider, useMutation, useQuery } from "@tanstack/react-query";
      const client = new QueryClient({ defaultOptions: { queries: { retry: false } } }), all = ["a"];
      function Items() {
        const items = useQuery({ queryKey: ["items"], queryFn: async () => [...all] });
        const add = useMutation({ mutationFn: async (item) => { all.push(item); }, onSuccess: () => client.invalidateQueries({ queryKey: ["items"] }) });
        LOG(items.status + " " + add.status);
        return <div>{items.isPending ? "wait" : items.data.join()}<button disabled={add.isPending} onClick={() => add.mutate("item " + all.length)}>add</button></div>;
      }
      function Fails() { const query = useQuery({ queryKey: ["fails"], queryFn: async () => { throw new Error("no"); } }); return <i>{query.isError ? query.error.message : "wait"}</i>; }
      export default <QueryClientProvider client={client}><Items /><Fails /></QueryClientProvider>;`,
    steps: ["click('button')", "click('button')"],
  },
  {
    library: "react-hook-form",
    app: `
      import { Controller, useFieldArray, useForm } from "react-hook-form";
      function Form() {
        const { register, handleSubmit, control, formState: { errors, isDirty, submitCount }, watch, reset } = useForm({ defaultValues: { name: "", age: 3, items: [{ text: "one" }] } });
        const { fields, append, remove } = useFieldArray({ control, name: "items" });
        LOG("form " + isDirty + " " + submitCount + " " + watch("name"));
        return (
          <form onSubmit={handleSubmit((values) => LOG("sent " + JSON.stringify(values)), (errors) => LOG("wrong " + Object.keys(errors)))}>
            <input id="name" {...register("name", { required: "missing", minLength: { value: 3, message: "short" } })} />{errors.name && <b>{errors.name.message}</b>}
            <Controller name="age" control={control} render={({ field }) => <input id="age" type="number" {...field} />} />
            {fields.map((field, i) => <input key={field.id} className="item" {...register("items." + i + ".text")} />)}
            <button id="add" type="button" onClick={() => append({ text: "item " + fields.length })}>add</button><button id="remove" type="button" onClick={() => remove(0)}>remove</button>
            <button id="send">send</button><button id="reset" type="button" onClick={() => reset()}>reset</button>
          </form>
        );
      }
      export default <Form />;`,
    steps: ["click('#send')", "type('#name', 'ab')", "type('#name', 'abc')", "click('#add')", "type('.item', 'two')", "click('#send')", "click('#remove')", "type('#age', '7')", "click('#send')", "click('#reset')"],
  },
  {
    library: "formik",
    app: `
      import { ErrorMessage, Field, FieldArray, Form, Formik } from "formik";
      const validate = ({ name }) => name.length < 2 ? { name: "short" } : {};
      export default (
        <Formik initialValues={{ name: "", isOn: false, items: ["a"] }} validate={validate} onSubmit={(values, { setSubmitting }) => { LOG("sent " + JSON.stringify(values)); setSubmitting(false); }}>
          {({ values, isSubmitting, errors }) => (
            <Form>
              <Field id="name" name="name" /><ErrorMessage name="name" component="b" /><Field id="on" type="checkbox" name="isOn" />
              <FieldArray name="items">{({ push, remove }) => (
                <p>{values.items.map((_, i) => <Field key={i} name={"items." + i} />)}<button id="add" type="button" onClick={() => push("item " + values.items.length)}>add</button>
                  <button id="remove" type="button" onClick={() => remove(0)}>remove</button></p>
              )}</FieldArray>
              <button id="send" type="submit">{isSubmitting ? "wait" : "send"}</button><i>{JSON.stringify(errors)}</i>
            </Form>
          )}
        </Formik>
      );`,
    steps: ["click('#send')", "type('#name', 'x')", "type('#name', 'xyz')", "click('#on')", "click('#add')", "click('#remove')", "click('#send')"],
  },
  {
    library: "react-select",
    app: `
      import { useState } from "react";
      import Select from "react-select";
      const options = ["red", "green", "blue"].map((value) => ({ value, label: value.toUpperCase() }));
      function Colors() {
        const [one, setOne] = useState(options[1]), [many, setMany] = useState([]);
        return (
          <div>
            <Select instanceId="one" inputId="one" value={one} options={options} isClearable onChange={(option) => { LOG("one " + option?.value); setOne(option); }} />
            <Select instanceId="many" inputId="many" isMulti value={many} options={options} onChange={(all) => { LOG("many " + all.map(({ value }) => value)); setMany(all); }} />
          </div>
        );
      }
      export default <Colors />;`,
    steps: ["$('#one').focus()", "press('#one', 'ArrowDown')", "press('#one', 'ArrowDown')", "press('#one', 'Enter')", "$('#many').focus()", "type('#many', 'r')", "press('#many', 'Enter')", "press('#many', 'Backspace')"],
  },
  {
    library: "react-window",
    app: `
      import { useState } from "react";
      import { List } from "react-window";
      const Row = ({ index, style, names }) => <div style={style}>{names[index]}</div>;
      function Names() {
        const [n, setN] = useState(100);
        return (
          <div>
            <button onClick={() => setN(n + 100)}>{n}</button>
            <List rowComponent={Row} rowCount={n} rowHeight={20} rowProps={{ names: Array.from({ length: n }, (_, i) => "row " + i) }} style={{ height: 120 }} />
          </div>
        );
      }
      export default <Names />;`,
    steps: ["click('button')", "$('[role=list]').scrollTop = 400", "$('[role=list]').scrollTop = 1900", "click('button')"],
  },
  {
    library: "react-virtualized-auto-sizer",
    app: `
      import { AutoSizer } from "react-virtualized-auto-sizer";
      export default <div id="around" style={{ width: 200, height: 100 }}><AutoSizer renderProp={({ width, height }) => <p>{width} x {height}</p>} /></div>;`,
    steps: ["$('#around').style.width = '150px'"],
  },
  {
    library: "styled-components",
    app: `
      import { useState } from "react";
      import styled, { ThemeProvider, createGlobalStyle, css, keyframes } from "styled-components";
      const appear = keyframes\`from { opacity: 0 } to { opacity: 1 }\`, Global = createGlobalStyle\`body { margin: 3px; }\`;
      const Button = styled.button\`color: \${({ $isOn, theme }) => $isOn ? "red" : theme.color}; \${({ $isOn }) => $isOn && css\`animation: \${appear} 1s;\`} &:hover { color: blue; }\`;
      const Framed = styled(Button).attrs(({ $isOn }) => ({ title: "on: " + !!$isOn }))\`border: 2px solid;\`;
      function Styles() {
        const [isOn, setOn] = useState(false);
        return (
          <ThemeProvider theme={{ color: isOn ? "green" : "black" }}>
            <Global /><Button id="button" $isOn={isOn} onClick={() => setOn(!isOn)}>button</Button><Framed $isOn={isOn} as={isOn ? "span" : undefined}>framed</Framed>
          </ThemeProvider>
        );
      }
      export default <Styles />;`,
    steps: ["click('#button')", "click('#button')", "click('#button')"],
  },
  {
    library: "@emotion/react",
    app: `
      import { useState } from "react";
      import { Global, ThemeProvider, css, jsx, useTheme } from "@emotion/react";
      import styled from "@emotion/styled";
      const Button = styled.button\`color: \${({ on }) => on ? "red" : "black"};\`;
      const Box = styled("div", { shouldForwardProp: (name) => name !== "isBig" })(({ isBig, theme }) => ({ fontSize: isBig ? 20 : 10, color: theme.color }));
      function Text() { return jsx("p", { css: css({ color: useTheme().color }), children: "text" }); }
      function Styles() {
        const [isOn, setOn] = useState(false);
        return (
          <ThemeProvider theme={{ color: isOn ? "green" : "gray" }}>
            <Global styles={{ body: { margin: isOn ? 1 : 2 } }} /><Button on={isOn ? 1 : undefined} onClick={() => setOn(!isOn)}>button</Button><Box isBig={isOn}>box</Box><Text />
          </ThemeProvider>
        );
      }
      export default <Styles />;`,
    steps: ["click('button')", "click('button')"],
  },
  {
    library: "@radix-ui/react-dialog",
    app: `
      import { useState } from "react";
      import * as Dialog from "@radix-ui/react-dialog";
      function Question() {
        const [isOpen, setOpen] = useState(false);
        return (
          <Dialog.Root open={isOpen} onOpenChange={(isOpen) => { LOG("open " + isOpen); setOpen(isOpen); }}>
            <Dialog.Trigger id="open">open</Dialog.Trigger>
            <Dialog.Portal>
              <Dialog.Overlay className="behind" />
              <Dialog.Content><Dialog.Title>title</Dialog.Title><Dialog.Description>text</Dialog.Description><input /><Dialog.Close id="close">close</Dialog.Close></Dialog.Content>
            </Dialog.Portal>
          </Dialog.Root>
        );
      }
      export default <Question />;`,
    steps: ["click('#open')", "click('#close')", "click('#open')", "press('input', 'Escape')"],
  },
  {
    library: "@headlessui/react",
    app: `
      import { useState } from "react";
      import { Disclosure, DisclosureButton, DisclosurePanel, Menu, MenuButton, MenuItem, MenuItems, Switch, Tab, TabGroup, TabList, TabPanel, TabPanels } from "@headlessui/react";
      function All() {
        const [isOn, setOn] = useState(false);
        return (
          <div>
            <Switch id="switch" checked={isOn} onChange={setOn}>{String(isOn)}</Switch>
            <Disclosure><DisclosureButton id="more">more</DisclosureButton><DisclosurePanel>panel</DisclosurePanel></Disclosure>
            <TabGroup>
              <TabList><Tab id="tab-1">1</Tab><Tab id="tab-2">2</Tab></TabList><TabPanels><TabPanel>one</TabPanel><TabPanel>two</TabPanel></TabPanels>
            </TabGroup>
            <Menu><MenuButton>menu</MenuButton><MenuItems><MenuItem><a href="#1">first</a></MenuItem><MenuItem><button onClick={() => LOG("second")}>second</button></MenuItem></MenuItems></Menu>
          </div>
        );
      }
      export default <All />;`,
    steps: ["click('#switch')", "click('#more')", "click('#more')", "click('#tab-2')", "click('#switch')"],
  },
  {
    library: "react-spring",
    app: `
      import { useState } from "react";
      import { animated, useSpring } from "react-spring";
      function Moves() {
        const [isOn, setOn] = useState(false), { x } = useSpring({ x: isOn ? 1 : 0, immediate: true });
        return <div><button onClick={() => setOn(!isOn)}>{String(isOn)}</button><animated.p style={{ opacity: x }}>{x.to((x) => x.toFixed(1))}</animated.p></div>;
      }
      export default <Moves />;`,
    steps: ["click('button')", "click('button')"],
  },
  {
    library: "framer-motion",
    app: `
      import { useState } from "react";
      import { AnimatePresence, MotionConfig, motion } from "framer-motion";
      function Moves() {
        const [isOn, setOn] = useState(true);
        return (
          <MotionConfig transition={{ duration: 0 }}>
            <button onClick={() => setOn(!isOn)}>{String(isOn)}</button>
            <AnimatePresence>{isOn && <motion.p key="text" initial={{ opacity: 0 }} animate={{ opacity: 1 }} exit={{ opacity: 0 }} onAnimationComplete={() => LOG("done")}>text</motion.p>}</AnimatePresence>
            <motion.i animate={{ x: isOn ? 0 : 10 }}>moves</motion.i>
          </MotionConfig>
        );
      }
      export default <Moves />;`,
    steps: ["click('button')", "click('button')"],
  },
  {
    library: "react-dnd",
    app: `
      import { DndProvider, useDrag, useDrop } from "react-dnd";
      const backend = () => ({ setup() {}, teardown() {}, connectDragSource: () => () => {}, connectDragPreview: () => () => {}, connectDropTarget: () => () => {} });
      function Item() { const [isDragged, ref] = useDrag({ type: "item", item: { id: 1 }, collect: (monitor) => monitor.isDragging() }); return <p ref={ref}>{String(isDragged)}</p>; }
      function Target() { const [isOver, ref] = useDrop({ accept: "item", collect: (monitor) => monitor.isOver() }); return <div ref={ref}>{String(isOver)}</div>; }
      export default <DndProvider backend={backend}><Item /><Target /></DndProvider>;`,
    steps: [],
  },
  {
    library: "react-i18next",
    app: `
      import i18n from "i18next";
      import { Trans, initReactI18next, useTranslation } from "react-i18next";
      i18n.use(initReactI18next).init({
        lng: "en", fallbackLng: "en", interpolation: { escapeValue: false },
        resources: {
          en: { translation: { hi: "Hi {{name}}", rich: "a <1>bold</1> word", n_one: "one", n_other: "{{count}} of them" } },
          de: { translation: { hi: "Hallo {{name}}", rich: "ein <1>fettes</1> Wort", n_one: "eins", n_other: "{{count}} davon" } },
        },
      });
      function Texts() {
        const { t, i18n } = useTranslation();
        return (
          <div>
            <p>{t("hi", { name: "Ada" })}</p><p><Trans i18nKey="rich">a <b>bold</b> word</Trans></p><i>{t("n", { count: 2 })}</i>
            <button onClick={() => i18n.changeLanguage(i18n.language === "en" ? "de" : "en")}>{i18n.language}</button>
          </div>
        );
      }
      export default <Texts />;`,
    steps: ["click('button')", "click('button')"],
  },
  {
    library: "react-router",
    app: `
      import { Link, MemoryRouter, NavLink, Outlet, Route, Routes, useLocation, useNavigate, useParams, useSearchParams } from "react-router";
      function User() {
        const { id } = useParams(), navigate = useNavigate(), [search, setSearch] = useSearchParams();
        return <p>user {id} {search.get("tab")}<button id="back" onClick={() => navigate(-1)}>back</button><button id="tab" onClick={() => setSearch({ tab: "of " + id })}>tab</button></p>;
      }
      function Around() {
        const { pathname, search } = useLocation();
        return (
          <div>
            <NavLink id="home" to="/">home</NavLink><NavLink id="user-1" to="/user/1">one</NavLink><Link id="user-2" to="/user/2?tab=a">two</Link><Link id="nowhere" to="/nowhere">nowhere</Link>
            <i>{pathname + search}</i><Outlet />
          </div>
        );
      }
      export default (
        <MemoryRouter><Routes>
          <Route element={<Around />}><Route index element={<b>home</b>} /><Route path="user/:id" element={<User />} /><Route path="*" element={<s>nothing</s>} /></Route>
        </Routes></MemoryRouter>
      );`,
    steps: ["click('#user-1')", "click('#tab')", "click('#user-2')", "click('#back')", "click('#nowhere')", "click('#home')"],
  },
  {
    library: "react-helmet-async",
    app: `
      import { useState } from "react";
      import { Helmet, HelmetProvider } from "react-helmet-async";
      function Page() {
        const [n, setN] = useState(0);
        return (
          <HelmetProvider>
            <Helmet><title>{"page " + n}</title><meta name="description" content={"text " + n} />{n % 2 === 1 && <link rel="canonical" href={"/" + n} />}</Helmet><button onClick={() => setN(n + 1)}>{n}</button>
            {n === 2 && <Helmet><title>inner</title></Helmet>}
          </HelmetProvider>
        );
      }
      export default <Page />;`,
    steps: ["click('button')", "click('button')", "click('button')"],
  },
  {
    library: "recharts",
    app: `
      import { useState } from "react";
      import { Bar, BarChart, CartesianGrid, Legend, Line, LineChart, Pie, PieChart, Tooltip, XAxis, YAxis } from "recharts";
      const values = [{ name: "a", x: 3, y: 1 }, { name: "b", x: 5, y: 4 }, { name: "c", x: 2, y: 6 }];
      function Charts() {
        const [n, setN] = useState(1), data = values.map((value) => ({ ...value, x: value.x * n }));
        return (
          <div>
            <button onClick={() => setN(n + 1)}>{n}</button>
            <LineChart width={300} height={150} data={data}>
              <CartesianGrid /><XAxis dataKey="name" /><YAxis /><Tooltip /><Legend /><Line dataKey="x" isAnimationActive={false} /><Line dataKey="y" isAnimationActive={false} />
            </LineChart>
            <BarChart width={200} height={100} data={data}><Bar dataKey="x" isAnimationActive={false} /></BarChart>
            <PieChart width={100} height={100}><Pie data={data} dataKey="x" isAnimationActive={false} /></PieChart>
          </div>
        );
      }
      export default <Charts />;`,
    steps: ["click('button')", "click('button')"],
  },
  {
    library: "@mui/material",
    app: `
      import { useState } from "react";
      import { Accordion, AccordionDetails, AccordionSummary, Alert, Button, Checkbox, CssBaseline, Dialog, DialogActions, DialogContent, DialogTitle, FormControlLabel, Switch, Tab, Tabs,
        TextField, ThemeProvider, createTheme } from "@mui/material";
      const light = createTheme(), dark = createTheme({ palette: { mode: "dark" } });
      function All() {
        const [isOpen, setOpen] = useState(false), [tab, setTab] = useState(0), [text, setText] = useState(""), [isDark, setDark] = useState(false);
        return (
          <ThemeProvider theme={isDark ? dark : light}>
            <CssBaseline /><Button id="open" variant="contained" disableRipple onClick={() => setOpen(true)}>open</Button>
            <Switch id="dark" disableRipple checked={isDark} onChange={(event) => setDark(event.target.checked)} />
            <TextField id="text" label="Name" value={text} onChange={(event) => setText(event.target.value)} error={text.length > 2} helperText={text} />
            <FormControlLabel control={<Checkbox id="check" disableRipple />} label="check" />
            <Tabs value={tab} onChange={(_, tab) => setTab(tab)}><Tab id="tab-0" disableRipple label="one" /><Tab id="tab-1" disableRipple label="two" /></Tabs>
            {tab === 1 && <Alert severity="info">second</Alert>}
            <Accordion disableGutters slotProps={{ transition: { timeout: 0 } }}><AccordionSummary id="more">more</AccordionSummary><AccordionDetails>details</AccordionDetails></Accordion>
            <Dialog open={isOpen} transitionDuration={0} onClose={() => setOpen(false)}>
              <DialogTitle>title</DialogTitle><DialogContent>text</DialogContent><DialogActions><Button id="ok" disableRipple onClick={() => setOpen(false)}>ok</Button></DialogActions>
            </Dialog>
          </ThemeProvider>
        );
      }
      export default <All />;`,
    steps: ["type('#text', 'ab')", "type('#text', 'abc')", "click('#check')", "click('#tab-1')", "click('#open')", "click('#ok')", "click('#dark')", "click('#more')"],
  },
  {
    library: "antd",
    app: `
      import { useState } from "react";
      import { Button, Checkbox, Collapse, ConfigProvider, Input, Modal, Radio, Steps, Switch, Tag } from "antd";
      function All() {
        const [text, setText] = useState(""), [isOpen, setOpen] = useState(false), [step, setStep] = useState(0);
        return (
          <ConfigProvider theme={{ token: { motion: false } }} wave={{ disabled: true }}>
            <Button id="open" type="primary" onClick={() => setOpen(true)}>open</Button><Input id="text" value={text} onChange={(event) => setText(event.target.value)} allowClear />
            <Checkbox id="check">check</Checkbox><Radio.Group defaultValue="a"><Radio value="a">A</Radio><Radio id="radio" value="b">B</Radio></Radio.Group><Switch id="switch" /><Tag>{text}</Tag>
            <Steps current={step} onChange={setStep} items={[{ title: "one" }, { title: "two" }]} /><Collapse items={[{ key: 1, label: "more", children: "panel" }]} />
            <Modal title="title" open={isOpen} onOk={() => setOpen(false)} onCancel={() => setOpen(false)}>text</Modal>
          </ConfigProvider>
        );
      }
      export default <All />;`,
    steps: ["type('#text', 'ab')", "click('#check')", "click('#radio')", "click('#switch')", "click('#open')", "click('.ant-modal-footer button')", "click('.ant-collapse-header')"],
  },
];
