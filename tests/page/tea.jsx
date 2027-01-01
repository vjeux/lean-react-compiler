// A list whose current step moves with each click. It keeps the Rules of React.
import { useState } from "react";

function StepList({ steps, current }) {
  const items = steps.filter((step) => step.isNeeded !== false);
  return (
    <ul>
      {items.map((step, i) => (
        <li key={step.name}>
          {i === current ? <strong>{step.name}</strong> : step.name}
          {i < current && " (done)"}
        </li>
      ))}
    </ul>
  );
}

function TeaTimer({ title, steps }) {
  const [step, setStep] = useState(0);
  const last = steps.length - 2;
  return (
    <div onClick={() => setStep(step === last ? 0 : step + 1)}>
      <h1>{title}: </h1>
      <StepList steps={steps} current={step} />
    </div>
  );
}

const steps = [{ name: "Boil the water" }, { name: "Add sugar", isNeeded: false }, { name: "Steep the tea" }, { name: "Enjoy" }];
export default <TeaTimer title="Tea" steps={steps} />;
