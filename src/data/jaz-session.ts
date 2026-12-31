export interface JazProvider {
  id: string;
  label: string;
  model: string;
  kind: 'proprietary' | 'open';
  note: string;
}

export interface JazVarSnapshot {
  name: string;
  type: string;
  pyRepr: string;
  agentView: string;
  highlight?: 'new' | 'used';
}

export interface JazTraceStep {
  index: number;
  code: string;
  output: string;
}

export interface JazSessionStep {
  id: string;
  mode: 'python' | 'agent' | 'meta';
  promptSymbol: '>>>' | '>' | '!';
  input: string;
  caption: string;
  /** Optional provider note shown when user flips providers */
  usesModel: boolean;
  traces?: JazTraceStep[];
  output?: string;
  /** Inline SVG chart flag for the matplotlib figure step */
  showChart?: boolean;
  vars: JazVarSnapshot[];
  /** Highlight a specific var in the ?var inspector automatically */
  inspectVar?: string;
}

export const JAZ_PROVIDERS: JazProvider[] = [
  {
    id: 'openai',
    label: 'OpenAI',
    model: 'openai/gpt-5.4-mini',
    kind: 'proprietary',
    note: 'Routed via LiteLLM · reads OPENAI_API_KEY',
  },
  {
    id: 'gemini',
    label: 'Gemini',
    model: 'gemini/gemini-3-flash-preview',
    kind: 'proprietary',
    note: 'Routed via LiteLLM · reads GEMINI_API_KEY',
  },
  {
    id: 'anthropic',
    label: 'Anthropic',
    model: 'anthropic/claude-sonnet-4-6',
    kind: 'proprietary',
    note: 'Routed via LiteLLM · reads ANTHROPIC_API_KEY',
  },
  {
    id: 'open',
    label: 'Open Weights',
    model: 'sglang/qwen3-coder-30b',
    kind: 'open',
    note: 'Self-hosted via SGLangLLM or local Ollama · zero cloud vendor',
  },
];

const DF_REPR = `     species     island  bill_length_mm  body_mass_g
0     Adelie  Torgersen            39.1       3750.0
1     Adelie  Torgersen            39.5       3800.0
...      ...        ...             ...          ...
341   Gentoo     Biscoe            50.4       5750.0
[344 rows x 7 columns]`;

const DF_AGENT = `DataFrame(shape=(344, 7))
columns: ['species', 'island', 'bill_length_mm', 'bill_depth_mm',
          'flipper_length_mm', 'body_mass_g', 'sex']
dtypes:  species: object, body_mass_g: float64, ...
head(3): Adelie/3750g, Adelie/3800g, Adelie/3250g`;

export const JAZ_SESSION_STEPS: JazSessionStep[] = [
  {
    id: 'load-df',
    mode: 'python',
    promptSymbol: '>>>',
    input: "import pandas as pd; df = pd.read_csv('penguins.csv')",
    caption: 'Start in plain Python. Your DataFrame lives right in session memory—zero upload, zero JSON wrapper.',
    usesModel: false,
    output: '# Loaded 344 rows × 7 columns into local Python memory.',
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
        highlight: 'new',
      },
    ],
  },
  {
    id: 'inspect-df',
    mode: 'meta',
    promptSymbol: '>',
    input: '?df',
    caption: 'Before sending anything to a model, ask ?df to audit the exact representation the agent will see.',
    usesModel: false,
    output: DF_AGENT,
    inspectVar: 'df',
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
        highlight: 'used',
      },
    ],
  },
  {
    id: 'typed-heaviest',
    mode: 'agent',
    promptSymbol: '>',
    input: 'heaviest: str <- the heaviest species in {df}, on average',
    caption: 'Pass {df} by reference and bind a typed Python string directly back into your session with <-.',
    usesModel: true,
    traces: [
      {
        index: 0,
        code: "df.groupby('species')['body_mass_g'].mean().sort_values(ascending=False)",
        output: `species
Gentoo       5076.016260
Chinstrap    3733.088235
Adelie       3700.662252
Name: body_mass_g, dtype: float64`,
      },
    ],
    output: "heaviest: str = 'Gentoo'",
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
        highlight: 'used',
      },
      {
        name: 'heaviest',
        type: 'str',
        pyRepr: "'Gentoo'",
        agentView: "str('Gentoo')",
        highlight: 'new',
      },
    ],
  },
  {
    id: 'typed-count',
    mode: 'agent',
    promptSymbol: '>',
    input: 'n: int <- how many valid rows in {df} belong to {heaviest}?',
    caption: 'Chain live variables immediately. Swap the model above—the same {df} and {heaviest} stay in memory.',
    usesModel: true,
    traces: [
      {
        index: 0,
        code: "int(df.loc[df['species'] == heaviest, 'body_mass_g'].notna().sum())",
        output: '123',
      },
    ],
    output: 'n: int = 123',
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
        highlight: 'used',
      },
      {
        name: 'heaviest',
        type: 'str',
        pyRepr: "'Gentoo'",
        agentView: "str('Gentoo')",
        highlight: 'used',
      },
      {
        name: 'n',
        type: 'int',
        pyRepr: '123',
        agentView: 'int(123)',
        highlight: 'new',
      },
    ],
  },
  {
    id: 'list-vars',
    mode: 'meta',
    promptSymbol: '>',
    input: '/vars',
    caption: 'Inspect your shared session namespace at any time. Everything is ordinary Python state.',
    usesModel: false,
    output: `  df        DataFrame   (344 × 7)
  heaviest  str         'Gentoo'
  n         int         123`,
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
      },
      {
        name: 'heaviest',
        type: 'str',
        pyRepr: "'Gentoo'",
        agentView: "str('Gentoo')",
      },
      {
        name: 'n',
        type: 'int',
        pyRepr: '123',
        agentView: 'int(123)',
      },
    ],
  },
  {
    id: 'plot-figure',
    mode: 'agent',
    promptSymbol: '>',
    input: '> plot mean body_mass_g by species in {df}, highlighting {heaviest}, and return the matplotlib Figure',
    caption: 'Because the agent runs inside Python, it can return any live Python object—even a Matplotlib Figure.',
    usesModel: true,
    traces: [
      {
        index: 0,
        code: `import matplotlib.pyplot as plt
means = df.groupby('species')['body_mass_g'].mean().sort_values()
fig, ax = plt.subplots(figsize=(5.5, 2.4))
colors = ['#8a5a00' if s == heaviest else '#1f4e8c' for s in means.index]
ax.barh(means.index, means.values, color=colors)
ax.set_xlabel('Mean body mass (g)')
fig`,
        output: '<Figure size 550x240 with 1 Axes>',
      },
    ],
    output: '_ = <Figure size 550x240 with 1 Axes>',
    showChart: true,
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
        highlight: 'used',
      },
      {
        name: 'heaviest',
        type: 'str',
        pyRepr: "'Gentoo'",
        agentView: "str('Gentoo')",
        highlight: 'used',
      },
      {
        name: 'n',
        type: 'int',
        pyRepr: '123',
        agentView: 'int(123)',
      },
      {
        name: '_',
        type: 'Figure',
        pyRepr: '<Figure size 550x240 with 1 Axes>',
        agentView: 'matplotlib.figure.Figure (550×240, 1 Axes)',
        highlight: 'new',
      },
    ],
  },
  {
    id: 'toggle-python',
    mode: 'python',
    promptSymbol: '!',
    input: '!',
    caption: 'Press ! (or Esc) to toggle back to raw Python REPL mode. No model call, no token cost, full control.',
    usesModel: false,
    output: 'Switched to Python mode (>>>). Previous return value is bound to _.',
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
      },
      {
        name: 'heaviest',
        type: 'str',
        pyRepr: "'Gentoo'",
        agentView: "str('Gentoo')",
      },
      {
        name: 'n',
        type: 'int',
        pyRepr: '123',
        agentView: 'int(123)',
      },
      {
        name: '_',
        type: 'Figure',
        pyRepr: '<Figure size 550x240 with 1 Axes>',
        agentView: 'matplotlib.figure.Figure (550×240, 1 Axes)',
      },
    ],
  },
  {
    id: 'save-figure',
    mode: 'python',
    promptSymbol: '>>>',
    input: "_.savefig('weights.png', dpi=200); print(f'Saved {heaviest} chart (n={n})')",
    caption: 'Compute directly with _ and your bound variables in ordinary Python. Your harness never gets in the way.',
    usesModel: false,
    output: 'Saved Gentoo chart (n=123)',
    vars: [
      {
        name: 'df',
        type: 'DataFrame',
        pyRepr: DF_REPR,
        agentView: DF_AGENT,
      },
      {
        name: 'heaviest',
        type: 'str',
        pyRepr: "'Gentoo'",
        agentView: "str('Gentoo')",
        highlight: 'used',
      },
      {
        name: 'n',
        type: 'int',
        pyRepr: '123',
        agentView: 'int(123)',
        highlight: 'used',
      },
      {
        name: '_',
        type: 'Figure',
        pyRepr: '<Figure size 550x240 with 1 Axes>',
        agentView: 'matplotlib.figure.Figure (550×240, 1 Axes)',
        highlight: 'used',
      },
    ],
  },
];
