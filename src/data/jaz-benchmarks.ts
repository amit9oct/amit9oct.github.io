export interface TurnMetric {
  turn: string;
  label: string;
  jazWallS: number;
  jazCostUsd: number;
  jazCalls: number;
  ccWallS: number | null;
  ccCostUsd: number | null;
  ccTurns: number | null;
  ccNote?: string;
}

export interface BenchmarkScenario {
  id: string;
  shortLabel: string;
  title: string;
  domain: string;
  order: string;
  jazWallS: number;
  ccWallS: number;
  ccTimedOut?: boolean;
  jazCostUsd: number;
  ccCostUsd: number;
  jazCalls: number;
  ccTurns: number;
  jazFilesNote: string;
  ccFilesNote: string;
  speedupText: string;
  costRatioText: string;
  takeaway: string;
  turns: TurnMetric[];
}

export const BENCHMARK_MODEL = 'claude-sonnet-4-6';

export const BENCHMARK_SCENARIOS: BenchmarkScenario[] = [
  {
    id: '1b',
    shortLabel: '1 · Yen Crash',
    title: 'The August 2024 Japanese Yen Carry-Trade Crash',
    domain: 'Live FRED FX & Equity Data',
    order: 'Claude Code → JAZ',
    jazWallS: 72.36,
    ccWallS: 556.95,
    jazCostUsd: 0.12,
    ccCostUsd: 0.7879,
    jazCalls: 8,
    ccTurns: 35,
    jazFilesNote: '1 file (yen_carry_crash.png only)',
    ccFilesNote: '5 files (3 Python scripts + CSV + PNG)',
    speedupText: '7.7× faster',
    costRatioText: '6.6× cheaper',
    takeaway:
      'Both found identical numbers (Aug 5, 2024 crash, -12.4% Nikkei, +0.404 Nikkei–USD/JPY corr), but JAZ kept yen_df hot in RAM and saved _ in 0.45s at $0.00.',
    turns: [
      { turn: 'T1', label: 'Fetch 5 live FRED CSVs & align', jazWallS: 24.91, jazCostUsd: 0.0443, jazCalls: 2, ccWallS: 128.63, ccCostUsd: 0.0833, ccTurns: 8 },
      { turn: 'T2', label: 'Find crash day, USD/JPY move & VIX peak', jazWallS: 11.76, jazCostUsd: 0.0214, jazCalls: 2, ccWallS: 49.60, ccCostUsd: 0.0644, ccTurns: 2 },
      { turn: 'T3', label: 'Tokyo → Wall St spillover + Dec 2026 check', jazWallS: 23.63, jazCostUsd: 0.0396, jazCalls: 3, ccWallS: 201.13, ccCostUsd: 0.2877, ccTurns: 11 },
      { turn: 'T4', label: 'Build 3-panel annotated Matplotlib figure', jazWallS: 11.61, jazCostUsd: 0.0148, jazCalls: 1, ccWallS: 177.58, ccCostUsd: 0.3525, ccTurns: 14 },
      { turn: 'T5', label: 'Save _ via raw Python (!) — zero LLM call', jazWallS: 0.45, jazCostUsd: 0.0, jazCalls: 0, ccWallS: null, ccCostUsd: null, ccTurns: null, ccNote: 'Included in T4' },
    ],
  },
  {
    id: '2',
    shortLabel: '2 · Click #3449',
    title: 'Fixing Click 8.4.0 Regression #3449',
    domain: 'Real Public GitHub Repo',
    order: 'JAZ → Claude Code',
    jazWallS: 325.31,
    ccWallS: 657.27,
    jazCostUsd: 0.8021,
    ccCostUsd: 2.9925,
    jazCalls: 71,
    ccTurns: 77,
    jazFilesNote: 'Surgical 8-line MaybeStripAnsi.close() fix + test',
    ccFilesNote: 'Modified get_pager_file + docstrings + test',
    speedupText: '2.0× faster',
    costRatioText: '3.7× cheaper',
    takeaway:
      'Even on Claude Code’s home turf (multi-file repo debugging + pytest), both nailed the borrowed-stdout bug—while JAZ used 1.59M prompt tokens vs Claude Code’s 6.15M.',
    turns: [
      { turn: 'T1', label: 'Reproduce #3449 & isolate root cause', jazWallS: 62.12, jazCostUsd: 0.1577, jazCalls: 21, ccWallS: 196.41, ccCostUsd: 0.7881, ccTurns: 30 },
      { turn: 'T2', label: 'Patch src/click, add test & run pytest', jazWallS: 130.06, jazCostUsd: 0.2334, jazCalls: 22, ccWallS: 173.06, ccCostUsd: 0.7743, ccTurns: 23 },
      { turn: 'T3', label: 'Audit sibling code paths & summarize diff', jazWallS: 133.13, jazCostUsd: 0.4110, jazCalls: 28, ccWallS: 287.81, ccCostUsd: 1.4301, ccTurns: 24 },
    ],
  },
  {
    id: '3a',
    shortLabel: '3A · Game of Life',
    title: 'Conway’s Game of Life: Chaos to Glider-Gun Strike',
    domain: 'Live Scientific Simulation',
    order: 'Claude Code → JAZ',
    jazWallS: 144.99,
    ccWallS: 897.0,
    ccTimedOut: true,
    jazCostUsd: 0.2675,
    ccCostUsd: 0.9966,
    jazCalls: 14,
    ccTurns: 29,
    jazFilesNote: '1 file (202 KB life_replay.gif, 0 helper scripts)',
    ccFilesNote: '13 files (67 KB across 4 scripts + 5 .npy checkpoints + 4.8 MB GIF)',
    speedupText: '>6.2× faster',
    costRatioText: '>3.7× cheaper',
    takeaway:
      'JAZ mutated the live 64×64 universe in RAM across 320 generations in 2.4 min. Claude Code spent 10 min on T1–T3 writing 5 .npy checkpoints, then hit the 300s timeout on T4.',
    turns: [
      { turn: 'T1', label: 'Seed R-pentomino & simulate 200 gens', jazWallS: 19.79, jazCostUsd: 0.0588, jazCalls: 2, ccWallS: 117.84, ccCostUsd: 0.1575, ccTurns: 7 },
      { turn: 'T2', label: 'Live census (still lifes, blinkers, peak)', jazWallS: 33.22, jazCostUsd: 0.0517, jazCalls: 2, ccWallS: 260.51, ccCostUsd: 0.4239, ccTurns: 12 },
      { turn: 'T3', label: 'Drop Gosper Glider Gun mid-run (+120 gens)', jazWallS: 35.94, jazCostUsd: 0.0724, jazCalls: 3, ccWallS: 218.65, ccCostUsd: 0.4152, ccTurns: 10 },
      { turn: 'T4', label: 'Render 320-gen animated GIF & frame data', jazWallS: 56.04, jazCostUsd: 0.0846, jazCalls: 7, ccWallS: 300.0, ccCostUsd: null, ccTurns: null, ccNote: 'Timed out at 300s' },
    ],
  },
  {
    id: '3b',
    shortLabel: '3B · Live Snake',
    title: 'Snake Arena: Mid-Game Natural-Language Rule Changes',
    domain: 'Live Interactive Game',
    order: 'JAZ → Claude Code',
    jazWallS: 131.40,
    ccWallS: 436.94,
    jazCostUsd: 0.2470,
    ccCostUsd: 0.7739,
    jazCalls: 15,
    ccTurns: 21,
    jazFilesNote: 'Hot-patched live game in RAM (0 rewrite scripts)',
    ccFilesNote: '66.5 KB across snake_game.py → v2 → v3 → export_replay.py',
    speedupText: '3.3× faster',
    costRatioText: '3.1× cheaper',
    takeaway:
      'JAZ hot-patched portals, golden apples, hazard walls, and a BFS planner directly onto the live Python game object. Claude Code had to write v1 → v2 → v3 scripts replaying from step 0.',
    turns: [
      { turn: 'T1', label: 'Start 16×16 live Snake (greedy, 25 steps)', jazWallS: 18.92, jazCostUsd: 0.0590, jazCalls: 2, ccWallS: 70.58, ccCostUsd: 0.1077, ccTurns: 4 },
      { turn: 'T2', label: 'Mid-game: wrap portals + golden +5 apple', jazWallS: 25.97, jazCostUsd: 0.0411, jazCalls: 2, ccWallS: 91.64, ccCostUsd: 0.1368, ccTurns: 4 },
      { turn: 'T3', label: 'Mid-game: 3 hazards + BFS safe-tail AI', jazWallS: 25.59, jazCostUsd: 0.0372, jazCalls: 2, ccWallS: 123.68, ccCostUsd: 0.2064, ccTurns: 4 },
      { turn: 'T4', label: 'Export continuous 111-frame replay & GIF', jazWallS: 60.92, jazCostUsd: 0.1097, jazCalls: 9, ccWallS: 151.04, ccCostUsd: 0.3230, ccTurns: 9 },
    ],
  },
];
