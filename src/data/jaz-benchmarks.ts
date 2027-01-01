export interface RunTrial {
  run: string;
  order: string;
  jazWallS: number;
  jazCostUsd: number;
  jazCalls: number;
  ccWallS: number;
  ccCostUsd: number;
  ccTurns: number;
  ccTimedOut?: boolean;
}

export interface BenchmarkScenario {
  id: string;
  shortLabel: string;
  title: string;
  domain: string;
  jazWallMean: number;
  jazWallMin: number;
  jazWallMax: number;
  jazWallStd: number;
  ccWallMean: number;
  ccWallMin: number;
  ccWallMax: number;
  ccWallStd: number;
  jazCostMean: number;
  jazCostMin: number;
  jazCostMax: number;
  ccCostMean: number;
  ccCostMin: number;
  ccCostMax: number;
  jazCallsMean: number;
  ccTurnsMean: number;
  speedupText: string;
  costRatioText: string;
  ccAnyTimeout?: boolean;
  jazFilesNote: string;
  ccFilesNote: string;
  takeaway: string;
  runs: RunTrial[];
}

export const BENCHMARK_MODEL = 'claude-sonnet-4-6';
export const BENCHMARK_RUNS = 3;

export const BENCHMARK_SCENARIOS: BenchmarkScenario[] = [
  {
    id: '1b',
    shortLabel: '1 · Yen Crash',
    title: 'The August 2024 Japanese Yen Carry-Trade Crash',
    domain: 'Live FRED FX & Equity Data',
    jazWallMean: 81.06,
    jazWallMin: 72.36,
    jazWallMax: 87.18,
    jazWallStd: 7.74,
    ccWallMean: 584.09,
    ccWallMin: 556.95,
    ccWallMax: 636.52,
    ccWallStd: 45.41,
    jazCostMean: 0.1357,
    jazCostMin: 0.12,
    jazCostMax: 0.1449,
    ccCostMean: 0.8256,
    ccCostMin: 0.7879,
    ccCostMax: 0.8677,
    jazCallsMean: 9.0,
    ccTurnsMean: 32.3,
    speedupText: '7.2× faster',
    costRatioText: '6.1× cheaper',
    jazFilesNote: '1 file (yen_carry_crash.png only)',
    ccFilesNote: '5 files (3 Python scripts + CSV + PNG)',
    takeaway:
      'Across all 3 runs (regardless of which harness ran first), JAZ kept yen_df hot in RAM and stayed within 72–87s ($0.12–$0.14), while Claude Code spent 9.3–10.6 min ($0.79–$0.87) writing helper scripts.',
    runs: [
      { run: 'Run 1', order: 'Claude → JAZ', jazWallS: 72.36, jazCostUsd: 0.12, jazCalls: 8, ccWallS: 556.95, ccCostUsd: 0.7879, ccTurns: 35 },
      { run: 'Run 2', order: 'JAZ → Claude', jazWallS: 83.64, jazCostUsd: 0.1423, jazCalls: 10, ccWallS: 636.52, ccCostUsd: 0.8677, ccTurns: 30 },
      { run: 'Run 3', order: 'Claude → JAZ', jazWallS: 87.18, jazCostUsd: 0.1449, jazCalls: 9, ccWallS: 558.81, ccCostUsd: 0.8211, ccTurns: 32 },
    ],
  },
  {
    id: '2',
    shortLabel: '2 · Click #3449',
    title: 'Fixing Click 8.4.0 Regression #3449',
    domain: 'Real Public GitHub Repo',
    jazWallMean: 293.45,
    jazWallMin: 273.7,
    jazWallMax: 325.31,
    jazWallStd: 27.85,
    ccWallMean: 637.63,
    ccWallMin: 563.24,
    ccWallMax: 692.38,
    ccWallStd: 66.77,
    jazCostMean: 0.7643,
    jazCostMin: 0.7246,
    jazCostMax: 0.8021,
    ccCostMean: 2.8289,
    ccCostMin: 2.5985,
    ccCostMax: 2.9925,
    jazCallsMean: 60.0,
    ccTurnsMean: 79.3,
    speedupText: '2.2× faster',
    costRatioText: '3.7× cheaper',
    jazFilesNote: 'Surgical patch in src/click/_termui_impl.py + regression test',
    ccFilesNote: 'Modified get_pager_file + extra formatting + regression test',
    takeaway:
      'Even on Claude Code’s home turf (multi-file repo debugging + pytest), both succeeded 3/3 times—while JAZ averaged 4.9 min ($0.76) vs Claude Code’s 10.6 min ($2.83).',
    runs: [
      { run: 'Run 1', order: 'JAZ → Claude', jazWallS: 325.31, jazCostUsd: 0.8021, jazCalls: 71, ccWallS: 657.27, ccCostUsd: 2.9925, ccTurns: 77 },
      { run: 'Run 2', order: 'Claude → JAZ', jazWallS: 273.7, jazCostUsd: 0.7663, jazCalls: 59, ccWallS: 692.38, ccCostUsd: 2.8958, ccTurns: 85 },
      { run: 'Run 3', order: 'JAZ → Claude', jazWallS: 281.34, jazCostUsd: 0.7246, jazCalls: 50, ccWallS: 563.24, ccCostUsd: 2.5985, ccTurns: 76 },
    ],
  },
  {
    id: '3a',
    shortLabel: '3A · Game of Life',
    title: 'Conway’s Game of Life: Chaos to Glider-Gun Strike',
    domain: 'Live Scientific Simulation',
    jazWallMean: 126.26,
    jazWallMin: 99.47,
    jazWallMax: 144.99,
    jazWallStd: 23.81,
    ccWallMean: 789.19,
    ccWallMin: 586.39,
    ccWallMax: 897.0,
    ccWallStd: 175.75,
    jazCostMean: 0.2287,
    jazCostMin: 0.1887,
    jazCostMax: 0.2675,
    ccCostMean: 1.1746,
    ccCostMin: 0.9363,
    ccCostMax: 1.5908,
    jazCallsMean: 10.7,
    ccTurnsMean: 32.3,
    speedupText: '6.3× faster',
    costRatioText: '5.1× cheaper',
    ccAnyTimeout: true,
    jazFilesNote: '1 file (202 KB life_replay.gif, 0 helper scripts)',
    ccFilesNote: '4 separate scripts + 5 .npy checkpoints + multi-MB GIF',
    takeaway:
      'JAZ mutated the live 64×64 universe in RAM in 1.7–2.4 min ($0.19–$0.27). Claude Code averaged 13.2 min ($1.17, hitting a 300s T4 timeout in Run 1) serializing .npy checkpoints across scripts.',
    runs: [
      { run: 'Run 1', order: 'Claude → JAZ', jazWallS: 144.99, jazCostUsd: 0.2675, jazCalls: 14, ccWallS: 897.0, ccCostUsd: 0.9966, ccTurns: 43, ccTimedOut: true },
      { run: 'Run 2', order: 'JAZ → Claude', jazWallS: 99.47, jazCostUsd: 0.1887, jazCalls: 9, ccWallS: 586.39, ccCostUsd: 0.9363, ccTurns: 25 },
      { run: 'Run 3', order: 'Claude → JAZ', jazWallS: 134.32, jazCostUsd: 0.2298, jazCalls: 9, ccWallS: 884.18, ccCostUsd: 1.5908, ccTurns: 29 },
    ],
  },
  {
    id: '3b',
    shortLabel: '3B · Live Snake',
    title: 'Snake Arena: Mid-Game Natural-Language Rule Changes',
    domain: 'Live Interactive Game',
    jazWallMean: 159.78,
    jazWallMin: 131.4,
    jazWallMax: 181.24,
    jazWallStd: 25.63,
    ccWallMean: 526.35,
    ccWallMin: 431.42,
    ccWallMax: 710.68,
    ccWallStd: 159.66,
    jazCostMean: 0.285,
    jazCostMin: 0.247,
    jazCostMax: 0.3049,
    ccCostMean: 0.9513,
    ccCostMin: 0.7387,
    ccCostMax: 1.3412,
    jazCallsMean: 16.3,
    ccTurnsMean: 27.0,
    speedupText: '3.3× faster',
    costRatioText: '3.3× cheaper',
    jazFilesNote: 'Hot-patched live game in RAM (0 rewrite scripts)',
    ccFilesNote: 'Multi-version rewrites (snake_game.py → v2 → v3 → export)',
    takeaway:
      'JAZ hot-patched portals, golden apples, hazards, and BFS directly onto the live game in 2.2–3.0 min ($0.25–$0.30). Claude Code averaged 8.8 min ($0.95) rewriting v1 → v2 → v3 from step 0.',
    runs: [
      { run: 'Run 1', order: 'JAZ → Claude', jazWallS: 131.4, jazCostUsd: 0.247, jazCalls: 15, ccWallS: 436.94, ccCostUsd: 0.7739, ccTurns: 21 },
      { run: 'Run 2', order: 'Claude → JAZ', jazWallS: 181.24, jazCostUsd: 0.3031, jazCalls: 15, ccWallS: 710.68, ccCostUsd: 1.3412, ccTurns: 37 },
      { run: 'Run 3', order: 'JAZ → Claude', jazWallS: 166.71, jazCostUsd: 0.3049, jazCalls: 19, ccWallS: 431.42, ccCostUsd: 0.7387, ccTurns: 23 },
    ],
  },
];
