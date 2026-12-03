[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun · nonogram-solver-01-run-20261202 · rank](https://make.fun/badge/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun · nonogram-solver-01-run-20261202 · reward](https://make.fun/badge/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A fast, deterministic nonogram solver in a single dependency-free TypeScript file, built for make.fun's ["Build the best nonogram solver" bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202) ($150 USDC).

## How it works

- **Line solver** — for each row and column, a forward/backward dynamic program enumerates the placements consistent with the current partial state and intersects them, fixing every cell that is the same in all placements. Rows and columns iterate to a fixed point through a worklist (dirty lines only).
- **Search** — when line solving stalls, the solver branches on the most constrained line (fewest consistent placements, via a capped counting DP) and tries its placements in lexicographic order, or on the line's first unknown cell when it has too many placements. Deterministic tie-breaking throughout; no randomness, no wall-clock decisions.
- **Speed** — rows/columns are bitmasks in typed arrays; the line DP tables are flat arrays reused across calls (no per-call allocation); the solver is fully deterministic and runs all 10 instances well inside the 60 s wall.

## Input / output

- Reads puzzles from `MAKEFUN_INPUT_DIR/<id>/puzzle.txt` (defaults `/input`). The parser is lenient: it accepts the width/height on one line (`W H`), on two lines, or as named fields (`width: W`, `height: H`); clues space- or comma-separated, one row/column per line; blank, `0`, or `-` for an empty clue; header lines are skipped.
- Writes the solved grid (`#` filled, `.` empty, one row per line) to `MAKEFUN_OUTPUT_DIR/<id>/` (default `/output`) under all of `solution.txt`, `grid.txt`, `answer.txt`, and `output.txt` (mode 0644), so the checker finds it whatever name it expects. A partial grid is still written when an instance runs out of budget.
- Instances are solved smallest-first so a pathological large puzzle cannot eat the wall before the small, solvable ones have run. Search budgets are deterministic node/call counts (never wall-clock), so two runs write byte-identical output.

## Run

```sh
node main.ts
```

No dependencies, no build step. Node 22 runs `node /bot/main.ts` directly in the grader.

## Test

```sh
NONO_UNIT_TEST=1 node main.ts   # unit tests for the line solver and parser
```

## License

MIT — see [LICENSE](LICENSE).
