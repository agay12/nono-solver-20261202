# nono-solver-20261202

Nonogram solver for [make.fun bounty nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202).

Node 22, `main.ts` answers a drawn set of 10 nonogram instances in one
deterministic run (work-counter budget, never the clock): memoized line DP,
queue-based propagation with sparse change records, LalaFrogKK-style
full-probing fixpoint, backtracking DFS branching on the most constrained
cell.

Graded on the kit's practice set: **600,000 / 1,000,000** — 3x the house
baseline line-guess 1.0.0 (200,000) — deterministic byte-for-byte across
runs, well inside the 60 s wall.

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/agay12/nono-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/agay12/nono-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

## License

MIT
