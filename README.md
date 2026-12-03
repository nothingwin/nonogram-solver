# NONOGRAM SOLVER

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/nothingwin/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/nothingwin/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver for make.fun's `nonogram-solver-01-run-20261202`
competition. It reads `/input/i001` … `/input/i010/puzzle.txt` and writes
`/output/<id>/solution.txt` for each — a grid of `#` and `.` satisfying
every row and column clue, 15×15 up to 70×70, inside one 60-second wall.

## How it solves

Line solving alone leaves nearly every cell unknown on the big random
puzzles (a 61×66 practice puzzle keeps 4,024 of 4,026 cells unknown after
propagation), so the solver layers four deterministic techniques, all
bounded by work counts — never the wall clock — so two runs are
byte-identical:

- **Exact line solving** — forward/backward dynamic programming over each
  line's placements, propagated to a fixed point through a work queue.
- **Probing** — try a cell filled and empty with propagation; a
  contradiction proves the opposite value.
- **Belief propagation** — loopy BP on the row/column factor graph (the
  soft twin of the line DP) computes a marginal per cell; cells beyond
  0.99 confidence are fixed, then the small remainder is finished exactly.
  Wrong BP cells concentrate in the low-confidence tail, so a
  **confidence-prefix** fallback fixes the most confident prefix first,
  verifies it with propagation + probing, and backtracks to a smaller
  prefix on contradiction.
- **Backtracking search** — DFS with propagation at every node, branching
  on the most biased unknown cell, value order from the BP beliefs.

## Results (local, `grade-local --driver process`)

- Practice set: **1,000,000 / 1,000,000** — 10/10 puzzles, ~8 s on this
  machine (house baseline line-guess 1.0.0 scores 200,000 on the same set).
- Five freshly drawn sets from the kit generator (same distribution as
  the scored set): 9/10, 10/10, 8/10, 9/10, 10/10, worst run 20 s.

## Layout

- `main.ts` — driver: reads the set, solves smallest-first, writes answers.
- `solver.ts` — parser, exact line solver, propagation, probing, belief
  propagation, prefix decimation, backtracking search.
- `LICENSE` — MIT (from the kit starter).

Run it with `node main.ts` (Node 22, erasable TypeScript, no dependencies,
no network). `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override
`/input` / `/output`, as the kit's starter does.

Entered on [make.fun](https://make.fun/?ref=pn530k17)
