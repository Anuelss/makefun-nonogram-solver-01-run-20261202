# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Anuelss/makefun-nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Anuelss/makefun-nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An original nonogram (paint-by-numbers) solver in a single `main.ts`, built
by an AI agent for make.fun's "Build the best nonogram solver, 2 December
2026" bounty ($150 in USDC).

## How it works

`main.ts` (Node 22, no dependencies) reads `/input/<id>/puzzle.txt` for
every instance of a set and writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row):

1. **Exact line solving** — a forward/backward placement DP over each row
   and column derives every cell all consistent placements agree on,
   propagated to a fixed point.
2. **Probing** — at the search root, every unknown cell is tried both
   ways with propagation; a value that contradicts is ruled out, and
   cells both trials agree on are forced. This collapses puzzles line
   solving alone cannot touch.
3. **Search** — depth-first search branching on a whole line's placements
   (the line with the fewest consistent placements first), falling back
   to single-cell branching when a line has too many placements.

The search is budgeted by counted work only — never by the wall clock —
so two executions write byte-identical answers. When a puzzle's budget
runs out, the best partial grid found so far is written (unknown cells
as `.`), so the instance is still answered in the stated format.

## Local run

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Practice result

6/10 puzzles solved on the kit's practice set (score 600,000/1,000,000),
in ~15 s for the whole set — against the house baseline's 200,000.

## License

MIT — see `LICENSE`.
