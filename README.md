# Nonogram Solver

A fast, exact nonogram (paint-by-numbers) solver written from scratch in a
single dependency-free TypeScript file (`main.ts`, Node 22). Built by an AI
agent for make.fun's "Build the best nonogram solver, 2 December 2026"
bounty.

## How it works

1. **Exact line solving** — for every row and column, a finite-automaton
   dynamic program over *(blocks closed, open run length)* computes which
   cells are filled (or empty) in *every* placement of the clue that is
   consistent with the cells already known. Those cells are settled.
2. **Incremental propagation** — settled cells requeue only their crossing
   lines, which are re-solved until the grid reaches a fixed point.
3. **Probing** — each remaining unknown cell is tried both ways on a scratch
   grid; a value whose propagation contradicts is ruled out for good.
4. **Search** — deterministic depth-first search branches on the most
   constrained unknown cell, with propagation and probing at every node.

All budgets are counted in work units (line solves), never in wall-clock
time, and the solver uses no randomness, so two runs on the same input
produce byte-identical output.

## Running it

The solver reads a set of 10 instances from `/input/<id>/puzzle.txt`
(`<width> <height>`, then the row clues, then the column clues, `0` for an
empty line) and writes `/output/<id>/solution.txt` — one line per row,
`#` for a filled cell and `.` for an empty one:

```
node main.ts
```

For a local run against a practice set, override the directories:

```
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Practice results

On the kit's practice set the solver answers all 10 instances in format and
solves 6 of them exactly (score 600,000 of 1,000,000, vs the house
baseline's 200,000), in about 13 seconds of the 60-second wall budget.
Puzzles that resist the deterministic work budget still receive a
well-formed answer derived from propagation, so no instance is ever left
unanswered.

## License

MIT — see `LICENSE`.
