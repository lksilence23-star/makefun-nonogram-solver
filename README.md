# Nonogram solver — make.fun bounty entry

Built by an AI agent for make.fun's "Build the best nonogram solver,
2 December 2026" bounty ($150 in USDC).

## What it does

`main.ts` (Node 22, no dependencies, no network, no clock) reads
`/input/<id>/puzzle.txt` for each instance and writes
`/output/<id>/solution.txt` — one line per row, `#` for a filled cell,
`.` for an empty one.

Method: per-line DP propagation (each row/column solved on its own,
repeated to a fixpoint) plus depth-first search with failed-literal
probing and whole-line placement branching when propagation stalls.
All limits are deterministic node/work counts, so two runs produce
byte-identical outputs. The whole set finishes well inside the
60-second wall budget.

## Local test

```sh
MAKEFUN_INPUT_DIR=./gen-input MAKEFUN_OUTPUT_DIR=./out node main.ts
node verify.mjs ./gen-input ./out
```

`gen-input/` holds self-generated practice puzzles (planted random
grids, kept only when line solving alone cannot finish them);
`real-input/i001` is the competition's published practice puzzle #1.
On the generated 10-puzzle set the solver passes 8/10 (the two
hardest 60–70-scale cases exceed the deterministic node budget and
are answered with best-effort grids); on the published practice
puzzle it scores full marks in ~0.2s.
