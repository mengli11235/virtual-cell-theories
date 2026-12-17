# Supplement: finite numerical checks

This folder is the supplement referred to in Appendix G of "When does similarity to measured contexts determine predictability?" (Li Meng, University of Oslo, December 2026). It holds Python programs, synthetic instances and the transcripts they print. The programs cross-check the grid construction of Theorem 24 and the fixed-geometry results of Sections 10 and 11 on small synthetic instances. They play no role in the proofs. Every theorem of the paper is proved in the Lean package that accompanies the manuscript.

The programs and instances are those of the earlier manuscript "Inverse Lipschitz Recovery with Free and Fixed Sample Geometry" (13 December 2026) and are unchanged. Theorem numbers below follow the current paper.

## Requirements

Python 3.10 or later with assertions enabled. `corners.py`, `zones.py`, `test_corners.py`, `profiles.py` and `test_profiles.py` use only the standard library. The independent Z3 check and the fixed-site solver need the Z3 SMT solver:

```sh
python3 -m pip install z3-solver
```

## What Appendix G reports and how to reproduce it

Run every command from this folder. The expected output is in the transcript named in the last column.

| Statement in Appendix G | Command | Transcript |
|---|---|---|
| The drawing of K4 has 350 sites and 418 ordinary queries. Exact and strict tests fail, the closed test at 1/14 succeeds. With one edge removed (319 sites, 380 queries) all three succeed. Variable elimination over unions of difference systems | `python3 corners.py` | `corner_zones.txt` |
| The same two instances checked independently in linear real arithmetic | `python3 corners.py --z3` | `corner_z3.txt` |
| All 63 nonempty subsets of the six routes in all three modes, enlarged drawings up to 1,054 sites and 1,254 ordinary queries, reflections, transposition, reversed routes, and the shifted witnesses of Section 13 (removing nearest-neighbor ties) | `python3 test_corners.py` | `test_corner_checks.txt` |
| Finite checks for fixed geometry: all 63 nonempty graphs on four vertices, all 1,023 nonempty triple systems on five vertices, odd cycles and wheels with rim sizes 3, 5, 7, 9, three planar equilateral labels | `python3 test_fixed.py` | `fixed_checks.txt` |

`corners.py` writes `corner_K4.json` and `corner_minus.json`, then checks the rational witnesses against the geometry and the envelopes. Neither decision procedure is given a coloring once the length constraints are formed.

## Further programs

| Command | What it checks | Output |
|---|---|---|
| `python3 two.py` | The two-target construction of Theorem 27 on all 63 nonempty subgraphs of the routed K4 | `two_checks.txt` |
| `python3 test_grid.py` | The earlier five-weight construction (`grid.py`, `K4.json`, `K4minus.json`), whose solver routines `corners.py --z3` reuses | `grid_checks.txt` |
| `python3 fixed.py cycle.json`, `python3 fixed.py path.json` | The fixed-site inverse solver on a five-cycle (infeasible) and the path left after removing one edge (feasible). `fano.json` and `fano_removed.json` give the same pair for triples | `*_result.json` |
| `python3 profiles.py joint.json`, `nearest.json`, `alternating.json`, then `python3 test_profiles.py` | Joint versus pairwise comparisons (Section 6), prescribed nearest distances (Section 5) and alternating reversals (Section 7) | `*_output.json`, `numeric_checks.txt` |

### Input format of `fixed.py`

Use integers or fractional strings such as `"1/3"` for exact rationals. Add `--emit` to print the SMT-LIB formula instead of solving it.

| Field | Meaning |
|---|---|
| `train` | Square matrix of training distances |
| `cross` | One row of distances to all training sites per query |
| `t` | Positive reciprocal Lipschitz bounds, one per column |
| `w` | Scores, one row per query and one column per reciprocal bound |
| `H` | Nonnegative bound on half the observed label range |
| `absolute` | Optional boolean. True sets every column offset to zero |

A feasible model is centered and rechecked by direct rational evaluation of the forward envelopes. An infeasibility answer relies on the solver.

## Rerun of 17 December 2026

`rerun-2026-12-17.txt` records a full rerun of all twelve commands with Python 3.12.3 and z3-solver 5.5.0. The archived transcripts were made with Z3 4.13.3.0. Every command exited normally and every verdict and count matches the archived transcripts. For feasible instances a different Z3 version can return a different feasible labeling. In that rerun `path_result.json` and `fano_removed_result.json` came out different from the archived files, and both new labelings passed the direct envelope check.
