# Virtual cell theories, checked in Lean 4

Lean 4 proofs for two papers by Li Meng (University of Oslo) on what a virtual cell can predict, in principle, about cell contexts that were never perturbed.

- Project page, with both papers, two explainer videos and the reasons for using Lean: https://www.meng.science/virtual-cell-theory/
- Related work, our Virtual Cell Challenge 2026 entry: https://www.meng.science/vcc2026/

## The papers

### A. How much of a perturbation response can the unperturbed state predict?

*Ceilings, sample sizes and certificates for unseen cell contexts.* [PDF](https://www.meng.science/assets/papers/virtual-cell-ceilings-li-meng.pdf), proofs in [`paper-a-ceilings`](paper-a-ceilings)

In a latent linear model, the response of a new cell context splits into a part its unperturbed profile can see and a part it cannot. The hidden part is a floor for every linear predictor, and for every predictor when states are Gaussian. The paper also gives the cost of averaging over finitely many cells, the number of training contexts least squares needs before it beats the mean response, and what a finite noisy panel can certify.

### B. When does similarity to measured contexts determine predictability?

*Inverse Lipschitz recovery with free and fixed sample geometry.* [PDF](https://www.meng.science/assets/papers/virtual-cell-similarity-li-meng.pdf), proofs in [`paper-b-similarity`](paper-b-similarity), numerical checks in [`paper-b-similarity/supplement`](paper-b-similarity/supplement)

If similar cells respond alike, the distance to the most similar measured context bounds the error that can be guaranteed. The paper shows when that distance decides which of two contexts is easier to predict, when it does not, and why planning with fixed reference contexts becomes a colouring problem.

## Why Lean

This work starts from a strong personal interest in what virtual cells and AI can become together. Virtual cell models are mostly compared by benchmark scores, and there is little theory that says how much could have been predicted at all. AI has become much better at writing proofs that a computer can check, which makes it realistic for one researcher to hold a new theory to a formal standard. The theory is also preparation for work on data, because it names the quantities that have to be estimated.

The proofs were written with AI assistance and checked by Lean. Lean checks that each theorem follows from its assumptions. It does not check that the formal statements match the text of the papers, or that the assumptions hold in real cells. Neither paper estimates its quantities on real cells.

## What is checked

| Folder | Modules | Theorem declarations | Lean | Mathlib |
|---|---|---|---|---|
| `paper-a-ceilings` | 40 | 521 | 4.19.0 | v4.19.0 |
| `paper-b-similarity` | 63 | 825 | 4.19.0 | v4.19.0 |

Counts include auxiliary lemmas and leave out `Audit.lean`. `Identifiability.lean` is the same file in both folders. There is no `sorry`, every module compiles with warnings treated as errors, and every theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `Audit.lean` prints the axioms of every theorem, and `VERIFICATION.txt` is the saved report.

The tables in Appendix A of paper A and Section 16 of paper B say which declaration proves which result.

## Check it yourself

Install Lean through [elan](https://github.com/leanprover/elan), then build either folder:

```bash
git clone https://github.com/mengli11235/virtual-cell-theories
cd virtual-cell-theories/paper-a-ceilings    # or paper-b-similarity
lake exe cache get                           # downloads the compiled Mathlib
lake build                                   # compiles every module and runs Audit.lean
```

`Audit.lean` is the slowest file and can take several minutes.

## Numerical supplement of paper B

[`paper-b-similarity/supplement`](paper-b-similarity/supplement) is the supplement that Appendix G of paper B refers to. It holds Python programs, synthetic instances and their transcripts, which cross-check the grid construction of Theorem 24 and the fixed-geometry results on small cases. Its own README lists every command. No theorem depends on it.

## Citation

```bibtex
@unpublished{meng2026ceilings,
  title  = {How much of a perturbation response can the unperturbed state predict?
            {Ceilings}, sample sizes and certificates for unseen cell contexts},
  author = {Meng, Li},
  note   = {Manuscript, University of Oslo},
  year   = {2026},
  month  = dec,
  url    = {https://www.meng.science/virtual-cell-theory/}
}

@unpublished{meng2026similarity,
  title  = {When does similarity to measured contexts determine predictability?
            {Inverse Lipschitz} recovery with free and fixed sample geometry},
  author = {Meng, Li},
  note   = {Manuscript, University of Oslo},
  year   = {2026},
  month  = dec,
  url    = {https://www.meng.science/virtual-cell-theory/}
}
```

## Licence

MIT, see [LICENSE](LICENSE).
