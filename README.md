# Two-Point Realizability

These preprints study which second moments occur for lattice fields and continuum point processes. The first three papers share a pinned Mathlib project with separate Lean entry points. The planar covariance paper includes finite certificates in its paper directory.

[Shared source DOI for v2.0.0](https://doi.org/10.5281/zenodo.25334579)

| Preprint | Manuscript and reproduction | Zenodo versions |
| --- | --- | --- |
| Sharp coding-radius exponents, finite-support hyperuniformity, and ℓ¹ closure | [Paper and proof index](papers/hyperuniform-ffiid/README.md) · [PDF](papers/hyperuniform-ffiid/paper/main.pdf) | [v2.0.0 DOI](https://doi.org/10.5281/zenodo.25334365) · [All versions](https://doi.org/10.5281/zenodo.25257389) |
| Weak closure of radial Gibbs states and obstructions at strictly positive spectrum | [Paper and proof index](papers/radial-gibbs-closure/README.md) · [PDF](papers/radial-gibbs-closure/paper/main.pdf) | [v2.0.0 DOI](https://doi.org/10.5281/zenodo.25334366) · [All versions](https://doi.org/10.5281/zenodo.25257392) |
| Quantitative bounds for the continuum hard-core step correlation | [Paper and proof index](papers/hardcore-step-bounds/README.md) · [PDF](papers/hardcore-step-bounds/paper/main.pdf) | [v2.0.0 DOI](https://doi.org/10.5281/zenodo.25334368) · [All versions](https://doi.org/10.5281/zenodo.25257394) |
| Sharp coding tails for prescribed planar binary covariances | [Paper and verification](papers/planar-covariance-kernels/README.md) · [PDF](papers/planar-covariance-kernels/paper/main.pdf) · [Preprint archive](https://github.com/foundanotusedname/paper-b2-fixed-kernel) | [v1.1.0 DOI](https://doi.org/10.5281/zenodo.25407224) · [All versions](https://doi.org/10.5281/zenodo.25407223) |
| Translation-ergodic realizations of the planar hard-core step and nearby pair correlations | [Paper and verification](papers/ergodic-hardcore-step/README.md) / [PDF](papers/ergodic-hardcore-step/paper/main.pdf) / [Step only](papers/ergodic-hardcore-step/paper/step.pdf) | [v1.0.0 source](https://github.com/foundanotusedname/two-point-realizability/tree/ergodic-hardcore-step-v1.0.0/papers/ergodic-hardcore-step) |

## Build and check

The shared project uses Lean 4.19.0 and Mathlib4 v4.19.0. From the repository root:

~~~sh
python3 scripts/check_manuscripts.py
cd formalization
lake exe cache get
lake build
~~~

For the shared Mathlib targets and their printed axioms, use the [Lean project README](formalization/README.md). The planar covariance paper's [finite verification](papers/planar-covariance-kernels/verification/README.md) runs with Lean's standard library. TeX and BibTeX sources are next to each PDF. To rebuild an individual paper, run `tectonic -C --untrusted main.tex` from its `paper/` directory with a populated TeX bundle cache.

## Maintain a paper

Edit the manuscript and reproduction material in its own directory. Keep reusable Lean definitions and proofs in `formalization/Pilot/`, and update the paper's module under `Pilot/Manuscripts/` when a declaration changes. The manuscript check resolves LaTeX labels and cross-references, locates the indexed Lean files, and checks the declarations printed by each paper target. CI also builds the shared project.

For a release, rebuild the affected PDFs and run the manuscript and Lean checks at the chosen commit. Set the release metadata on that commit and publish one GitHub release for the shared source. Each preprint retains its own Zenodo record and version history. A preprint should link to the shared Git tag and its paper directory. The corresponding Zenodo preprint records use that source version as a supplement.

## Licensing and history

The shared formalization and reproduction code use MIT. Each manuscript, its LaTeX and its PDF use CC BY 4.0, with the terms in its paper directory. [Code license](LICENSE)

The three original GitHub repositories retain their published releases and archive individual versions for the corresponding Zenodo records. The first three proof indexes record the revisions imported into this repository. The planar covariance paper records its reviewed source hashes in its verification directory.
