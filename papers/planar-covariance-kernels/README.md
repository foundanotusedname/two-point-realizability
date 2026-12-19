# Sharp coding tails for prescribed planar binary covariances

[foundanotusedname](https://github.com/foundanotusedname) · Preprint 1.1.0

[10.5281/zenodo.25407224](https://doi.org/10.5281/zenodo.25407224) · [All versions](https://doi.org/10.5281/zenodo.25407223)

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Citation](CITATION.cff) · [Finite verification](verification/README.md)

At half filling on the square lattice, we realize prescribed finite-support, zero-sum covariances with nonpositive off-diagonal coefficients whose support generates a rank-two group. The coding-radius tail is bounded above by a constant times (1 + r)⁻². Every representation has local prediction error at least a positive constant times (1 + r)⁻² at each radius. We also treat mixed-sign perturbations. For nearest neighbors with weak-axis weight ε, the optimal all-radius tail constant has order ε⁻².

**Formal verification.** Lean 4.19.0 and Mathlib verify the equal-weight nearest-neighbor construction, its critical moments and selected extensions. The general rank-two and weighted results, the lower bound at every radius and the weak-axis estimates are proved on paper. The four accompanying Lean modules check 64 finite steps. The full Mathlib development is separate.

**AI-assisted research disclosure.** The author used OpenAI Codex agents for mathematical reasoning, proof development, computational experiments, Lean formalization, reference checks, and drafting and editing. The author takes responsibility for the mathematical claims, citations and presentation.

This revision supersedes the manuscript titled *Critical coding tails for prescribed planar binary covariance kernels*. It extends [the earlier paper on sharp coding radii for hyperuniform factors](https://doi.org/10.5281/zenodo.25334365). The manuscript is licensed under CC BY 4.0 and the verification code under MIT. [License](LICENSE)

[Versioned manuscript and verification files](https://github.com/foundanotusedname/two-point-realizability/tree/planar-covariance-v1.1.0/papers/planar-covariance-kernels)
