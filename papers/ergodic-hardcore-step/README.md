# Translation-ergodic realizations of the planar hard-core step and nearby pair correlations

**foundanotusedname** · Preprint v1.0.0 · 17 December 2026

[v1.0.0 DOI](https://doi.org/10.5281/zenodo.25420298) · [All versions](https://doi.org/10.5281/zenodo.25420297)

[Full preprint](paper/main.pdf) · [Step-only extract](paper/step.pdf) · [LaTeX source](paper/main.tex) · [Computational supplement](repro/README.md) · [Versioned files](https://github.com/foundanotusedname/two-point-realizability/tree/ergodic-hardcore-step-v1.0.0/papers/ergodic-hardcore-step)

For the planar hard-core step we obtain the maximum intensity 1/π among stationary, translation-ergodic simple point processes. The full paper also gives the optimal intensity in a neighborhood of the step and proves sharpness of the second moment power for a uniform neighborhood. The shorter extract isolates the step theorem and its proof. It is part of this preprint.

The prescribed pair measure for the step is isotropic. Rotation invariance of the same ergodic process law remains open here. The displayed neighborhood radius is sufficient. The best radius is unknown.

This preprint has not undergone external peer review. The author used OpenAI Codex agents in research, proof development, computation, verification and writing. Both manuscripts include the AI declaration and describe the scope of formal verification. Lean covers 25 auxiliary statements across the full paper. The main theorems depend on the written arguments and the indicated computational certificates.

Build from the paper directory with Tectonic 0.17.0.

~~~sh
tectonic -X compile --untrusted main.tex
tectonic -X compile --untrusted step.tex
~~~

The earlier [quantitative bounds paper](https://doi.org/10.5281/zenodo.25334368) is a separate work. See the [license](LICENSE) for the CC BY 4.0 manuscripts and MIT verification code.
