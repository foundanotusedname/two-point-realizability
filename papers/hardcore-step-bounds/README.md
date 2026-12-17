# Quantitative Realizability Bounds for the Continuum Hard-Core Step Pair Correlation

We construct Poisson blocking processes with exact hard-core step pair correlation and give all-dimensional lower bounds, the asymptotic optimum inside the blocking class, and an unrestricted upper bound on the line.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Bibliography](paper/refs.bib) · [v2.0.0 DOI](https://doi.org/10.5281/zenodo.25334368) · [Zenodo versions](https://doi.org/10.5281/zenodo.25257394) · [Citation](CITATION.cff)

From the [shared Lean project](../../formalization/README.md), run `lake build Pilot.Manuscripts.HardCoreStep` and `lake env lean Pilot/Manuscripts/HardCoreStep.lean`.
[Shared source DOI](https://doi.org/10.5281/zenodo.25334579)

The [proof index](proof-index.json) records the paper labels, Lean declarations and source provenance.

The original finite certificates and numerical reproductions are in [lean](lean) and [scripts](scripts). The manuscript uses CC BY 4.0 and the code uses MIT. [License](LICENSE)

## Construction

- Paper3.Construction.construction · [Construction.lean](../../formalization/Pilot/Paper3Full/Construction.lean#L113)
- Paper3.Construction.root_realization · [Construction.lean](../../formalization/Pilot/Paper3Full/Construction.lean#L126)
- Paper3.Construction.lower_bounds · [Construction.lean](../../formalization/Pilot/Paper3Full/Construction.lean#L144)

## Comparison of sufficient criteria

- Paper3.FPSProbability.fps_comparison · [FPSTheorem.lean](../../formalization/Pilot/Paper3Full/FPSTheorem.lean#L22)

## Optimal asymptotics in the independent blocking class

- Paper3.ModelCriterion.criterion · [ModelCriterion.lean](../../formalization/Pilot/Paper3Full/ModelCriterion.lean#L47)
- Paper3.ModelTheorem.model · [ModelTheorem.lean](../../formalization/Pilot/Paper3Full/ModelTheorem.lean#L73)

## Uniform obstruction on the line

- Paper3.PointProcessLine.uniform_obstruction · [PointProcessLine.lean](../../formalization/Pilot/Paper3Full/PointProcessLine.lean#L202)
- Paper3.PointProcessLine.finite_moments · [FiniteWindow.lean](../../formalization/Pilot/Paper3Full/FiniteWindow.lean#L10)
- Paper3.PointProcessLine.finite_certificate · [PointProcessLine.lean](../../formalization/Pilot/Paper3Full/PointProcessLine.lean#L228)
- Paper3.PointProcessLine.supremum · [PointProcessLine.lean](../../formalization/Pilot/Paper3Full/PointProcessLine.lean#L209)
- Paper3.PointProcessLine.normalized_supremum · [PointProcessLine.lean](../../formalization/Pilot/Paper3Full/PointProcessLine.lean#L238)
- Paper3.LineBridge.etaStar_one · [LineBridge.lean](../../formalization/Pilot/Paper3Full/LineBridge.lean#L277)
