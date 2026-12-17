# Weak Closure of Radial Pair-Potential Gibbs States and Obstructions to Exact Realizability at Strictly Positive Spectrum

We prove approximation of orthogonally averaged stationary point processes by ergodic radial Gibbs states at exact intensity. We give an allowed-distance rigidity theorem and moment classes with strictly positive spectrum that exclude both grand canonical and fixed-count Gibbs specifications.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Bibliography](paper/refs.bib) · [v2.0.0 DOI](https://doi.org/10.5281/zenodo.25334366) · [Zenodo versions](https://doi.org/10.5281/zenodo.25257392) · [Citation](CITATION.cff)

From the [shared Lean project](../../formalization/README.md), run `lake build Pilot.Manuscripts.RadialGibbs` and `lake env lean Pilot/Manuscripts/RadialGibbs.lean`.
[Shared source DOI](https://doi.org/10.5281/zenodo.25334579)

The [proof index](proof-index.json) records the paper labels, Lean declarations and source provenance.

The original finite certificates and numerical reproductions are in [lean](lean) and [scripts](scripts). The manuscript uses CC BY 4.0 and the code uses MIT. [License](LICENSE)

## Weak closure at exact intensity

- Paper2.Period.radial_gibbs_weak_closure · [PeriodBorelClosure.lean](../../formalization/Pilot/Paper2Full/PeriodBorelClosure.lean#L16)

## Containment from allowed distances

- Paper2.containment_release · [RadialUpperDensity.lean](../../formalization/Pilot/Paper2Full/RadialUpperDensity.lean#L56)
- Paper2.abundant_of_ball_limsup · [RadialUpperDensity.lean](../../formalization/Pilot/Paper2Full/RadialUpperDensity.lean#L21)
- Paper2.containment_from_distances · [Geometry.lean](../../formalization/Pilot/Paper2Full/Geometry.lean#L436)

## Exact obstruction at positive spectrum

- Paper2.exact_obstruction_release · [RadialAngular.lean](../../formalization/Pilot/Paper2Full/RadialAngular.lean#L35)
- Paper2.angularFT_eq · [RadialAngular.lean](../../formalization/Pilot/Paper2Full/RadialAngular.lean#L15)
- Paper2.angular_spectrum · [RadialAngular.lean](../../formalization/Pilot/Paper2Full/RadialAngular.lean#L27)
- Paper2.exact_obstruction · [ExactObstruction.lean](../../formalization/Pilot/Paper2Full/ExactObstruction.lean#L16)
- Paper2.PairProcess.autocorrelation_interior · [AutocorrelationInterior.lean](../../formalization/Pilot/Paper2Full/AutocorrelationInterior.lean#L33)
- Paper2.Rare.specific_infimum · [SpecificInfimum.lean](../../formalization/Pilot/Paper2Full/SpecificInfimum.lean#L20)

## Fixed interaction range on the integer line

- Paper2.Lattice.Interval.fixed_range_obstruction · [ZeroRange.lean](../../formalization/Pilot/Paper2Full/ZeroRange.lean#L80)
