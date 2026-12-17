# Sharp Coding-Radius Exponents, Finite-Support Hyperuniformity, and ℓ¹-Closure for Finitary Factors of i.i.d.

We determine the critical coding-radius exponent for hyperuniform binary factors of independent labels. We give finite-support covariance constructions, a quantitative absolute-sum closure theorem, and a spectral criterion for cyclic factors.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Bibliography](paper/refs.bib) · [v2.0.0 DOI](https://doi.org/10.5281/zenodo.25334365) · [Zenodo versions](https://doi.org/10.5281/zenodo.25257389) · [Citation](CITATION.cff)

From the [shared Lean project](../../formalization/README.md), run `lake build Pilot.Manuscripts.Hyperuniform` and `lake env lean Pilot/Manuscripts/Hyperuniform.lean`.
[Shared source DOI](https://doi.org/10.5281/zenodo.25334579)

The [proof index](proof-index.json) records the paper labels, Lean declarations and source provenance.

The original finite certificates and numerical reproductions are in [lean](lean) and [scripts](scripts). The manuscript uses CC BY 4.0 and the code uses MIT. [License](LICENSE)

## Prediction and coding

- Paper1Full.TorusCoupling.prediction_diverges · [TorusCoupling.lean](../../formalization/Pilot/Paper1Full/TorusCoupling.lean#L585)
- Paper1Full.TorusCoupling.coding_moment · [TorusCoupling.lean](../../formalization/Pilot/Paper1Full/TorusCoupling.lean#L615)
- Paper1Full.Resampling.block_factor_variance_limit · [Resampling.lean](../../formalization/Pilot/Paper1Full/Resampling.lean#L498)
- Paper1Full.BlockUpper.matching_upper · [BlockUpper.lean](../../formalization/Pilot/Paper1Full/BlockUpper.lean#L26)
- Paper1Full.BlockInfimum.fixed_density · [BlockInfimum.lean](../../formalization/Pilot/Paper1Full/BlockInfimum.lean#L15)

## Critical tails

- Paper1Tail.Pivotal.critical_tails · [PivotalSharp.lean](../../formalization/Pilot/Paper1Tail/PivotalSharp.lean#L12)
- Paper1Tail.Merge.critical_half_density · [QuartetSharp.lean](../../formalization/Pilot/Paper1Tail/QuartetSharp.lean#L32)
- Paper1Tail.critical_planar · [PlanarLatticeSharp.lean](../../formalization/Pilot/Paper1Tail/PlanarLatticeSharp.lean#L16)
- Paper1Tail.CriticalFactor.hyperuniform · [PlanarReadRigidity.lean](../../formalization/Pilot/Paper1Tail/PlanarReadRigidity.lean#L14)
- Paper1Tail.CriticalFactor.simultaneous_moments · [PlanarReadMoments.lean](../../formalization/Pilot/Paper1Tail/PlanarReadMoments.lean#L66)
- Paper1Tail.CriticalFactor.planar_rigidity · [PlanarReadRigidity.lean](../../formalization/Pilot/Paper1Tail/PlanarReadRigidity.lean#L27)

## Real densities and closure

- Paper1.Closure.real_density_and_closure · [RealTopology.lean](../../formalization/Pilot/Paper1Closure/RealTopology.lean#L55)

## Inverse filtering and cyclic factors

- Paper1Phase.Spectral.extended_obstruction · [SpectralFilterExtended.lean](../../formalization/Pilot/Paper1Phase/SpectralFilterExtended.lean#L16)
- Paper1Phase.Spectral.binary_spectral_phase · [SpectralFilterBinary.lean](../../formalization/Pilot/Paper1Phase/SpectralFilterBinary.lean#L14)
- Paper1Phase.Spectral.lattice_spectral_equality · [SpectralFilterLattice.lean](../../formalization/Pilot/Paper1Phase/SpectralFilterLattice.lean#L14)
- Paper1.RankPhase.every_density · [RankPhaseEvery.lean](../../formalization/Pilot/Paper1Phase/RankPhaseEvery.lean#L13)
- Paper1.RankPhase.rational_phase · [RankPhaseRational.lean](../../formalization/Pilot/Paper1Phase/RankPhaseRational.lean#L50)

## Fixed-cardinality box laws

- Paper1.Boxes.prop_boxes · [Proposition.lean](../../formalization/Pilot/Paper1Boxes/Proposition.lean#L96)
- Paper1.Boxes.witness_nonempty · [Proposition.lean](../../formalization/Pilot/Paper1Boxes/Proposition.lean#L108)
- Paper1.Boxes.half_density_example · [Proposition.lean](../../formalization/Pilot/Paper1Boxes/Proposition.lean#L115)
