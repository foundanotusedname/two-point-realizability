# Shared Lean formalization

The Lake manifest locks Lean 4.19.0 and Mathlib4 v4.19.0. With the toolchain and Git available, run `lake exe cache get` from this directory. `lake build` builds all three of the following targets together.

| Preprint | Build target | File |
| --- | --- | --- |
| Hyperuniform lattice factors | `lake build Pilot.Manuscripts.Hyperuniform` | [Hyperuniform.lean](Pilot/Manuscripts/Hyperuniform.lean) |
| Radial Gibbs closure | `lake build Pilot.Manuscripts.RadialGibbs` | [RadialGibbs.lean](Pilot/Manuscripts/RadialGibbs.lean) |
| Continuum hard-core step bounds | `lake build Pilot.Manuscripts.HardCoreStep` | [HardCoreStep.lean](Pilot/Manuscripts/HardCoreStep.lean) |

Run `lake env lean` on the corresponding file to print the axioms of its indexed declarations. Together they cover ten theorems and three propositions. Their axiom dependencies are `propext`, `Quot.sound` and `Classical.choice`.

The [v2.0.0 audit manifest](audit/v2.0.0.json) freezes the SHA-256 hashes of the imported source files and records the upstream build and axiom audit. The upstream build included additional supporting lemmas. This project includes the transitive source dependencies of the three manuscript entry points. To verify the imported bytes at this release, run `python3 scripts/check_manuscripts.py --audit` from the repository root.
