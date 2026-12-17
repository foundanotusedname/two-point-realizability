# Finite verification

Use Python 3 and Lean 4.19.0. From this directory, run `python3 check.py` with `lean` on PATH. The adjacent `lean-toolchain` selects the version if the elan shim provides Lean. Use `--lean /path/to/lean` for a portable toolchain. The modules use only Lean's standard library.

| Module | Declarations | Contents |
| --- | ---: | --- |
| [B2Grid](B2Grid.lean) | 16 | Paths avoiding deleted vertices and the weighted generation bound for coordinate directions |
| [B2Repair](B2Repair.lean) | 19 | Ordered displacement products, telescoping differences, and the finite repair budget |
| [B2Relay](B2Relay.lean) | 15 | Finite rounding and moment identities |
| [B2Weights](B2Weights.lean) | 14 | Weight conservation, finite sampling identities, and the binary response |

The four modules print the axiom dependencies of all 64 declarations. A separate [Python program](B2_sharp_verify.py) rechecks the finite cases using integers and fractions. [Source hashes](manifest.json) match the reviewed research snapshot. The paper proves the measure-theoretic covariance identities, the existence of the infinite field, and the local stopping and coding-tail estimates.
