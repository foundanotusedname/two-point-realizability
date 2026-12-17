import Lake
open Lake DSL

package radialGibbs

@[default_target]
lean_lib TwoPoint where
  globs := #[.submodules `TwoPoint]
