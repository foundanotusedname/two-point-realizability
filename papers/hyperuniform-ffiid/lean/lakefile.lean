import Lake
open Lake DSL
package hyperuniform
@[default_target]
lean_lib TwoPoint where
  roots := #[`TwoPoint.Block, `TwoPoint.Law, `TwoPoint.CriticalB, `TwoPoint.QuartetB, `TwoPoint.ResidueB1, `TwoPoint.FluxB1, `TwoPoint.B2Endpoint]
