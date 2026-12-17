import Pilot.Paper1Tail.PivotalStage

/-! Measurability of the full lattice round, including the two random
lookups of the anchor and the displacement inside its cube. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Pivotal
variable {d l : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem lookup_measurable {I A : Type} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : Ω → I → A} {i : Ω → I}
    (hf : ∀ j, Measurable (fun ω => f ω j)) (hi : Measurable i) : Measurable (fun ω => f ω (i ω)) := by
  have he : Measurable (fun p : Ω × I => f p.1 p.2) := measurable_from_prod_countable hf
  exact he.comp (measurable_id.prodMk hi)

theorem offset_measurable (hl : 0 < l) (a : Grid d) :
    Measurable (fun w => offset hl w a) := by
  exact (measurable_const.sub (anchor_meas hl a)).subtype_mk

theorem padded_measurable (hl : 0 < l) {w y : Ω → Grid d → ℝ} (hw : Measurable w)
    (hy : Measurable y) (z : Grid d) : Measurable (fun ω => padded hl (w ω) (y ω) z) := by
  apply measurable_pi_lambda
  intro i
  have ha := (anchor_meas hl (z+i.val)).comp hw
  exact Measurable.ite (ha (measurableSet_singleton z))
    ((measurable_pi_apply (z+i.val)).comp hy) measurable_const

theorem stage_measurable (hl : 0 < l) {w y : Ω → Grid d → ℝ} {t : Ω → Grid d → Tape d l}
    (hw : Measurable w) (hy : Measurable y) (ht : Measurable t) :
    Measurable (fun ω => stage hl (w ω) (y ω) (t ω)) := by
  apply measurable_pi_lambda
  intro a
  have hm (z : Grid d) : Measurable (fun ω => run (Fintype.card (cube d l))
      (padded hl (w ω) (y ω) z) (t ω z)) :=
    run_measurable _ (padded_measurable hl hw hy z) ((measurable_pi_apply z).comp ht)
  have hm' : Measurable (fun ω => run (Fintype.card (cube d l))
      (padded hl (w ω) (y ω) (anchor hl a (w ω))) (t ω (anchor hl a (w ω)))) :=
    lookup_measurable (f:=fun ω z => run (Fintype.card (cube d l)) (padded hl (w ω) (y ω) z) (t ω z))
      hm ((anchor_meas hl a).comp hw)
  exact lookup_measurable (f:=fun ω => run (Fintype.card (cube d l))
      (padded hl (w ω) (y ω) (anchor hl a (w ω))) (t ω (anchor hl a (w ω))))
    (fun i => (measurable_pi_apply i).comp hm') ((offset_measurable hl a).comp hw)

#print axioms lookup_measurable
#print axioms offset_measurable
#print axioms padded_measurable
#print axioms stage_measurable
end Paper1Tail.Pivotal
end
