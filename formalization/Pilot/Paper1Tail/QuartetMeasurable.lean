import Pilot.Paper1Tail.QuartetRead

/-! A fixed-anchor lookup uses finitely many countable-valued inputs.
The random anchor and random offset are measurable as well. -/
open MeasureTheory Finset Function Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Tail.Pivotal
noncomputable section
namespace Paper1Tail.Pairing
variable {d l : ℕ} {Ω : Type} [MeasurableSpace Ω]
variable (hl : 0 < l) {w : Ω → Grid d → ℝ} {a : Ω → Grid d → Bool} {t : Ω → Grid d → Pick d l}

theorem finite_dispatch {I J : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable J] [DecidableEq J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (z : J) (i : I) {v : Ω → I → J} {b : Ω → I → Bool} {q : Ω → I × I}
    (hv : Measurable v) (hb : Measurable b) (hq : Measurable q) :
    Measurable (fun ω => matching (univ.filter fun j => v ω j = z ∧ b ω j = true) (q ω).1 (q ω).2 i) := by
  let F : ((I → J) × (I → Bool) × (I × I)) → I := fun u =>
    matching (univ.filter fun j => u.1 j = z ∧ u.2.1 j = true) u.2.2.1 u.2.2.2 i
  exact (measurable_of_countable F).comp (hv.prodMk (hb.prodMk hq))

theorem partner_measurable (hw : Measurable w) (ha : Measurable a) (ht : Measurable t)
    (z : Grid d) (i : cube d l) : Measurable (fun ω => partner hl (w ω) (a ω) (t ω) z i) := by
  exact finite_dispatch z i (v:=fun ω j => anchor hl (z+j.val) (w ω))
    (b:=fun ω j => a ω (z+j.val)) (q:=fun ω => t ω z)
    (measurable_pi_lambda _ fun j => (anchor_meas hl (z+j.val)).comp hw)
    (measurable_pi_lambda _ fun j => (measurable_pi_apply (z+j.val)).comp ha)
    ((measurable_pi_apply z).comp ht)

theorem mate_measurable (hw : Measurable w) (ha : Measurable a) (ht : Measurable t) :
    Measurable (fun ω => mate hl (w ω) (a ω) (t ω)) := by
  apply measurable_pi_lambda
  intro x
  have hz := (anchor_meas hl x).comp hw
  have hm (i : cube d l) : Measurable (fun ω => partner hl (w ω) (a ω) (t ω) (anchor hl x (w ω)) i) :=
    lookup_measurable (f:=fun ω z => partner hl (w ω) (a ω) (t ω) z i)
      (fun z => partner_measurable hl hw ha ht z i) hz
  exact hz.add (measurable_subtype_coe.comp (lookup_measurable
    (f:=fun ω => partner hl (w ω) (a ω) (t ω) (anchor hl x (w ω))) hm ((offset_measurable hl x).comp hw)))

#print axioms finite_dispatch
#print axioms partner_measurable
#print axioms mate_measurable
end Paper1Tail.Pairing
end
