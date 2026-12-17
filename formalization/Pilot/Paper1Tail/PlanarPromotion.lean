import Pilot.Paper1Tail.PlanarChoice
import Pilot.Paper1Tail.PlanarGeometric

/-! Along a fixed ancestral line, a promotion is an actual mark selecting
one of the children with probability proportional to its area. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]

def promoted (i : I) (s : Finset I) (w : I → ℝ) := {u | table i s w u = i}

omit [DecidableEq I] in
theorem promoted_meas (i : I) (s : Finset I) (w : I → ℝ) : MeasurableSet (promoted i s w) := by
  have hm : Measurable (table i s w) := pick_meas i s
    (p:=fun _ : ℝ => fun j => w j / ∑ a ∈ s, w a) (fun _ => measurable_const) measurable_id
  exact hm (measurableSet_singleton i)

theorem promoted_law (i : I) (s : Finset I) (w : I → ℝ) (hi : i ∈ s)
    (hz : 0 < ∑ j ∈ s, w j) (hw : ∀ j ∈ s, 0 ≤ w j) :
    uniform.real (promoted i s w) = w i / ∑ j ∈ s, w j := by
  have hp := pick_integral i s (fun j => w j / ∑ a ∈ s, w a)
    (by rw [← sum_div,div_self hz.ne']) (fun j hj => div_nonneg (hw j hj) hz.le)
    (fun j => if j = i then (1:ℝ) else 0)
  have he : (promoted i s w).indicator (fun _ => (1:ℝ)) =
      fun u => if table i s w u = i then (1:ℝ) else 0 := by
    funext u
    simp only [Set.indicator,promoted,Set.mem_setOf_eq]
  have hh := integral_indicator_const (μ:=uniform) (1:ℝ) (promoted_meas i s w)
  rw [he,smul_eq_mul,mul_one] at hh
  refine hh.symm.trans (hp.2.trans ?_)
  simp [mul_ite,hi]

def survives (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ) (j : ℕ) :=
  Set.pi (↑(range j)) (fun k => promoted (i k) (s k) (w k))

omit [DecidableEq I] in
theorem survives_meas (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ) (j : ℕ) :
    MeasurableSet (survives i s w j) := MeasurableSet.pi (range j).countable_toSet
      (fun _ _ => promoted_meas _ _ _)

theorem survives_law (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ) (a : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (hi : ∀ k, i k ∈ s k) (hw : ∀ k, ∀ j ∈ s k, 0 ≤ w k j)
    (hx : ∀ k, w k (i k) = a k) (ht : ∀ k, ∑ j ∈ s k, w k j = a (k+1)) (j : ℕ) :
    (iid uniform ℕ).real (survives i s w j) = a 0 / a j := by
  have he (k) : uniform.real (promoted (i k) (s k) (w k)) = a k / a (k+1) := by
    rw [promoted_law _ _ _ (hi k) (by rw [ht]; exact ha _) (hw k),hx,ht]
  rw [measureReal_def,survives,iid,Measure.infinitePi_pi _ (fun _ _ => promoted_meas _ _ _),
    ENNReal.toReal_prod]
  change (∏ k ∈ range j, uniform.real (promoted (i k) (s k) (w k))) = _
  simp_rw [he]
  induction j with
  | zero => simp [(ha 0).ne']
  | succ j ih =>
    rw [prod_range_succ,ih,div_mul_div_cancel₀ (ha j).ne']

theorem area_decay {c B a b : ℝ} (hc : 0 < c) (hB : 0 < B) (j : ℕ)
    (ha : a ≤ 64*c*B^2) (hb : c*(B*(100:ℝ)^j)^2 ≤ b) : a/b ≤ 64 * penalty j := by
  have h₀ : 0 < c*(B*(100:ℝ)^j)^2 := by positivity
  rw [div_le_iff₀ (h₀.trans_le hb)]
  refine ha.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) (penalty_pos j).le)))
  linear_combination -64*c*B^2 * penalty_cancel j

#print axioms promoted_meas
#print axioms promoted_law
#print axioms survives_meas
#print axioms survives_law
#print axioms area_decay
end Paper1Tail.Planar
end
