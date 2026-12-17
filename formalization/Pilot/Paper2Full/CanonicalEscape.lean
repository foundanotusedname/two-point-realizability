import Pilot.Paper2Full.CanonicalVariance

/-! A variance bound linear in the mean forces an increasing unbounded
family of nonnegative tests to escape every fixed level almost surely. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1500000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem small_values {X : Ω → ℝ} (hi : Integrable X P)
    (hj : Integrable (fun ω => X ω * X ω) P) {M : ℝ}
    (hm : M ≤ (∫ ω, X ω ∂P)/2) (hn : 0 ≤ M) :
    ((∫ ω, X ω ∂P)/2)^2 * P.real {ω | X ω ≤ M} ≤
    (∫ ω, X ω * X ω ∂P) - (∫ ω, X ω ∂P)^2 := by
  let a := ∫ ω, X ω ∂P
  let V := fun ω => (X ω - a)^2
  have he : V = fun ω => X ω*X ω - 2*a*X ω + a^2 := by funext ω; unfold V; ring
  have hi' : Integrable V P := by
    rw [he]
    exact (hj.sub (hi.const_mul (2*a))).add (integrable_const _)
  have hm' : {ω | X ω ≤ M} ⊆ {ω | (a/2)^2 ≤ V ω} := by
    intro ω hω
    change X ω ≤ M at hω
    change (a/2)^2 ≤ (X ω - a)^2
    rw [← neg_sq (X ω - a)]
    apply pow_le_pow_left₀ (hn.trans hm) _ 2
    change M ≤ a/2 at hm
    linarith
  have hl := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun ω => sq_nonneg (X ω-a))) hi' ((a/2)^2)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hm') (sq_nonneg _)).trans (hl.trans_eq ?_)
  change (∫ ω, V ω ∂P) = _
  have hsub : Integrable (fun ω => X ω*X ω - 2*a*X ω) P := hj.sub (hi.const_mul (2*a))
  have hconst : Integrable (fun _ : Ω => a^2) P := integrable_const _
  rw [he,integral_add hsub hconst,integral_sub hj (hi.const_mul (2*a)),integral_const_mul,integral_const]
  simp only [measureReal_univ_eq_one,one_smul]
  unfold a
  ring

theorem escape_levels {X : ℕ → Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (X n) P) (hj : ∀ n, Integrable (fun ω => X n ω * X n ω) P)
    (hv : ∀ n, (∫ ω, X n ω * X n ω ∂P) - (∫ ω, X n ω ∂P)^2 ≤ C * ∫ ω, X n ω ∂P)
    (hlim : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n, (m : ℝ) < X n ω := by
  apply ae_all_iff.mpr
  intro m
  let S := {ω | ¬ ∃ n, (m : ℝ) < X n ω}
  rw [ae_iff]
  change P S = 0
  apply (measureReal_eq_zero_iff (measure_ne_top P S)).mp
  by_contra he
  have hp := lt_of_le_of_ne (measureReal_nonneg (μ:=P) (s:=S)) (Ne.symm he)
  obtain ⟨n,h1,h2⟩ := ((hlim.eventually (eventually_gt_atTop (2*(m:ℝ)))).and
    (hlim.eventually (eventually_gt_atTop (4*C/P.real S)))).exists
  let a := ∫ ω, X n ω ∂P
  change 2*(m:ℝ) < a at h1
  change 4*C/P.real S < a at h2
  have h3 : S ⊆ {ω | X n ω ≤ (m : ℝ)} := by
    intro ω hω
    exact le_of_not_gt fun h => hω ⟨n,h⟩
  have h4 : (a/2)^2 * P.real S ≤ C*a :=
    (mul_le_mul_of_nonneg_left (measureReal_mono h3) (sq_nonneg _)).trans
      ((small_values (hi n) (hj n) (by change (m:ℝ) ≤ a/2; linarith) (Nat.cast_nonneg m)).trans (hv n))
  have ha : 0 < a := lt_of_le_of_lt (by positivity) h1
  linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp h2) ha,h4]

#print axioms small_values
#print axioms escape_levels
end Paper2.Canonical
end
