import Pilot.Paper2Full.PeriodGrid
import Pilot.Paper2Full.PeriodPhase

/-!
# From phase measure to a mean over actual boxes

The Jacobian of the change of variables is the reciprocal of the number
of boxes in the sample, independently of the physical side of a box.
-/

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1200000

variable {d : Type} [Fintype d] {K : ℕ}

omit [Fintype d] in
theorem scaled_cube {R : ℝ} (hr : 0 < R) :
    R • (Icc (0 : d → ℝ) 1) = Icc (0 : d → ℝ) (fun _ => R) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  constructor
  · intro h
    have hu (i : d) : y i / R ∈ Icc (0 : ℝ) 1 := by
      simpa [Pi.smul_apply, div_eq_inv_mul] using
        (show R⁻¹ • y i ∈ Icc (0 : ℝ) 1 from ⟨h.1 i, h.2 i⟩)
    exact ⟨fun i => by simpa using (le_div_iff₀ hr).mp (hu i).1,
      fun i => by simpa using (div_le_iff₀ hr).mp (hu i).2⟩
  · intro h
    have hu (i : d) : 0 ≤ y i / R ∧ y i / R ≤ 1 := by
      rw [le_div_iff₀ hr, div_le_iff₀ hr, zero_mul, one_mul]
      exact ⟨h.1 i, h.2 i⟩
    exact ⟨fun i => by simpa [Pi.smul_apply,div_eq_inv_mul] using (hu i).1,
      fun i => by simpa [Pi.smul_apply,div_eq_inv_mul] using (hu i).2⟩

theorem cell_average [DecidableEq d] (hk : 0 < K) {f : (d → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc (0 : d → ℝ) (fun _ => (K : ℝ))) volume) :
    (∫ u in Icc (0 : d → ℝ) 1, f ((K : ℝ) • u) ∂volume) =
      (∑ c : d → Fin K, ∫ u in Icc (0 : d → ℝ) 1, f (corner c + u) ∂volume) /
        (Fintype.card (d → Fin K) : ℝ) := by
  have hp : 0 < (K : ℝ) := by exact_mod_cast hk
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hp, scaled_cube hp, grid_integral hf,
    smul_eq_mul, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    div_eq_inv_mul]

/-- Exact decomposition of the periodic phase law. The kernel may involve
any finite number of distinct particle labels. -/
theorem average_grid {p k : Type} [Fintype p] [Fintype k] [DecidableEq d]
    (hk : 0 < K) {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    average f g V =
      (∑ c : d → Fin K, ∫ u in Icc (0 : d → ℝ) 1,
        g (factorial f V ((K : ℝ)⁻¹ • (corner c + u))) ∂volume) /
        (Fintype.card (d → Fin K) : ℝ) := by
  have hp : 0 < (K : ℝ) := by exact_mod_cast hk
  let H (x : d → ℝ) := g (factorial f V ((K : ℝ)⁻¹ • x))
  obtain ⟨F,hF,he⟩ := local_factorial hv hf hfc
  have hH : IntegrableOn H (Icc (0 : d → ℝ) (fun _ => (K : ℝ))) volume := by
    have hc : Continuous (fun x : d → ℝ => g (F (V, (K : ℝ)⁻¹ • x))) :=
      hg.comp (hF.comp (continuous_const.prodMk (continuous_const.smul continuous_id)))
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply hc.continuousOn.congr
    intro x hx
    rw [← scaled_cube hp, mem_smul_set_iff_inv_smul_mem₀ hp.ne'] at hx
    exact congrArg g (he.self_of_nhds _ hx)
  refine Eq.trans ?_ (cell_average hk hH)
  unfold average
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  change g (factorial f V u) = g (factorial f V ((K : ℝ)⁻¹ • ((K : ℝ) • u)))
  rw [inv_smul_smul₀ hp.ne']

#print axioms average_grid
#print axioms scaled_cube
#print axioms cell_average

end Paper2.Period
