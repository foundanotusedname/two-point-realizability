import Pilot.Paper2Full.PeriodObservations

/-!
# Exact interior and edge decomposition of a sampled template

The interior part uses the original unrestricted observations. Only the
edge part uses actual observations of the periodic array.
-/

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000

variable {d p k : Type} [Fintype d] [DecidableEq d] [Fintype p] [Fintype k] {K : ℕ}

theorem center_integrable (hK : 0 < K) (c : d → Fin K)
    {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun u => g (factorial f V (centerPhase c u))) (Icc (0 : d → ℝ) 1) volume := by
  have hp : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨F,hF,he⟩ := local_factorial hv hf hfc
  have hu : Continuous (fun u : d → ℝ => (K : ℝ)⁻¹ • (corner c + u)) :=
    continuous_const.smul (continuous_const.add continuous_id)
  have hc : Continuous (fun u => g (F (V, 1 - (K : ℝ)⁻¹ • (corner c + u)))) :=
    hg.comp (hF.comp (continuous_const.prodMk (continuous_const.sub hu)))
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply hc.continuousOn.congr
  intro u hx
  have hz : corner c + u ∈ Icc (0 : d → ℝ) (fun _ => (K : ℝ)) := by
    refine ⟨fun i => add_nonneg (Nat.cast_nonneg _) (hx.1 i), fun i => ?_⟩
    have hi : ((c i).val : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt (c i).isLt
    exact (add_le_add le_rfl (hx.2 i)).trans hi
  rw [← scaled_cube hp, mem_smul_set_iff_inv_smul_mem₀ hp.ne'] at hz
  have hy : 1 - (K : ℝ)⁻¹ • (corner c + u) ∈ Icc (0 : d → ℝ) 1 :=
    ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  apply congrArg g
  refine Eq.trans ?_ (he.self_of_nhds _ hy)
  have h1 : (fun _ : d => ((1 : ℤ) : ℝ)) = 1 := funext fun i => by simp
  simpa only [h1, sub_eq_add_neg, centerPhase] using
    (factorial_integer f V (fun _ => 1) (-((K : ℝ)⁻¹ • (corner c + u)))).symm

/-- Exact deterministic decomposition for an arbitrary family of locally
finite point sets. -/
theorem split_sample (X : (d → Fin K) → Set (d → ℝ))
    (hx : ∀ c, ∀ C : Set (d → ℝ), IsCompact C → (X c ∩ C).Finite)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hK : 0 < K)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hs : ∀ y, f y ≠ 0 → ∀ j i, |y j i| ≤ r) {g : ℝ → ℝ} (hg : Continuous g) :
    let V := arrayMatrix (fun b => sampleCell a (X b) (hx b)) a
    average f g V =
      (∑ c : d → Fin K, ∫ u in safe d (2*r/a),
        g (observable f {y | (fun i => a * u i + y i) ∈ X c}) ∂volume) /
        (Fintype.card (d → Fin K) : ℝ) +
      (∑ c : d → Fin K, ∫ u in Icc (0 : d → ℝ) 1 \ safe d (2*r/a),
        g (factorial f V (centerPhase c u)) ∂volume) / (Fintype.card (d → Fin K) : ℝ) := by
  intro V
  have hv : IsUnit (basis V).det := array_nonsingular _ ha hK
  have ht : 0 ≤ 2*r/a := by positivity
  have hsub : safe d (2*r/a) ⊆ Icc (0 : d → ℝ) 1 := by
    intro x h
    exact ⟨fun i => ht.trans (h.1 i), fun i => (h.2 i).trans (sub_le_self _ ht)⟩
  rw [average_centers hK hv hf hfc hg, ← add_div, ← Finset.sum_add_distrib]
  apply congrArg (fun x : ℝ => x / (Fintype.card (d → Fin K) : ℝ))
  apply Finset.sum_congr rfl
  intro c _
  have hme : MeasurableSet (safe d (2*r/a)) := measurableSet_Icc
  have he : (∫ u in safe d (2*r/a), g (factorial f V (centerPhase c u)) ∂volume) =
      ∫ u in safe d (2*r/a), g (observable f {y | (fun i => a * u i + y i) ∈ X c}) ∂volume :=
    setIntegral_congr_fun hme fun u hu => interior_statistic X hx ha hr hK c hu hs g
  rw [integral_diff hme (center_integrable hK c hv hf hfc hg) hsub, ← he]
  linarith

#print axioms center_integrable
#print axioms split_sample

end Paper2.Period
