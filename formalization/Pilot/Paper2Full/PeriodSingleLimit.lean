import Pilot.Paper2Full.PeriodCountingLaw
import Pilot.Paper2Full.PeriodUntruncate
import Pilot.Paper2Full.PeriodBound

/-!
# One-point statistics under weak convergence and compact fourth moments

The inverse of evaluation at the only index identifies a test on one-tuples
with an ordinary compact test. The bound for clipping is local to its support.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2800000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

def singletonTest (f : (Fin 1 → Fin d → ℝ) → ℝ) (x : Space d) : ℝ :=
  f (fun _ => (EuclideanSpace.equiv (Fin d) ℝ) x)

theorem singletonTest_data {f : (Fin 1 → Fin d → ℝ) → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) : Continuous (singletonTest f) ∧ HasCompactSupport (singletonTest f) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have h : Continuous (fun y : Fin 1 → Fin d → ℝ => e.symm (y 0)) :=
    e.symm.continuous.comp (continuous_apply 0)
  refine ⟨hc.comp (continuous_pi fun _ => e.continuous),?_⟩
  apply (hs.image h).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hs.image h).isClosed
  intro x hx
  exact ⟨fun _ => e x,subset_tsupport f hx,e.symm_apply_apply _⟩

theorem singletonTest_integral (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite)
    {f : (Fin 1 → Fin d → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    localIntegral (coordinateConfig X hx) (singletonTest f) = observable f X := by
  obtain ⟨h,s⟩ := singletonTest_data hc hs
  rw [coordinate_integral X hx h s]
  congr 1
  funext y
  apply congrArg f
  funext i
  rw [Subsingleton.elim i 0]
  exact (EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply (y 0)

theorem continuous_singletonTest {f : (Fin 1 → Fin d → ℝ) → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) : Continuous (fun ξ : LocalConfig d => localIntegral ξ (singletonTest f)) := by
  have he : Continuous (signedCoordinates (d := d)) := continuous_induced_dom
  exact (continuous_apply (⟨singletonTest f,singletonTest_data hc hs⟩ : SignedTest d)).comp he

theorem first_expectation_limit (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (h4 : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, ∀ n,
      Integrable (fun z => ((Y n z ∩ K).ncard : ℝ)^4) (P n) ∧
      (∫ z, ((Y n z ∩ K).ncard : ℝ)^4 ∂P n) ≤ B)
    {f : (Fin 1 → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hi : Integrable (fun z => observable f (X z)) μ)
    (hj : ∀ n, Integrable (fun z => observable f (Y n z)) (P n))
    (ht : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ z, F (coordinateConfig (Y n z) (hy n z)) ∂P n) atTop
        (𝓝 (∫ z, F (coordinateConfig (X z) (hx z)) ∂μ))) :
    Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop
      (𝓝 (∫ z, observable f (X z) ∂μ)) := by
  let K := (fun y : Fin 1 → Fin d → ℝ => y 0) '' tsupport f
  have hK : IsCompact K := hs.image (continuous_apply 0)
  obtain ⟨B,hB⟩ := h4 K hK
  obtain ⟨A,hA⟩ := (hs.image hf).isBounded.exists_norm_le
  have hC (y : Fin 1 → Fin d → ℝ) : |f y| ≤ max A 0 := by
    by_cases h : f y = 0
    · rw [h,abs_zero]
      exact le_max_right _ _
    rw [← Real.norm_eq_abs]
    exact (hA (f y) ⟨y,subset_tsupport _ h,rfl⟩).trans (le_max_left _ _)
  have hw (y : Fin 1 → Fin d → ℝ) (h : f y ≠ 0) (i : Fin 1) : y i ∈ K := by
    rw [Subsingleton.elim i 0]
    exact ⟨y,subset_tsupport _ h,rfl⟩
  refine untruncate_quadratic P (fun n z => observable f (Y n z))
    (fun n z => ((Y n z ∩ K).ncard : ℝ)) hi hj (fun n => (hB n).1)
    (C := max A 0) ?_ (fun n => (hB n).2) ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    have hc := hy n z K hK
    change |observable f (Y n z)| ≤ max A 0 * ((Y n z ∩ K).ncard : ℝ)^2
    rw [Set.ncard_eq_toFinset_card _ hc,mul_comm (max A 0)]
    apply (observable_bound hc hw (le_max_right A 0) hC).trans
    apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
    rw [Fintype.card_fin,pow_one]
    by_cases hz : hc.toFinset.card = 0
    · simp [hz]
    have hpos : (1 : ℝ) ≤ (hc.toFinset.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    nlinarith
  · intro R hR
    have h := ht (fun ξ => truncateValue R (localIntegral ξ (singletonTest f)))
      ((continuous_truncateValue R).comp (continuous_singletonTest hf hs))
      ⟨R,fun _ => truncateValue_bound hR.le _⟩
    simpa only [singletonTest_integral _ _ hf hs] using h

theorem laplace_expectation_limit (P : ∀ n, Measure (Ξ n))
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    {f : (Fin 1 → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    (ht : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ z, F (coordinateConfig (Y n z) (hy n z)) ∂P n) atTop
        (𝓝 (∫ z, F (coordinateConfig (X z) (hx z)) ∂μ))) :
    Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂P n) atTop
      (𝓝 (∫ z, Real.exp (-observable f (X z)) ∂μ)) := by
  have h := ht (fun ξ => Real.exp (-localIntegral ξ (singletonTest f)))
    (continuous_singletonTest hf hs).neg.rexp ⟨1,by
      intro ξ
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_nonpos]
      exact integral_nonneg fun _ => hn _⟩
  simpa only [singletonTest_integral _ _ hf hs] using h

#print axioms singletonTest
#print axioms singletonTest_data
#print axioms singletonTest_integral
#print axioms continuous_singletonTest
#print axioms first_expectation_limit
#print axioms laplace_expectation_limit
end Paper2.Period
