import Pilot.Paper2Full.PeriodReflect
import Pilot.Paper2Full.PeriodScale
import Pilot.Paper2Full.PeriodLocal

/-!
# The uniform phase average at uniformly distributed observation centers

The average is exactly a mean of unit-cube integrals indexed by boxes. The
negative phase places the observation center in the corresponding box. In
its interior the visible sample agrees with the original point set.
-/

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1500000

variable {d p k : Type} [Fintype d] [DecidableEq d] [Fintype p] [Fintype k] {K : ℕ}

def centerPhase (c : d → Fin K) (u : d → ℝ) := -((K : ℝ)⁻¹ • (corner c + u))

theorem average_centers (hk : 0 < K) {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    average f g V =
      (∑ c : d → Fin K, ∫ u in Icc (0 : d → ℝ) 1,
        g (factorial f V (centerPhase c u)) ∂volume) /
        (Fintype.card (d → Fin K) : ℝ) := by
  have hp : 0 < (K : ℝ) := by exact_mod_cast hk
  let H (x : d → ℝ) := g (factorial f V (-((K : ℝ)⁻¹ • x)))
  obtain ⟨F,hF,he⟩ := local_factorial hv hf hfc
  have hH : IntegrableOn H (Icc (0 : d → ℝ) (fun _ => (K : ℝ))) volume := by
    have hc : Continuous (fun x : d → ℝ => g (F (V, 1 - (K : ℝ)⁻¹ • x))) :=
      hg.comp (hF.comp (continuous_const.prodMk
        (continuous_const.sub (continuous_const.smul continuous_id))))
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply hc.continuousOn.congr
    intro x hx
    rw [← scaled_cube hp, mem_smul_set_iff_inv_smul_mem₀ hp.ne'] at hx
    have hy : 1 - (K : ℝ)⁻¹ • x ∈ Icc (0 : d → ℝ) 1 :=
      ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    unfold H
    apply congrArg g
    refine Eq.trans ?_ (he.self_of_nhds _ hy)
    have h1 : (fun _ : d => ((1 : ℤ) : ℝ)) = 1 := funext fun i => by simp
    simpa only [h1, sub_eq_add_neg] using
      (factorial_integer f V (fun _ => 1) (-((K : ℝ)⁻¹ • x))).symm
  refine Eq.trans ?_ (cell_average hk hH)
  rw [← average_at_centers f g V]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  change g (factorial f V (-u)) = g (factorial f V (-((K : ℝ)⁻¹ • ((K : ℝ) • u))))
  rw [inv_smul_smul₀ hp.ne']

/-- Exact sign and scale convention for a physical observation center. -/
theorem at_center (Y : (d → Fin K) → Finset (d → ℝ)) (a : ℝ) (hk : 0 < K)
    (c : d → Fin K) (u y : d → ℝ) :
    y ∈ Set.range (point (arrayMatrix Y a) (centerPhase c u)) ↔
    (fun i => a * ((boxIndex c 0 i : ℝ) + u i) + y i) ∈
      Set.range (point (arrayMatrix Y a) 0) := by
  have hp : (K : ℝ) ≠ 0 := by positivity
  have he (b : Motif Y) (z : d → ℤ) (i : d) :
      point (arrayMatrix Y a) 0 (b,z) i = a * ((boxIndex c 0 i : ℝ) + u i) +
        point (arrayMatrix Y a) (centerPhase c u) (b,z) i := by
    rw [array_point, array_point]
    simp only [centerPhase, corner, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, boxIndex, mul_zero, add_zero, Int.cast_natCast]
    field_simp
    ring
  constructor
  · rintro ⟨⟨b,z⟩,rfl⟩
    exact ⟨(b,z), funext (he b z)⟩
  · rintro ⟨⟨b,z⟩,h⟩
    refine ⟨(b,z), ?_⟩
    funext i
    exact add_left_cancel ((he b z i).symm.trans (congrFun h i))

/-- The geometric sample is exactly the original point pattern relative to
its local center on the full observation window. -/
theorem interior_membership (X : (d → Fin K) → Set (d → ℝ))
    (hx : ∀ c, ∀ C : Set (d → ℝ), IsCompact C → (X c ∩ C).Finite)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hK : 0 < K)
    (c : d → Fin K) {u y : d → ℝ} (hu : u ∈ safe d (2*r/a)) (hy : ∀ i, |y i| ≤ r) :
    y ∈ Set.range (point (arrayMatrix (fun b => sampleCell a (X b) (hx b)) a)
      (centerPhase c u)) ↔ (fun i => a * u i + y i) ∈ X c := by
  rw [at_center _ a hK c u y]
  exact sample_window X hx ha hr hK c 0 hu hy

#print axioms centerPhase
#print axioms average_centers
#print axioms at_center
#print axioms interior_membership

end Paper2.Period
