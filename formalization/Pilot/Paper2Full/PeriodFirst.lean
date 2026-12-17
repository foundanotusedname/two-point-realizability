import Pilot.Paper2Full.PeriodIntensity

/-!
# First factorial statistics of a periodic sample

The one-point statistic in the phase approximation is the intensity test
used to force three or more motif sites in the large periodic cell.
-/

open Matrix Set MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1400000

variable {d p : Type} [Fintype d] [DecidableEq d] [Fintype p]

omit [DecidableEq d] [Fintype p] in
/-- Evaluation of the one-point factorial statistic counts each original
label once, including different labels at the same position. -/
theorem factorial_one (V : Matrix d (d ⊕ p) ℝ) (u : d → ℝ) (f : (d → ℝ) → ℝ) :
    factorial (fun x : Fin 1 → d → ℝ => f (x 0)) V u =
    ∑' a : p × (d → ℤ), f (point V u a) := by
  classical
  let e : ((Fin 1) → p × (d → ℤ)) ≃ (p × (d → ℤ)) :=
    { toFun := fun x => x 0
      invFun := fun a _ => a
      left_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
      right_inv := fun _ => rfl }
  unfold factorial
  rw [← e.tsum_eq (fun a => f (point V u a))]
  apply tsum_congr
  intro a
  rw [if_pos (show Function.Injective a from fun _ _ _ => Subsingleton.elim _ _)]
  rfl

/-- A first-moment test in `average` has the expected determinant factor. -/
theorem average_first {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    average (fun x : Fin 1 → d → ℝ => f (x 0)) id V =
    (Fintype.card p : ℝ) / |(basis V).det| * ∫ x, f x ∂volume := by
  classical
  obtain ⟨s, hs⟩ := finite_window hv (show IsCompact (tsupport f) from hfc)
  let t := s.image Prod.snd
  have hout (u : d → ℝ) (hu : u ∈ Icc (0 : d → ℝ) 1) (a : p) (z : d → ℤ)
      (hz : z ∉ t) : f (point V u (a, z)) = 0 := by
    by_contra he
    exact hz (Finset.mem_image.mpr ⟨(a, z), hs.self_of_nhds u hu (a, z)
      (subset_tsupport f he), rfl⟩)
  have hi (a : p) : IntegrableOn (fun u => ∑' z : d → ℤ, f (point V u (a, z)))
      (Icc (0 : d → ℝ) 1) volume := by
    have hc : Continuous (fun u => ∑ z ∈ t, f (point V u (a,z))) :=
      continuous_finset_sum t fun z _ => hf.comp ((continuous_point (a,z)).comp
        (continuous_const.prodMk continuous_id))
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact hc.continuousOn.congr fun u hu => tsum_eq_sum (hout u hu a)
  rw [← phase_intensity (p := p) hv hf hfc, ← integral_finset_sum _ (fun a _ => hi a)]
  unfold average
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change factorial (fun x : Fin 1 → d → ℝ => f (x 0)) V u =
    ∑ i : p, ∑' z : d → ℤ, f (point V u (i,z))
  rw [factorial_one, tsum_eq_sum (s := (Finset.univ : Finset p) ×ˢ t)
    (f := fun a : p × (d → ℤ) => f (point V u a)) (fun a ha =>
    hout u hu a.1 a.2 (fun h => ha (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩))),
    Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => (tsum_eq_sum (hout u hu a)).symm

/-- A positive lower tolerance for a mass-one first test forces at least
three motif sites once the volume times this tolerance exceeds two. -/
theorem three_sites {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hunit : (∫ x, f x ∂volume) = 1) {ρ ε : ℝ}
    (hclose : |average (fun x : Fin 1 → d → ℝ => f (x 0)) id V - ρ| < ε)
    (hlarge : 2 < (ρ - ε) * |(basis V).det|) : 3 ≤ Fintype.card p := by
  rw [average_first hv hf hfc, hunit, mul_one, abs_lt] at hclose
  have hlow : ρ - ε < (Fintype.card p : ℝ) / |(basis V).det| := by linarith
  have hcard := hlarge.trans ((lt_div_iff₀ (abs_pos.mpr hv.ne_zero)).mp hlow)
  have h : 2 < Fintype.card p := by exact_mod_cast hcard
  exact h

#print axioms factorial_one
#print axioms average_first
#print axioms three_sites

end Paper2.Period
