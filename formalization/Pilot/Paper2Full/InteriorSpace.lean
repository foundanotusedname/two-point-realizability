import Pilot.Paper3Full.Construction
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Real even perturbations with the sum metric.  The two coordinates
are required to represent the same equivalence class. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.PairProcess
set_option maxHeartbeats 1400000

abbrev Both (d : ℕ) := WithLp 1 ((Lp ℝ 1 (volume : Measure (Space d))) ×
    (Lp ℝ ∞ (volume : Measure (Space d))))

abbrev EvenSpace (d : ℕ) := {p : Both d // (⇑p.fst =ᵐ[volume] ⇑p.snd) ∧
    (∀ᵐ x ∂volume, p.fst (-x) = p.fst x)}

variable {d : ℕ}

theorem sum_distance (p q : EvenSpace d) : dist p q =
    dist p.val.fst q.val.fst + dist p.val.snd q.val.snd :=
  WithLp.prod_dist_eq_of_L1 p.val q.val

theorem ess_bound (p : EvenSpace d) : ∀ᵐ x ∂volume, |p.val.fst x| ≤ ‖p.val.snd‖ := by
  have ht := (Lp.memLp p.val.snd).2.ne
  rw [eLpNorm_exponent_top] at ht
  filter_upwards [p.property.1, enorm_ae_le_eLpNormEssSup p.val.snd volume] with x he hx
  rw [he, Lp.norm_def, eLpNorm_exponent_top]
  simpa only [toReal_enorm, Real.norm_eq_abs] using ENNReal.toReal_mono ht hx

theorem one_norm (p : EvenSpace d) : ‖p.val.fst‖ = ∫ x, |p.val.fst x| := by
  simp only [L1.norm_eq_integral_norm,Real.norm_eq_abs]

def smallRegion (d : ℕ) (ρ : ℝ) : Set (EvenSpace d) :=
  {p | ‖p.val.fst‖ < 1 / (2 * Real.exp 1 * ρ) ∧ ‖p.val.snd‖ < 1 / 4}

theorem small_open (d : ℕ) (ρ : ℝ) : IsOpen (smallRegion d ρ) := by
  apply Metric.isOpen_iff.mpr
  intro p hp
  obtain ⟨h₁,h₂⟩ := hp
  refine ⟨min (1 / (2 * Real.exp 1 * ρ) - ‖p.val.fst‖) (1 / 4 - ‖p.val.snd‖),
    lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂), ?_⟩
  intro q hq
  rw [Metric.mem_ball,sum_distance,lt_min_iff] at hq
  constructor
  · linarith only [hq.1,dist_nonneg (x:=q.val.snd) (y:=p.val.snd),
      show ‖q.val.fst‖ - ‖p.val.fst‖ ≤ dist q.val.fst p.val.fst from by
        rw [dist_eq_norm]
        exact (le_abs_self _).trans (abs_norm_sub_norm_le _ _)]
  · linarith only [hq.2,dist_nonneg (x:=q.val.fst) (y:=p.val.fst),
      show ‖q.val.snd‖ - ‖p.val.snd‖ ≤ dist q.val.snd p.val.snd from by
        rw [dist_eq_norm]
        exact (le_abs_self _).trans (abs_norm_sub_norm_le _ _)]

theorem represent {f : Space d → ℝ} {C : ℝ} (hi : Integrable f) (hc : 0 ≤ C)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ C) (he : ∀ᵐ x ∂volume, f (-x) = f x) :
    ∃ p : EvenSpace d, (⇑p.val.fst =ᵐ[volume] f) ∧ ‖p.val.fst‖ = (∫ x, |f x|) ∧
      ‖p.val.snd‖ ≤ C := by
  have h₁ := memLp_one_iff_integrable.mpr hi
  have h₂ := memLp_top_of_bound hi.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using hb)
  let a := h₁.toLp f
  let b := h₂.toLp f
  have ha : ⇑a =ᵐ[volume] f := h₁.coeFn_toLp
  have hb' : ⇑b =ᵐ[volume] f := h₂.coeFn_toLp
  have har : ∀ᵐ x ∂volume, a (-x) = f (-x) :=
    (LinearIsometryEquiv.neg ℝ (E := Space d)).measurePreserving.quasiMeasurePreserving.ae ha
  have ha' : ∀ᵐ x ∂volume, a (-x) = a x := by
    filter_upwards [har,ha,he] with x h k l
    exact h.trans (l.trans k.symm)
  let p : EvenSpace d := ⟨(WithLp.equiv 1 _).symm (a,b), ha.trans hb'.symm, ha'⟩
  refine ⟨p,ha,?_,?_⟩
  · rw [one_norm]
    exact integral_congr_ae (ha.mono fun x hx => congrArg abs hx)
  · change ‖b‖ ≤ C
    rw [Lp.norm_def,eLpNorm_exponent_top]
    have hb'' : ∀ᵐ x ∂volume, ‖b x‖ ≤ C := by
      filter_upwards [hb,hb'] with x h k
      simpa only [k,Real.norm_eq_abs] using h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hb'')).trans (ENNReal.toReal_ofReal hc).le

theorem zero_in_small {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∃ p ∈ smallRegion d ρ, ⇑p.val.fst =ᵐ[volume] (fun _ => 0) := by
  obtain ⟨p,hp,h1,h2⟩ := represent (d:=d) (f:=fun _ => 0) (integrable_zero _ _ _)
    (le_refl 0) (by simp) (by simp)
  refine ⟨p,⟨?_,lt_of_le_of_lt h2 (by norm_num)⟩,hp⟩
  simp only [abs_zero,integral_zero] at h1
  rw [h1]
  positivity

#print axioms Both
#print axioms EvenSpace
#print axioms sum_distance
#print axioms ess_bound
#print axioms one_norm
#print axioms smallRegion
#print axioms small_open
#print axioms represent
#print axioms zero_in_small
end Paper2.PairProcess
end
