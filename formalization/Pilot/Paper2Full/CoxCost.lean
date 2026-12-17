import Pilot.Paper2Full.WindowCost
import Pilot.Paper2Full.EntropyMix
import Pilot.Paper2Full.EntropyDensity

/-! A spatially uniform mean cost bounds the entropy per unit volume
on every cube, even when the field has no deterministic upper bound. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess InformationTheory
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
open Cox
set_option maxHeartbeats 950000
variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {L : Ω → Space d → ℝ} {ρ c : ℝ}

theorem prod_mean_le {F : Ω × E → ℝ} (m : Measure E) [IsFiniteMeasure m]
    (hm : Measurable F) (hp : ∀ᵐ z ∂P, ∀ x, 0 ≤ F (z,x))
    (h : ∀ x, Integrable (fun z => F (z,x)) P ∧ (∫ z, F (z,x) ∂P) ≤ c) :
    Integrable F (P.prod m) ∧ (∫ z, ∫ x, F (z,x) ∂m ∂P) ≤ m.real univ * c := by
  have hi : Integrable F (P.prod m) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (h x).1),?_⟩
    have ha : AEStronglyMeasurable (fun x => ∫ z, ‖F (z,x)‖ ∂P) m :=
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    refine (integrable_const c).mono' ha ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h x).2
    filter_upwards [hp] with z hz
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hz x))
  refine ⟨hi,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  have hb := integral_mono hi.integral_prod_right (integrable_const c) (fun x => (h x).2)
  simpa only [integral_const,smul_eq_mul] using hb

theorem cox_window_cost (hd : 0 < d) (hr : 0 < ρ) {A : Set (Space d)} (ha : MeasurableSet A)
    (hv : 0 < volume A) (hf : volume A < ∞) (hl : Measurable (Function.uncurry L))
    (hp : ∀ᵐ z ∂P, ∀ x, 0 < L z x)
    (hi : ∀ x, Integrable (fun z => L z x) P ∧ (∫ z, L z x ∂P) ≤ ρ)
    (hc : ∀ x, Integrable (fun z => psi ρ (L z x)) P ∧ (∫ z, psi ρ (L z x) ∂P) ≤ c) :
    klDiv (marginal (P.prod (law d)) (fun p => draw (L p.1) p.2) A)
      (marginal (law d) (draw (fun _ => ρ)) A) ≤ volume A * ENNReal.ofReal c := by
  let m := (volume : Measure (Space d)).restrict A
  haveI : IsFiniteMeasure m := ⟨by simpa [m] using hf⟩
  let C : Ω × Space d → ℝ := fun p => psi ρ (L p.1 p.2)
  have hm : Measurable C := ((hl.mul (hl.div_const ρ).log).sub hl).add_const _
  have hn : ∀ᵐ z ∂P, ∀ x, 0 ≤ C (z,x) := hp.mono fun z hz x => psi_nonneg hr (hz x)
  obtain ⟨hI,hb⟩ := prod_mean_le m hm hn hc
  have hL := (prod_mean_le m hl (hp.mono fun z hz x => (hz x).le) hi).1
  haveI : IsProbabilityMeasure (marginal (law d) (draw (fun _ => ρ)) A) :=
    isProbabilityMeasure_map (marginal_meas (fixed_meas measurable_const) ha).aemeasurable
  have hq : ENNReal.ofReal (m.real univ * c) = volume A * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp [m]
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal hb).trans_eq hq)
  apply entropy_mixture (marginal_meas (meas_draw hl) ha) hI.integral_prod_left
  · exact hn.mono fun _ h => integral_nonneg h
  filter_upwards [hp,hL.prod_right_ae,hI.prod_right_ae] with z hz hi' hc'
  exact window_cost hd hr ha hv hf (hl.comp (measurable_const.prodMk measurable_id)) hz hi' hc'

theorem cox_specific_le (hd : 0 < d) (hr : 0 < ρ) (hl : Measurable (Function.uncurry L))
    (hp : ∀ᵐ z ∂P, ∀ x, 0 < L z x)
    (hi : ∀ x, Integrable (fun z => L z x) P ∧ (∫ z, L z x ∂P) ≤ ρ)
    (hc : ∀ x, Integrable (fun z => psi ρ (L z x)) P ∧ (∫ z, psi ρ (L z x) ∂P) ≤ c) :
    cubeSup (P.prod (law d)) (fun p => draw (L p.1) p.2) (law d) (draw (fun _ => ρ)) ≤
      ENNReal.ofReal c := by
  apply iSup_le
  rintro ⟨a,ha⟩
  obtain ⟨hv,hf⟩ := cube_volume (d:=d) ha
  apply (ENNReal.div_le_iff hv.ne' hf.ne).mpr
  rw [mul_comm]
  exact cox_window_cost hd hr (cube_open a).measurableSet hv hf hl hp hi hc

#print axioms prod_mean_le
#print axioms cox_window_cost
#print axioms cox_specific_le
end Paper2.Rare
end
