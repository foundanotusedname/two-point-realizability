import Pilot.Paper2Full.CanonicalMixedEnergy
import Pilot.Paper2Full.CanonicalShiftDecay

/-! Moving the insertion location keeps the total mass of its weight
fixed. The signed interaction with a second site is therefore minimized
at displacement zero. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Real
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [IsFiniteMeasure σ]
  {V : Space d × Measure (Space d) → ℝ} {ρ α : ℝ} {k : Space d → ℝ}
  {p q : Space d → ℝ≥0∞}

theorem reference_exp_real (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    : ∀ᵐ a ∂volume, Integrable (fun ξ => exp (-V (a,ξ))) σ ∧ (∫ ξ, exp (-V (a,ξ)) ∂σ) = ρ := by
  filter_upwards [reference_normalized h hv hi] with a ha
  have hn : ∀ᵐ ξ ∂σ, 0 ≤ exp (-V (a,ξ)) := ae_of_all _ fun _ => (exp_pos _).le
  have hm : Measurable (fun ξ => exp (-V (a,ξ))) := (hv.comp measurable_prodMk_left).neg.exp
  have hf : Integrable (fun ξ => exp (-V (a,ξ))) σ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (ha.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hf,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,ha,ENNReal.toReal_ofReal h.intensity_nonneg]

theorem mixed_target (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hp : Measurable p) (hq : Measurable q)
    (hp' : (∫⁻ u, p u) ≠ ∞) (hq' : (∫⁻ u, q u) ≠ ∞) (t : Space d) :
    ∀ᵐ a ∂volume, Integrable (fun ξ => exp (-V (a,ξ)) * V (t+a,ξ)) σ ∧
      (∫ ξ, exp (-V (a,ξ)) * V (t+a,ξ) ∂σ) =
        ρ^2 * ((∫ u, signedPotential p q u) + α * shiftedPair (signedPotential p q) k t) := by
  obtain ⟨_,C,_,hC,hg⟩ := near_target_bounds (g:=fun u => 1+α*targetKernel k u)
    hr ha hs hc hn (δ:=0) (by norm_num) (ae_of_all _ fun _ => by simp)
  have hd := hg.mono fun _ h' => h'.2
  have hx := mixed_energy h hv hi ev hr hp hq t (translated_weight_finite hp hp' hC hd t)
    (translated_weight_finite hq hq' hC hd t)
  have hv' := (spatial_mean hp hq hp' hq').1
  filter_upwards [hx] with a h1
  exact ⟨h1.1,h1.2.trans (congrArg (fun x : ℝ => ρ^2 * x) (mixed_spatial_formula hv' hs hc t α))⟩

def shiftGap (V : Space d × Measure (Space d) → ℝ) (a t : Space d) (ξ : Measure (Space d)) :=
  tiltGap (V (a,ξ)) (V (t+a,ξ))

theorem shift_gap (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hp : Measurable p) (hq : Measurable q)
    (hp' : (∫⁻ u, p u) ≠ ∞) (hq' : (∫⁻ u, q u) ≠ ∞) (t : Space d) :
    ∀ᵐ a ∂volume, Integrable (shiftGap V a t) σ ∧
      (∫ ξ, shiftGap V a t ξ ∂σ) = ρ^2 * α *
        (shiftedPair (signedPotential p q) k t - shiftedPair (signedPotential p q) k 0) := by
  have hx := reference_exp_real h hv hi
  have hy := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae hx
  have hm := mixed_target h hv hi ev hr ha hs hc hn hp hq hp' hq'
  filter_upwards [hx,hy,hm 0,hm t] with a hx' hy' h0 ht
  rw [zero_add] at h0
  obtain ⟨hfi,he⟩ := integrated_gap (X:=fun ξ => V (a,ξ)) (Y:=fun ξ => V (t+a,ξ))
    hx'.1 hy'.1 h0.1 ht.1 (hx'.2.trans hy'.2.symm)
  refine ⟨hfi,he.trans ?_⟩
  rw [ht.2,h0.2]
  ring

#print axioms reference_exp_real
#print axioms mixed_target
#print axioms shift_gap
end Paper2.Canonical
end
