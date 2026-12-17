import Pilot.Paper2Full.CanonicalAtomic
import Pilot.Paper2Full.CrossMoment

/-! The intensity formula transports spatial null sets and clipped moments
to the random counting measure at every deterministic insertion site. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1150000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ} {p : Space d → ℝ≥0∞}

theorem finite_terms (h : IsPair P Z ρ g) (hp : Measurable p)
    (hf : ∀ᵐ x ∂volume, p x ≠ ∞) (a : Space d) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂Z ω, p (a-y) ≠ ∞ := by
  let A := {x | p x = ∞}
  let B := (fun y => a-y) ⁻¹' A
  have hm : MeasurableSet A := hp (measurableSet_singleton ∞)
  have hb : MeasurableSet B := (measurable_const.sub measurable_id) hm
  have h0 : volume A = 0 := by simpa [A,ae_iff] using hf
  have he : volume B = 0 := by
    have hu := lintegral_sub_left_eq_self (μ:=volume) (A.indicator (fun _ => (1 : ℝ≥0∞))) a
    have hv : (fun y => A.indicator (fun _ => (1 : ℝ≥0∞)) (a-y)) = B.indicator (fun _ => 1) := by
      funext y
      by_cases hy : a-y ∈ A <;> simp [Set.indicator,B,hy]
    rw [hv,lintegral_indicator hb,lintegral_indicator hm,setLIntegral_one,setLIntegral_one,h0] at hu
    exact hu
  have hz : (∫⁻ ω, Z ω B ∂P) = 0 := by rw [h.first _ hb,he,zero_mul]
  have hw : Measurable (fun ω => Z ω B) := (Measure.measurable_coe hb).comp h.measurable
  filter_upwards [(lintegral_eq_zero_iff hw).mp hz] with ω hω
  change Z ω B = 0 at hω
  simpa [ae_iff,B,A] using hω

theorem site_energy_finite (h : IsPair P Z ρ g) (hp : Measurable p)
    (hf : ∀ᵐ x ∂volume, p x ≠ ∞) (hi : (∫⁻ u, min (p u) 1) ≠ ∞) (a : Space d) :
    ∀ᵐ ω ∂P, (∫⁻ y, p (a-y) ∂Z ω) ≠ ∞ := by
  have hm : Measurable (fun y => p (a-y)) := hp.comp (measurable_const.sub measurable_id)
  have hw : Measurable (fun y => min (p (a-y)) 1) := hm.min measurable_const
  have he : (∫⁻ ω, ∫⁻ y, min (p (a-y)) 1 ∂Z ω ∂P) ≠ ∞ := by
    have hx : Measurable (fun y => min (p (a-y)) 1) := hw
    rw [first_test h.measurable h.first hx,lintegral_sub_left_eq_self (fun u => min (p u) 1) a]
    exact ENNReal.mul_ne_top hi ENNReal.ofReal_ne_top
  have hn : Measurable (fun ω => ∫⁻ y, min (p (a-y)) 1 ∂Z ω) :=
    (Measure.measurable_lintegral hw).comp h.measurable
  filter_upwards [h.simple,finite_terms h hp hf a,ae_lt_top hn he] with ω hω ht hb
  obtain ⟨S,hS,hZ⟩ := hω
  exact remove_clip hS hZ hm ht hb.ne

#print axioms finite_terms
#print axioms site_energy_finite
end Paper2.Canonical
end
