import Pilot.Paper2Full.CanonicalWeightedFinite
import Pilot.Paper2Full.RealPotential
import Pilot.Paper2Full.CanonicalGap

/-! The two mixed terms are evaluated by translating the displacement
test, leaving the same insertion density at the first location. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Real
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2200000
variable {E : Type} [MeasurableSpace E] {τ : Measure E}

theorem real_weighted_sub {X Y : E → ℝ} {A B : E → ℝ≥0∞}
    (hx : Measurable X) (ha : Measurable A) (hb : Measurable B)
    (he : ∀ᵐ ξ ∂τ, Y ξ = (A ξ).toReal - (B ξ).toReal)
    (hi : (∫⁻ ξ, ENNReal.ofReal (exp (-X ξ)) * A ξ ∂τ) ≠ ∞)
    (hj : (∫⁻ ξ, ENNReal.ofReal (exp (-X ξ)) * B ξ ∂τ) ≠ ∞) :
    Integrable (fun ξ => exp (-X ξ) * Y ξ) τ ∧
      (∫ ξ, exp (-X ξ) * Y ξ ∂τ) =
        (∫⁻ ξ, ENNReal.ofReal (exp (-X ξ)) * A ξ ∂τ).toReal -
        (∫⁻ ξ, ENNReal.ofReal (exp (-X ξ)) * B ξ ∂τ).toReal := by
  let L := fun ξ => ENNReal.ofReal (exp (-X ξ))
  have hl : Measurable L := hx.neg.exp.ennreal_ofReal
  have hm : AEMeasurable (fun ξ => L ξ * A ξ) τ := (hl.mul ha).aemeasurable
  have hn : AEMeasurable (fun ξ => L ξ * B ξ) τ := (hl.mul hb).aemeasurable
  have ha' := integrable_toReal_of_lintegral_ne_top hm hi
  have hb' := integrable_toReal_of_lintegral_ne_top hn hj
  have hsub : (fun ξ => exp (-X ξ) * Y ξ) =ᵐ[τ]
      fun ξ => (L ξ * A ξ).toReal - (L ξ * B ξ).toReal := by
    filter_upwards [he] with ξ hξ
    simp only [L,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,hξ,mul_sub]
  refine ⟨(ha'.sub hb').congr hsub.symm,?_⟩
  rw [integral_congr_ae hsub,integral_sub ha' hb',integral_toReal hm (ae_lt_top' hm hi),
    integral_toReal hn (ae_lt_top' hn hj)]

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [IsFiniteMeasure σ]
  {V : Space d × Measure (Space d) → ℝ} {ρ : ℝ} {g : Space d → ℝ}
  {p q : Space d → ℝ≥0∞}

theorem mixed_energy (h : IsPair P Z ρ g) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    (hr : 0 < ρ) (hp : Measurable p) (hq : Measurable q) (t : Space d)
    (hpt : (∫⁻ u, p (t+u) * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞)
    (hqt : (∫⁻ u, q (t+u) * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞) :
    ∀ᵐ a ∂volume, Integrable (fun ξ => exp (-V (a,ξ)) * V (t+a,ξ)) σ ∧
      (∫ ξ, exp (-V (a,ξ)) * V (t+a,ξ) ∂σ) =
        ρ^2 * (∫ u, signedPotential p q (t+u) * g u) := by
  let f := fun u => p (t+u)
  let j := fun u => q (t+u)
  have hf : Measurable f := hp.comp (measurable_const.add measurable_id)
  have hj : Measurable j := hq.comp (measurable_const.add measurable_id)
  have hw := (weighted_spatial_mean hf hj h.corr_measurable h.corr_nonneg hr hpt hqt).2
  filter_upwards [reference_weighted h hv hi hf,reference_weighted h hv hi hj] with a ha hb
  have he : ∀ᵐ ξ ∂σ, V (t+a,ξ) = (energySum f a ξ).toReal - (energySum j a ξ).toReal := by
    filter_upwards [local_reference hv hi h.locallyFinite] with ξ hξ
    rw [ev _ _ hξ]
    simp only [deleteEnergy,energySum,f,j,add_sub_assoc]
  have h1 := real_weighted_sub (X:=fun ξ => V (a,ξ)) (hv.comp measurable_prodMk_left)
    (energySum_meas hf a) (energySum_meas hj a) he (fun e => hpt (ha.symm.trans e)) (fun e => hqt (hb.symm.trans e))
  refine ⟨h1.1,h1.2.trans ?_⟩
  exact (congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ha hb).trans hw.symm

#print axioms real_weighted_sub
#print axioms mixed_energy
end Paper2.Canonical
end
