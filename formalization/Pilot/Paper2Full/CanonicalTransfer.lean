import Pilot.Paper2Full.CubeEntropy

/-! A positive insertion density transfers almost sure properties through
one insertion. This works for arbitrary measurable events, even before
finiteness of the reference measure has been proved. -/
open MeasureTheory Set Filter Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [SigmaFinite σ]
  {V : Space d × Measure (Space d) → ℝ}

theorem insertion_ae (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    {A : Set (Measure (Space d))} (ha : MeasurableSet A) (hz : ∀ᵐ ω ∂P, Z ω ∈ A) :
    ∀ᵐ a ∂(volume : Measure (Space d)), ∀ᵐ ξ ∂σ, ξ + Measure.dirac a ∈ A := by
  let G : Space d × Measure (Space d) → ℝ≥0∞ := fun z => Aᶜ.indicator (fun _ => 1) z.2
  have hg : Measurable G := (measurable_const.indicator ha.compl).comp measurable_snd
  let F : Space d × Measure (Space d) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-V z)) * G (z.1,z.2 + Measure.dirac z.1)
  have hf : Measurable F := hv.neg.exp.ennreal_ofReal.mul (hg.comp
    (measurable_fst.prodMk (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst))))
  have he : (∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂σ) = 0 := by
    refine (hi G hg).symm.trans ?_
    calc
      _ = ∫⁻ _ω, (0:ℝ≥0∞) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hz] with ω hω
        simp [G,hω]
      _ = 0 := lintegral_zero
  filter_upwards [(lintegral_eq_zero_iff (hf.lintegral_prod_right' (ν:=σ))).mp he] with a ha'
  have hfa : Measurable (fun ξ => F (a,ξ)) := hf.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff hfa).mp ha'] with ξ hξ
  change F (a,ξ) = 0 at hξ
  by_contra hbad
  have hp := (ENNReal.ofReal_pos.mpr (Real.exp_pos (-V (a,ξ)))).ne'
  exact hp (by simpa [F,G,hbad] using hξ)

theorem deletion_ae (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    {A : Set (Measure (Space d))} (ha : MeasurableSet A) (hz : ∀ᵐ ω ∂P, Z ω ∈ A)
    (hdel : ∀ (a : Space d) (ξ : Measure (Space d)), ξ + Measure.dirac a ∈ A → ξ ∈ A) :
    ∀ᵐ ξ ∂σ, ξ ∈ A := by
  obtain ⟨a,ha'⟩ := (insertion_ae hv hi ha hz).exists
  filter_upwards [ha'] with ξ hξ
  exact hdel a ξ hξ

#print axioms insertion_ae
#print axioms deletion_ae
end Paper2.Canonical
end
