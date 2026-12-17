import Pilot.Paper2Full.CanonicalExteriorAE
import Pilot.Paper2Full.CanonicalDelete

/-! The fixed-count deletion formula at the random observed count, using
only cube specifications and the prescribed pair moments for finiteness. -/
open MeasureTheory Real Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k g : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)}

theorem null_difference (hp : Measurable p) (hf : ∀ᵐ u ∂volume, p u ≠ ∞) (s : Set (Space d)) :
    ∀ᵐ a ∂volume.restrict s, ∀ᵐ b ∂volume.restrict s, p (a-b) ≠ ∞ := by
  refine ae_of_all _ fun a => ae_restrict_of_ae ?_
  let F : Space d → ℝ≥0∞ := fun u => if p u = ∞ then 1 else 0
  have hF : Measurable F := Measurable.ite (hp (measurableSet_singleton ∞)) measurable_const measurable_const
  have hz : (∫⁻ x, F x) = 0 := by
    refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
    filter_upwards [hf] with x hx
    simp [F,hx]
  have hh : Measurable (fun b => F (a-b)) := hF.comp (measurable_const.sub measurable_id)
  have he := (lintegral_sub_left_eq_self (μ:=volume) F a).trans hz
  filter_upwards [(lintegral_eq_zero_iff hh).mp he] with b hb
  intro htop
  simp [F,htop] at hb

theorem observed_deletion (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ N, CanonicalUpdate P Z p q (cube d R) N)
    (hS : MeasurableSet s) {N : Ω → ℕ} (hN : CanonicalUpdate P Z p q s N)
    {F : Space d × Measure (Space d) → ℝ≥0∞} (hF : Measurable F) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, N ω = n+1 →
      let η := (Z ω).restrict sᶜ
      let A := fun a b : Space d => p (a-b)
      let B := fun a b : Space d => q (a-b)
      (∫⁻ x, ∑ i, ENNReal.ofReal (exp (deleteEnergy A B (x i) (fill η (rest i x)))) *
        F (x i,fill η (rest i x)) ∂countLaw (volume.restrict s) (field A B η) (interaction A B) (n+1)) =
        ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂deleteSigma (volume.restrict s) (field A B η) (interaction A B) η n := by
  have hf := canonical_finite hr ha hs hc hn hk h hp hq hsym hneg hu
  have hfield := canonical_exterior hr ha hs hc hn hk h hp hq hsym hneg hu hS
  have hbp := null_difference hp hf.1 s
  have hbq := null_difference hq ((ae_lt_top hq hneg).mono fun _ hx => hx.ne) s
  let A := fun a b : Space d => p (a-b)
  let B := fun a b : Space d => q (a-b)
  have hA : Measurable (Function.uncurry A) := hp.comp (measurable_fst.sub measurable_snd)
  have hB : Measurable (Function.uncurry B) := hq.comp (measurable_fst.sub measurable_snd)
  have eA (a b : Space d) : A a b = A b a := by simpa only [A,neg_sub] using hsym (b-a)
  have eB (a b : Space d) : B a b = B b a := by simpa only [B,neg_sub] using hsymq (b-a)
  filter_upwards [h.locallyFinite,hfield,hN.2.1] with ω hω hw hz
  intro n he
  haveI : IsLocallyFiniteMeasure (Z ω) := hω
  obtain ⟨_,hz0,hzt⟩ := hz
  rw [he] at hz0 hzt
  exact canonical_delete_factor (η:=(Z ω).restrict sᶜ) hA hB eA eB hw.1 hw.2 hbp hbq hz0 hzt hF

#print axioms null_difference
#print axioms observed_deletion
end Paper2.Canonical
end
