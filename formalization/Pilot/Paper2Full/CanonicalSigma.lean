import Pilot.Paper2Full.CanonicalOverlap
import Pilot.Paper2Full.CanMeasMixture

/-! For each bounded window the representing measure works simultaneously
for every nonnegative test, including indicators and unbounded tests. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s t u : Set (Space d)} {N M : Ω → ℕ}

theorem mixture_slice (hS : MeasurableSet s) (hZ : Measurable Z)
    (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω)) (hp : Measurable p) (hq : Measurable q)
    (hN : Measurable N) :
    ∃ σ : Measure (Measure (Space d)), ∀ F : Space d × Measure (Space d) → ℝ≥0∞, Measurable F →
      (∫⁻ ω, ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂slice s p q ((Z ω).restrict sᶜ) (N ω) ∂volume ∂P) =
        ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂σ := by
  let A := fun a b : Space d => p (a-b)
  let B := fun a b : Space d => q (a-b)
  have hA : Measurable (Function.uncurry A) := hp.comp (measurable_fst.sub measurable_snd)
  have hB : Measurable (Function.uncurry B) := hq.comp (measurable_fst.sub measurable_snd)
  have e (η : Measure (Space d)) (n : ℕ) : slice s p q η n =
      countDelete (volume.restrict s) (field A B) (interaction A B) η n := by cases n <;> rfl
  simp_rw [e]
  exact window_delete_mixture hS hA hB hZ hl hN

theorem window_sigma (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    (hS : MeasurableSet s) (hN : Specification P Z p q s N)
    (hv : 0 < volume s) (hfin : volume s ≠ ∞) :
    ∃ σ : Measure (Measure (Space d)),
      (∀ f : Measure (Space d) → ℝ≥0∞, Measurable f → massTest P Z p q s N f = ∫⁻ ξ, f ξ ∂σ) ∧
      ∀ F G : Space d × Measure (Space d) → ℝ≥0∞, Measurable F → Measurable G →
        (∀ a ξ, IsLocallyFiniteMeasure ξ → G (a,ξ + Measure.dirac a) =
          ENNReal.ofReal (Real.exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * F (a,ξ)) →
        (∫⁻ ω, ∫⁻ a in s, G (a,Z ω) ∂Z ω ∂P) = ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂σ := by
  obtain ⟨σ,hσ⟩ := mixture_slice hS h.measurable h.locallyFinite hp hq hN.1
  refine ⟨σ,?_,?_⟩
  · intro f hf
    have hh := hσ (fun z => f z.2) (hf.comp measurable_snd)
    apply (ENNReal.mul_right_inj hv.ne' hfin).mp
    unfold massTest
    simp only [setLIntegral_const] at hh
    simp_rw [mul_comm _ (volume s)] at hh
    rw [lintegral_const_mul' _ _ hfin] at hh
    exact hh
  · intro F G hF hG eG
    exact (disintegrate_marks hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hS hN hF hG eG).trans (hσ F hF)

theorem common_sigma (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    (hS : MeasurableSet s) (hN : Specification P Z p q s N)
    (hv : 0 < volume s) (hfin : volume s ≠ ∞) :
    ∃ σ : Measure (Measure (Space d)), ∀ (t : Set (Space d)) (M : Ω → ℕ),
      MeasurableSet t → Specification P Z p q t M → volume t ≠ ∞ →
      0 < volume (s ∩ t) →
      ∀ F G : Space d × Measure (Space d) → ℝ≥0∞, Measurable F → Measurable G →
        (∀ a ξ, IsLocallyFiniteMeasure ξ → G (a,ξ + Measure.dirac a) =
          ENNReal.ofReal (Real.exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * F (a,ξ)) →
        (∫⁻ ω, ∫⁻ a in t, G (a,Z ω) ∂Z ω ∂P) = ∫⁻ a in t, ∫⁻ ξ, F (a,ξ) ∂σ := by
  obtain ⟨σ,hσ,_⟩ := window_sigma hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hS hN hv hfin
  refine ⟨σ,?_⟩
  intro t M hT hM ht hst
  have hv' : 0 < volume t := hst.trans_le (measure_mono inter_subset_right)
  have hf' : volume (s ∩ t) ≠ ∞ := (lt_of_le_of_lt (measure_mono inter_subset_left) hfin.lt_top).ne
  obtain ⟨τ,hτ,hh⟩ := window_sigma hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hT hM hv' ht
  have he : σ = τ := by
    ext D hD
    let f := D.indicator (fun _ => (1 : ℝ≥0∞))
    have hm : Measurable f := measurable_const.indicator hD
    have eq := overlap_independent hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hS hN hT hM
      (hS.inter hT) inter_subset_left inter_subset_right hst hf' hm
    rw [hσ f hm,hτ f hm] at eq
    simpa only [f,lintegral_indicator hD,setLIntegral_one] using eq
  rw [he]
  exact hh

#print axioms mixture_slice
#print axioms window_sigma
#print axioms common_sigma
end Paper2.Canonical
end
