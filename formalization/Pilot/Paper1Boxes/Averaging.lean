import Pilot.Paper1Boxes.MixedMoments

/-! Average the conditional moments. Keep all displacements, including those
outside the difference box, in the statement. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.Reference Paper1.Boxes.RandomFilling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Mixed
set_option maxHeartbeats 1800000
variable {d k l : ℕ} {A W S V T : Type} [MeasurableSpace A]
  [Fintype W] [Fintype V] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
  [MeasurableSpace (Finset T)] [MeasurableSingletonClass (Finset T)]
  {μ : Measure A} [IsProbabilityMeasure μ]
  {B : (Grid d → A) → Option (W × S)} {E : (Grid d → A) → Option (V × T)}
  {a : W → S → Disp d} {b : V → T → Disp d}
  {φ : ℝ} {P : Finset S → ℝ} {Q : Finset T → ℝ}

omit [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)] in
theorem score_integral {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    (f : W → S → ℝ) {L : Ω → Option (W × S)}
    (hm : ∀ u, MeasurableSet {z | L z = u}) :
    Integrable (fun z => score f (L z)) ρ ∧
      (∫ z, score f (L z) ∂ρ) = ∑ w, ∑ i, partMass ρ L w i * f w i := by
  let g := fun w i => {z | L z = some (w,i)}.indicator (fun _ => f w i)
  have hi (w : W) (i : S) : Integrable (g w i) ρ :=
    (integrable_const _).indicator (hm _)
  have hw (w : W) : Integrable (fun z => ∑ i, g w i z) ρ :=
    integrable_finset_sum _ (fun i _ => hi w i)
  have h : (fun z => score f (L z)) = (fun z => ∑ w, ∑ i, g w i z) := by
    funext z
    rcases hx : L z with (_|⟨v,j⟩)
    · simp [g,Set.indicator,hx,score]
    · simp [g,Set.indicator,hx,score,ite_and]
  rw [h]
  refine ⟨integrable_finset_sum _ (fun w _ => hw w),?_⟩
  rw [integral_finset_sum _ (fun w _ => hw w)]
  refine sum_congr rfl (fun w _ => ?_)
  rw [integral_finset_sum _ (fun i _ => hi w i)]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [g,integral_indicator (hm (some (w,i))),setIntegral_const,smul_eq_mul,partMass]

def realBit {Ω : Type} (Y : Ω → Bool) (z : Ω) : ℝ := if Y z then 1 else 0

theorem bit_meas {Ω : Type} [MeasurableSpace Ω] {Y : Ω → Bool} (hy : Measurable Y) :
    Measurable (realBit Y) := (measurable_of_finite (fun b : Bool => if b then (1:ℝ) else 0)).comp hy

theorem bit_bound {Ω : Type} (Y : Ω → Bool) (z : Ω) : |realBit Y z| ≤ 1 := by
  unfold realBit
  split <;> simp

def kernel (μ : Measure A) [IsProbabilityMeasure μ] (Y : (Grid d → A) → Bool) (φ : ℝ)
    (h : Grid d) : ℝ := corr μ (realBit Y) (realBit Y) h - φ^2

theorem statistics (r : S) (s : T) (hp : Legal k φ P) (hq : Legal l φ Q)
    (hb : Readable (iid μ (Grid d)) B) (he : Readable (iid μ (Grid d)) E)
    (hr : Reroot B a shift (iid μ (Grid d))) (ht : Reroot E b shift (iid μ (Grid d)))
    (hc : ∀ᵐ z ∂iid μ (Grid d), E z ≠ none ↔ B z = none) :
    let ρ := μ.prod ((law hp).prod (law hq))
    let Y := output a b r s B E
    Readable (iid ρ (Grid d)) Y ∧ (∫ z, realBit Y z ∂iid ρ (Grid d)) = φ ∧
    ∀ h, kernel ρ Y φ h =
      (∑ w, ∑ i, partMass (iid μ (Grid d)) B w i * moment a P φ h w i) +
      (∑ v, ∑ j, partMass (iid μ (Grid d)) E v j * moment b Q φ h v j) := by
  intro ρ Y
  have hy : Readable (iid ρ (Grid d)) Y := read_output a b r s hb he
  have hm : Measurable (realBit Y) := bit_meas (measurable_to_countable' hy.1)
  refine ⟨hy,?_,?_⟩
  · rw [unpack (μ:=μ) (ν:=law hp) (η:=law hq) _ hm (bit_bound Y)]
    have hφ : (∫ _z, φ ∂iid μ (Grid d)) = φ := by simp
    refine Eq.trans ?_ hφ
    apply integral_congr_ae
    filter_upwards [hc] with z hz
    exact first a b r s hp hq (B z) (E z) hz
  · intro h
    let F := fun z => realBit Y z * realBit Y (shift h z)
    have hm' : Measurable F := hm.mul (hm.comp (shift_meas _))
    have hf : ∀ z, |F z| ≤ 1 := fun z => by
      unfold F
      rw [abs_mul]
      exact mul_le_one₀ (bit_bound Y z) (abs_nonneg _) (bit_bound Y _)
    change (∫ z, F z ∂iid (μ.prod ((law hp).prod (law hq))) (Grid d)) - φ^2 = _
    rw [unpack (μ:=μ) (ν:=law hp) (η:=law hq) F hm' hf]
    obtain ⟨hi,hi'⟩ := score_integral (ρ:=iid μ (Grid d)) (moment a P φ h) hb.1
    obtain ⟨hj,hj'⟩ := score_integral (ρ:=iid μ (Grid d)) (moment b Q φ h) he.1
    rw [← hi',← hj',← integral_add hi hj,sub_eq_iff_eq_add]
    have hφ : (∫ _z, φ^2 ∂iid μ (Grid d)) = φ^2 := by simp
    refine Eq.trans ?_ (congrArg (fun t => (∫ z, score (moment a P φ h) (B z) + score (moment b Q φ h) (E z) ∂iid μ (Grid d)) + t) hφ)
    have hsum : Integrable (fun z => score (moment a P φ h) (B z) + score (moment b Q φ h) (E z))
        (iid μ (Grid d)) := hi.add hj
    refine Eq.trans ?_ (integral_add hsum (integrable_const (φ^2)))
    apply integral_congr_ae
    filter_upwards [second r s h hp hq hr ht hc] with z hz
    exact sub_eq_iff_eq_add.mp hz

#print axioms score_integral
#print axioms realBit
#print axioms bit_meas
#print axioms bit_bound
#print axioms kernel
#print axioms statistics
end Paper1.Boxes.Mixed
end
