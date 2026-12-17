import Pilot.Paper2Full.PeriodTestIntegrable
import Pilot.Paper2Full.PeriodOneSupport
import Pilot.Paper2Full.PeriodSchedule
import Pilot.Paper2Full.PeriodMoments

/-!
# A single sequence for all compactly supported observations

The same sequence of algebraically independent templates approximates all
first and second factorial moments and every nonnegative Laplace test. The
only local integrability assumption is the second moment of the count.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 4000000
variable {d Ω : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev TestSchedule := Unit ⊕ MomentList ⊕ MomentList ⊕ (ℕ × ℕ)

def testOrder : TestSchedule → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 1

def testTransform : TestSchedule → ℝ → ℝ
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => fun a => Real.exp (-a)

theorem universal_templates [Nonempty d]
    (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hm : ∀ r, 0 < r → Measurable (massAt X hx r))
    (hi : ∀ r, 0 < r → Integrable (fun x => massAt X hx r x ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun x => observable f (X x)))
    (h2 : ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun x => observable f (X x)))
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1)
    (hpos : 0 < ∫ x, observable (fun y : Fin 1 → d → ℝ => φ (y 0)) (X x) ∂μ) :
    ∃ (m : ℕ → ℕ) (W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun l => average f id (W l)) atTop (𝓝 (∫ x, observable f (X x) ∂μ))) ∧
      (∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun l => average f id (W l)) atTop (𝓝 (∫ x, observable f (X x) ∂μ))) ∧
      (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        Tendsto (fun l => average f (fun a => Real.exp (-a)) (W l)) atTop
          (𝓝 (∫ x, Real.exp (-observable f (X x)) ∂μ))) := by
  classical
  have hI1 (f : (Fin 1 → d → ℝ) → ℝ) (h : Continuous f) (s : HasCompactSupport f) :=
    test_integrable (by decide : 1 ≤ 2) X hx hi f h s (h1 f h s)
  have hI2 (f : (Fin 2 → d → ℝ) → ℝ) (h : Continuous f) (s : HasCompactSupport f) :=
    test_integrable (le_refl 2) X hx hi f h s (h2 f h s)
  obtain ⟨F,hF,tF⟩ := moment_family X hx hI1
  obtain ⟨B,hB,tB⟩ := moment_family X hx hI2
  obtain ⟨L,hL,tL⟩ := laplace_family X hx hI1
  let f : ∀ i : TestSchedule, (Fin (testOrder i) → d → ℝ) → ℝ
    | .inl _ => fun y => φ (y (0 : Fin 1))
    | .inr (.inl i) => F i
    | .inr (.inr (.inl i)) => B i
    | .inr (.inr (.inr i)) => L i
  have hφ : Continuous (fun y : Fin 1 → d → ℝ => φ (y 0)) := hc.comp (continuous_apply 0)
  have htest (i : TestSchedule) : testOrder i ≤ 2 ∧ Continuous (f i) ∧ HasCompactSupport (f i) ∧
      (testTransform i = id ∨ ((∀ y, 0 ≤ f i y) ∧ testTransform i = fun a => Real.exp (-a))) ∧
      Measurable (fun x => testTransform i (observable (f i) (X x))) := by
    rcases i with i | i | i | i
    · exact ⟨(by decide : 1 ≤ 2),hφ,one_support hs,Or.inl rfl,h1 _ hφ (one_support hs)⟩
    · exact ⟨(by decide : 1 ≤ 2),(hF i).1,(hF i).2,Or.inl rfl,h1 _ (hF i).1 (hF i).2⟩
    · exact ⟨le_rfl,(hB i).1,(hB i).2,Or.inl rfl,h2 _ (hB i).1 (hB i).2⟩
    · exact ⟨(by decide : 1 ≤ 2),(hL i).1,(hL i).2.1,Or.inr ⟨(hL i).2.2,rfl⟩,
        (h1 _ (hL i).1 (hL i).2.1).neg.exp⟩
  obtain ⟨m,W,hw,hlim⟩ := scheduled_templates (n := testOrder) X hx T hp hmeas ht hm hi f testTransform
    (fun i => (htest i).1) (fun i => (htest i).2.1) (fun i => (htest i).2.2.1)
    (fun i => (htest i).2.2.2.1) (fun i => (htest i).2.2.2.2)
    (.inl ()) (0 : Fin 1) rfl hc hs hu (fun _ => rfl) rfl hpos
  have hv (l : ℕ) := (hw l).2.2
  have tp := tF m W hv (fun i => hlim (.inr (.inl i)))
  exact ⟨m,W,hw,tp,tB m W hv (fun i => hlim (.inr (.inr (.inl i)))),
    tL m W hv (fun i => hlim (.inr (.inr (.inr i)))) tp⟩

#print axioms testOrder
#print axioms testTransform
#print axioms universal_templates

end Paper2.Period
