import Pilot.Paper2Full.RadialInvariantSplit
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Tactic.Linarith

/-! A maximum of one distinguished expectation can be chosen ergodic.
Only compactness of the joint expectation vectors and closure under
conditioning on invariant events are needed. No decomposition theorem
or ergodicity hypothesis enters this selection argument. -/
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 900000

variable {J : Type}

theorem extreme_max_coordinate (S : Set (J → ℝ)) (hs : IsCompact S) (hne : S.Nonempty) (j : J) :
    ∃ x ∈ S.extremePoints ℝ, ∀ y ∈ S, y j ≤ x j := by
  obtain ⟨u,hu,hmax⟩ := hs.exists_isMaxOn hne (continuous_apply j).continuousOn
  let M := S ∩ {x | x j = u j}
  have hm : IsCompact M := hs.inter_right (isClosed_eq (continuous_apply j) continuous_const)
  obtain ⟨x,hx⟩ := hm.extremePoints_nonempty (show M.Nonempty from ⟨u,hu,rfl⟩)
  obtain ⟨⟨hxS,hxj⟩,hex⟩ := mem_extremePoints_iff_left.mp hx
  change x j = u j at hxj
  refine ⟨x,mem_extremePoints_iff_left.mpr ⟨hxS,?_⟩,fun y hy => (hmax hy).trans hxj.ge⟩
  intro y hy z hz hseg
  have hyj : y j ≤ u j := hmax hy
  have hzj : z j ≤ u j := hmax hz
  have hpair : y j = u j ∧ z j = u j := by
    obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
    have h := congrFun he j
    change a * y j + b * z j = x j at h
    have heq : a * (u j - y j) + b * (u j - z j) = 0 := by
      have hh : (a + b) * u j = 1 * u j := congrArg (fun t : ℝ => t * u j) hab
      linarith
    have h1 := mul_nonneg ha.le (sub_nonneg.mpr hyj)
    have h2 := mul_nonneg hb.le (sub_nonneg.mpr hzj)
    constructor
    · by_contra hn
      have hp := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hyj hn))
      linarith
    · by_contra hn
      have hp := mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hzj hn))
      linarith
  exact hex y ⟨hy,hpair.1⟩ z ⟨hz,hpair.2⟩ hseg

variable {Ω I : Type} [MeasurableSpace Ω]

theorem ergodic_max_expectation (T : I → Ω → Ω) (C : Set (Measure Ω))
    (hp : ∀ P ∈ C, IsProbabilityMeasure P) (hne : C.Nonempty)
    (hc : ∀ P ∈ C, ∀ A : Set Ω, MeasurableSet A → P A ≠ 0 →
      (∀ w, T w ⁻¹' A =ᵐ[P] A) → eventLaw P A ∈ C)
    (F : J → Ω → ℝ≥0∞) (hf : ∀ P ∈ C, ∀ j, (∫⁻ ω, F j ω ∂P) ≠ ∞)
    (j : J) :
    let coord := fun P : Measure Ω => fun k => (∫⁻ ω, F k ω ∂P).toReal
    InjOn coord C → IsCompact (coord '' C) →
    ∃ P ∈ C, (∀ Q ∈ C, coord Q j ≤ coord P j) ∧
      ∀ A : Set Ω, MeasurableSet A → (∀ w, T w ⁻¹' A =ᵐ[P] A) → P A = 0 ∨ P Aᶜ = 0 := by
  intro coord hinj hcompact
  obtain ⟨x,hx,hmax⟩ := extreme_max_coordinate _ hcompact (hne.image coord) j
  obtain ⟨hm,he⟩ := mem_extremePoints_iff_left.mp hx
  obtain ⟨P,hP,rfl⟩ := hm
  haveI : IsProbabilityMeasure P := hp P hP
  refine ⟨P,hP,fun Q hQ => hmax _ (mem_image_of_mem coord hQ),?_⟩
  intro A ha hi
  by_cases h : P A = 0
  · exact Or.inl h
  by_cases hk : P Aᶜ = 0
  · exact Or.inr hk
  have hl := hc P hP A ha h hi
  have hr := hc P hP Aᶜ ha.compl hk (fun w => invariant_complement (hi w))
  obtain ⟨h1,h2,hs⟩ := event_weights ha h hk
  exfalso
  apply event_unequal ha hk
  apply hinj hl hP
  apply he _ (mem_image_of_mem coord hl) _ (mem_image_of_mem coord hr)
  refine ⟨(P A).toReal,(P Aᶜ).toReal,h1,h2,hs,?_⟩
  funext k
  exact event_nonnegative_integral ha h hk (hf P hP k)

#print axioms extreme_max_coordinate
#print axioms ergodic_max_expectation
end Paper2.Selection
end
