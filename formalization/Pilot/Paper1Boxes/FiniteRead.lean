import Pilot.Paper1Boxes.ShellCoding

/-! Closure of measurable finitary rules under a finite family of queries
and under a further query selected by a countable-valued first response. -/
open Finset MeasureTheory Paper1Full.Resampling Paper1.Boxes.ShellGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes
set_option maxHeartbeats 1400000
variable {d : ℕ} {A B C I : Type} [MeasurableSpace A]
  {μ : Measure (Grid d → A)} {f : (Grid d → A) → B}

def Readable (μ : Measure (Grid d → A)) (f : (Grid d → A) → B) :=
  (∀ b, MeasurableSet {w | f w = b}) ∧ ∀ᵐ w ∂μ, Determined f w

namespace Readable

theorem const (μ : Measure (Grid d → A)) (b : B) : Readable μ (fun _ => b) := by
  constructor
  · intro v
    by_cases he : b = v <;> simp [he]
  · exact Filter.Eventually.of_forall (fun _ => ⟨∅,fun _ _ => rfl⟩)

theorem bind [Countable B] (hf : Readable μ f) (g : B → (Grid d → A) → C)
    (hg : ∀ b, Readable μ (g b)) : Readable μ (fun w => g (f w) w) := by
  constructor
  · intro c
    have he : {w | g (f w) w = c} = ⋃ b, {w | f w = b} ∩ {w | g b w = c} := by
      ext w
      simp
    rw [he]
    exact MeasurableSet.iUnion (fun b => (hf.1 b).inter ((hg b).1 c))
  · filter_upwards [hf.2,ae_all_iff.mpr (fun b => (hg b).2)] with w hw hh
    obtain ⟨s,hs⟩ := hw
    obtain ⟨t,ht⟩ := hh (f w)
    refine ⟨s ∪ t,?_⟩
    intro w' h
    have he := hs w' (fun i hi => h i (mem_union.mpr (Or.inl hi)))
    dsimp only
    rw [← he]
    exact ht w' (fun i hi => h i (mem_union.mpr (Or.inr hi)))

theorem map [Countable B] (hf : Readable μ f) (g : B → C) : Readable μ (fun w => g (f w)) :=
  hf.bind (fun b _ => g b) (fun b => const μ (g b))

theorem finite (s : Finset I) (g : I → (Grid d → A) → B)
    (hg : ∀ i ∈ s, Readable μ (g i)) : Readable μ (fun w (i : s) => g i.val w) := by
  constructor
  · intro b
    have he : {w | (fun i : s => g i.val w) = b} = ⋂ i : s, {w | g i.val w = b i} := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_iInter,funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i : s => (hg i.val i.property).1 (b i)
  · filter_upwards [ae_all_iff.mpr (fun i : s => (hg i.val i.property).2)] with w hw
    unfold Determined at hw
    choose t ht using hw
    refine ⟨s.attach.biUnion t,?_⟩
    intro w' h
    funext i
    exact ht i w' (fun j hj => h j (mem_biUnion.mpr ⟨i,mem_attach _ _,hj⟩))

theorem combine [Countable B] (s : Finset I) (g : I → (Grid d → A) → B)
    (hg : ∀ i ∈ s, Readable μ (g i)) (out : (Grid d → A) → C)
    (he : ∀ w w', (∀ i ∈ s, g i w = g i w') → out w = out w') : Readable μ out := by
  let F := fun w (i : s) => g i.val w
  have hf : Readable μ F := finite s g hg
  constructor
  · intro c
    let S := F '' {w | out w = c}
    have hm : {w | out w = c} = ⋃ b : S, {w | F w = b.val} := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      constructor
      · exact fun hw => ⟨⟨F w,⟨w,hw,rfl⟩⟩,rfl⟩
      · rintro ⟨⟨b,v,hv,rfl⟩,h⟩
        exact (he w v (fun i hi => congrFun h ⟨i,hi⟩)).trans hv
    rw [hm]
    exact MeasurableSet.iUnion (fun b => hf.1 b.val)
  · filter_upwards [hf.2] with w hw
    obtain ⟨t,ht⟩ := hw
    exact ⟨t,fun w' h => he w w' (fun i hi => congrFun (ht w' h) ⟨i,hi⟩)⟩

theorem filt (s : Finset I) (g : I → (Grid d → A) → Prop)
    (hg : ∀ i ∈ s, Readable μ (fun w => decide (g i w))) :
    Readable μ (fun w => s.filter (fun i => g i w)) := by
  apply combine s (fun i w => decide (g i w)) hg
  intro w w' h
  apply filter_congr
  intro i hi
  have hh := h i hi
  simpa using congrArg (· = true) hh

theorem union [Countable B] [DecidableEq B] (s : Finset I) (g : I → (Grid d → A) → Finset B)
    (hg : ∀ i ∈ s, Readable μ (g i)) : Readable μ (fun w => s.biUnion (fun i => g i w)) := by
  apply combine s g hg
  intro w w' h
  exact biUnion_congr rfl h

theorem sum [Countable B] [AddCommMonoid B] (s : Finset I) (g : I → (Grid d → A) → B)
    (hg : ∀ i ∈ s, Readable μ (g i)) : Readable μ (fun w => ∑ i ∈ s, g i w) := by
  apply combine s g hg
  intro w w' h
  exact sum_congr rfl h

#print axioms Paper1.Boxes.Readable
#print axioms const
#print axioms bind
#print axioms map
#print axioms finite
#print axioms combine
#print axioms filt
#print axioms union
#print axioms sum
end Readable
end Paper1.Boxes
end
