import Pilot.Paper1Closure.FluxCount
import Pilot.Paper1Boxes.ArrowFlow

/-! Local determination of counts from the arrow and face coordinates.
Each boundary edge queries its source and both adjacent faces. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Arrow Paper1.Boxes.OldGroups
open Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {w : Grid d → Bool}

theorem read_edge (φ : ℝ) (e : Edge d) (hw : ¬ alive u v w e.1) :
    ∃ S : Finset (Grid d), ∀ w' : Grid d → Bool, ∀ U U' : Grid d → ℝ,
      (∀ z ∈ S, w z = w' z) → (∀ z ∈ S, U z = U' z) →
      masked u v φ w U e = masked u v φ w' U' e := by
  obtain ⟨s,hs⟩ := ancestors_read hw
  refine ⟨insert e.1 (insert (e.1-u) (insert (e.1-v) s)),fun w' U U' hf hg => ?_⟩
  have he : ancestors u v w e.1 = ancestors u v w' e.1 :=
    hs w' fun x hx => hf x (by simp [hx])
  simp only [masked,raw,he,hf e.1 (by simp),hg e.1 (by simp),hg (e.1-u) (by simp),hg (e.1-v) (by simp)]

theorem read_count (φ : ℝ) (A : Finset (Grid d)) (hw : ∀ y, ¬ alive u v w y) :
    ∃ S : Finset (Grid d), ∀ w' : Grid d → Bool, ∀ U U' : Grid d → ℝ,
      (∀ z ∈ S, w z = w' z) → (∀ z ∈ S, U z = U' z) →
      fluxCount u v φ A (masked u v φ w U) = fluxCount u v φ A (masked u v φ w' U') := by
  choose s hs using fun e : Edge d => read_edge φ e (hw e.1)
  refine ⟨(edges u v A).biUnion s,fun w' U U' hf hg => ?_⟩
  unfold fluxCount net
  apply congrArg (fun x : ℝ => φ*A.card - x)
  refine sum_congr rfl fun e he => ?_
  rw [hs e w' U U' (fun x hx => hf x (mem_biUnion.mpr ⟨e,he,hx⟩))
    (fun x hx => hg x (mem_biUnion.mpr ⟨e,he,hx⟩))]

theorem local_counts (hd : 2 ≤ d) (φ : ℝ) :
    let u := axis d 0
    let v := axis d 1
    ∀ᵐ w ∂law d, ∀ A : Finset (Grid d),
    ∃ S : Finset (Grid d), ∀ w' : Grid d → Bool, ∀ U U' : Grid d → ℝ,
      (∀ z ∈ S, w z = w' z) → (∀ z ∈ S, U z = U' z) →
      fluxCount u v φ A (masked u v φ w U) = fluxCount u v φ A (masked u v φ w' U') := by
  intro u v
  have h := extinction (height hd) (u:=axis d 0) (v:=axis d 1)
    (by norm_num [height,axis]) (by norm_num [height,axis]) (axes_ne hd)
  filter_upwards [h] with w hw
  exact fun A => read_count φ A hw

#print axioms read_edge
#print axioms read_count
#print axioms local_counts
end Paper1.Closure.Flow
end
