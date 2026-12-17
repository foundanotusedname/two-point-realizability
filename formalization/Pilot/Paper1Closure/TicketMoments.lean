import Pilot.Paper1Closure.FlowInput
import Pilot.Paper1Closure.NormalizedCount
import Pilot.Paper1Closure.UniformMixture

/-! Integrating the actual bounded integer ticket against the common face tape.
The floor and cutoff are redundant on every feasible cell on a full set of arrows. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.FlowInput
variable {d : ℕ} {φ : ℝ} {A B : Finset (Grid d)}
local instance : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

abbrev feasible (φ : ℝ) (A : Finset (Grid d)) :=
  (boundarySize (axis d 0) (axis d 1) A:ℝ) ≤ min φ (1-φ)*A.card

def decode (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min ⌊x⌋₊ N,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem decode_cast {N : ℕ} (k : Fin (N+1)) : decode N (k.val:ℝ) = k := by
  apply Fin.ext
  change min ⌊(k.val:ℝ)⌋₊ N = k.val
  rw [Nat.floor_natCast,min_eq_left (by omega : k.val ≤ N)]

theorem exact_faces (hd : 2 ≤ d) (φ : ℝ) :
    ∀ᵐ w ∂Arrow.law d, ∀ A : Finset (Grid d), feasible φ A → ∀ U : Grid d → ℝ,
      ((ticket φ A (Layers.join (w,U))).val:ℝ) = actual φ A (Layers.join (w,U)) := by
  filter_upwards [count_integral_ae hd φ] with w hw
  intro A ha U
  obtain ⟨k,hk,he⟩ := hw U A
  have ht : actual φ A (Layers.join (w,U)) = k := hk
  obtain ⟨h0,h1,_⟩ := capacity ha he
  have hn : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  let j : Fin (A.card+1) := ⟨k.toNat,by omega⟩
  have hj : actual φ A (Layers.join (w,U)) = (j.val:ℝ) := ht.trans hn.symm
  change ((decode A.card (actual φ A (Layers.join (w,U)))).val:ℝ) = _
  rw [hj,decode_cast]

theorem face_law (hd : 2 ≤ d) (ha : feasible φ A) :
    ∀ᵐ w ∂Arrow.law d, ∀ g : Fin (A.card+1) → ℝ,
      (∫ U, g (ticket φ A (Layers.join (w,U))) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) =
      weighted (countWeight A.card (fun U => actual φ A (Layers.join (w,U)))) g := by
  filter_upwards [exact_faces hd φ] with w hw
  intro g
  let f := fun U => actual φ A (Layers.join (w,U))
  have hm : Measurable f := flux_meas (axis d 0) (axis d 1) φ w A
  have hs (U) : ∃ k : Fin (A.card+1), f U = (k.val:ℝ) :=
    ⟨ticket φ A (Layers.join (w,U)),(hw A ha U).symm⟩
  have he := count_expect hm hs (fun x => g (decode A.card x))
  simp only [decode_cast] at he
  exact he.symm

def share (φ : ℝ) (A : Finset (Grid d)) (p : Grid d → Mark) : ℝ :=
  ((ticket φ A p).val:ℝ)/A.card

theorem share_mean (hd : 2 ≤ d) (ha : feasible φ A) (hn : A.Nonempty) :
    ∀ᵐ w ∂Arrow.law d,
      (∫ U, share φ A (Layers.join (w,U)) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) = φ := by
  filter_upwards [exact_faces hd φ] with w hw
  simp only [share,hw A ha]
  exact proportion_mean hd φ w hn

theorem share_cross (hd : 2 ≤ d) (ha : feasible φ A) (hb : feasible φ B)
    (hna : A.Nonempty) (hnb : B.Nonempty) (hab : Disjoint A B) :
    ∀ᵐ w ∂Arrow.law d,
      (∫ U, (share φ A (Layers.join (w,U)) - φ) * (share φ B (Layers.join (w,U)) - φ)
        ∂iid Paper1Phase.FluxReal.uniform (Grid d)) =
        -((between (axis d 0) (axis d 1) A B).card:ℝ)/(12*A.card*B.card) := by
  filter_upwards [exact_faces hd φ] with w hw
  simp only [share,hw A ha,hw B hb]
  exact proportion_cross hd φ w hna hnb hab

theorem share_same (hd : 2 ≤ d) (ha : feasible φ A) (hn : 2 ≤ A.card) (i j : Fin A.card) :
    ∀ᵐ w ∂Arrow.law d,
      (∫ U, pairMoment A.card (ticket φ A (Layers.join (w,U))) i j
        ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
      if i = j then φ*(1-φ) else offDiag φ A.card (boundarySize (axis d 0) (axis d 1) A) := by
  filter_upwards [face_law hd ha,masked_same hd φ A hn ha] with w h1 h2
  rw [h1 (fun k => pairMoment A.card k i j)]
  exact h2 i j

#print axioms feasible
#print axioms decode
#print axioms decode_cast
#print axioms exact_faces
#print axioms face_law
#print axioms share
#print axioms share_mean
#print axioms share_cross
#print axioms share_same
end Paper1.Closure.FlowInput
end
