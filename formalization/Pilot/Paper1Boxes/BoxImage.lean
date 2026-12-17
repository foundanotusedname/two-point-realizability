import Pilot.Paper1Boxes.Interior
import Pilot.Paper1Boxes.Affine

/-! The fixed-count law slice and its images under finite-dimensional observations. -/
open Finset
noncomputable section
namespace Paper1.Boxes
variable {S E : Type*} [Fintype S] [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℝ E]

def changes (S : Type*) [Fintype S] [DecidableEq S] (k : ℕ) : Submodule ℝ (Finset S → ℝ) where
  carrier := {r | (∀ X : Finset S, X.card ≠ k → r X = 0) ∧
    avg r (fun _ => 1) = 0 ∧ ∀ i, avg r (occ i) = 0}
  zero_mem' := by simp [avg]
  add_mem' := by
    rintro p q ⟨hp,hm,hi⟩ ⟨hq,hn,hj⟩
    have h (f : Finset S → ℝ) : avg (p+q) f = avg p f + avg q f := by
      simp [avg,add_mul,sum_add_distrib]
    exact ⟨fun X hx => by simp [hp X hx,hq X hx],by rw [h,hm,hn,add_zero],
      fun i => by rw [h,hi,hj,add_zero]⟩
  smul_mem' := by
    rintro t p ⟨hp,hm,hi⟩
    have h (f : Finset S → ℝ) : avg (t • p) f = t * avg p f := by simp [avg,mul_sum,mul_assoc]
    exact ⟨fun X hx => by simp [hp X hx],by rw [h,hm,mul_zero],
      fun i => by rw [h,hi,mul_zero]⟩

theorem legal_iff {k : ℕ} {φ : ℝ} {p : Finset S → ℝ} (hp : Legal k φ p) (q : Finset S → ℝ) :
    Legal k φ q ↔ q - p ∈ changes S k ∧ (∀ X : Finset S, X.card = k → 0 ≤ q X) := by
  have h (f : Finset S → ℝ) : avg (q-p) f = avg q f - avg p f := by
    simp [avg,sub_mul,sum_sub_distrib]
  constructor
  · intro hq
    exact ⟨⟨fun X hx => by simp [hq.2.1 X hx,hp.2.1 X hx],
      by rw [h,hq.2.2.1,hp.2.2.1,sub_self],
      fun i => by rw [h,hq.2.2.2 i,hp.2.2.2 i,sub_self]⟩,fun X _ => hq.1 X⟩
  · rintro ⟨⟨hu,hm,hi⟩,hpos⟩
    have hz (X : Finset S) (hx : X.card ≠ k) : q X = 0 := by
      simpa [hp.2.1 X hx] using hu X hx
    refine ⟨fun X => ?_,hz,?_,?_⟩
    · by_cases hx : X.card = k
      · exact hpos X hx
      · exact le_of_eq (hz X hx).symm
    · rw [h,hp.2.2.1] at hm
      exact sub_eq_zero.mp hm
    · intro i
      have hh := hi i
      rw [h,hp.2.2.2 i] at hh
      exact sub_eq_zero.mp hh

theorem legal_image_interior {k : ℕ} (hk : k ≤ Fintype.card S) (hn : 0 < Fintype.card S)
    (A : (Finset S → ℝ) →ₗ[ℝ] E) (y : E) :
    y ∈ intrinsicInterior ℝ (A '' {p | Legal k (k / (Fintype.card S : ℝ)) p}) ↔
      ∃ q : Finset S → ℝ, Legal k (k / (Fintype.card S : ℝ)) q ∧
      (∀ X : Finset S, X.card = k → 0 < q X) ∧ A q = y := by
  let K := {X : Finset S | X.card = k}
  let p : Finset S → ℝ := uniform k
  have hp := uniform_legal hk hn
  have hpos : ∀ X ∈ K, 0 < p X := uniform_positive hk
  have he : A '' {q | Legal k (k / (Fintype.card S : ℝ)) q} = poly (changes S k) p K A := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q,((legal_iff hp q).mp hq).1,((legal_iff hp q).mp hq).2,rfl⟩
    · rintro ⟨q,hq,hq',rfl⟩
      exact ⟨q,(legal_iff hp q).mpr ⟨hq,hq'⟩,rfl⟩
  rw [he,positive_iff _ _ _ _ hpos]
  constructor
  · rintro ⟨q,hq,hq',e⟩
    exact ⟨q,(legal_iff hp q).mpr ⟨hq,fun i hi => (hq' i hi).le⟩,hq',e⟩
  · rintro ⟨q,hq,hq',e⟩
    exact ⟨q,((legal_iff hp q).mp hq).1,hq',e⟩

variable {d n : ℕ} {J : Type*} [Fintype J]

/-- The displacement coordinates can be indexed by any list of representatives. -/
def coordinate (φ : ℝ) (h : Disp d) (X : Finset (Site d n)) : ℝ :=
  (∑ x : Site d n, ∑ y : Site d n,
    if diff x y = h then occ x X * occ y X - φ^2 else 0) / (n:ℝ)^d

def boxMap (d n : ℕ) (φ : ℝ) (rep : J → Disp d) : (Finset (Site d n) → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun p j := avg p (coordinate φ (rep j))
  map_add' p q := by ext j; simp [avg,add_mul,sum_add_distrib]
  map_smul' t p := by ext j; simp [avg,mul_sum,mul_assoc]

omit [Fintype J] in
theorem coordinate_formula {k : ℕ} {φ : ℝ} (rep : J → Disp d) {p : Finset (Site d n) → ℝ}
    (hp : Legal k φ p) (j : J) :
    boxMap d n φ rep p j = (∑ x : Site d n, ∑ y : Site d n,
      if diff x y = rep j then avg p (fun X => occ x X * occ y X) - φ^2 else 0) / (n:ℝ)^d := by
  change avg p (coordinate φ (rep j)) = _
  have hm : ∑ X, p X = 1 := by simpa [avg] using hp.2.2.1
  unfold avg coordinate
  simp_rw [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : diff x y = rep j
  · simp only [if_pos h,mul_sub,sum_sub_distrib,← sum_mul,hm,one_mul]
  · simp [h]

theorem box_interior {k : ℕ} (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (rep : J → Disp d) (y : J → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ rep '' {p | Legal k φ p}) ↔
      ∃ q : Finset (Site d n) → ℝ, Legal k φ q ∧
        (∀ X : Finset (Site d n), X.card = k → 0 < q X) ∧ boxMap d n φ rep q = y := by
  intro φ
  have hcard : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  have h := legal_image_interior (S:=Site d n) (k:=k) (by omega) (by omega) (boxMap d n φ rep) y
  rw [hcard,Nat.cast_pow] at h
  exact h

#print axioms coordinate_formula
#print axioms box_interior

#print axioms legal_iff
#print axioms legal_image_interior
end Paper1.Boxes
end
