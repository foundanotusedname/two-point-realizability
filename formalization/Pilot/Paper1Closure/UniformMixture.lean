import Pilot.Paper1Closure.InsideRow
import Pilot.Paper1Closure.CountWeights
import Pilot.Paper1Boxes.Filling

/-! The true covariance of uniform filling with a random feasible count.
No positivity of the individual probabilities or assumption of strictly
interior counts is needed for the factorial moment identity. -/
open Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups MeasureTheory
noncomputable section
namespace Paper1.Closure.Flow
variable {N b d : ℕ} {φ : ℝ} {p : Fin (N+1) → ℝ}

def pairMoment (N : ℕ) (k : Fin (N+1)) (i j : Fin N) :=
  avg (Paper1.Boxes.uniform k.val) (fun X => occ i X * occ j X)

theorem conditional_one (hn : 2 ≤ N) (k : Fin (N+1)) (i : Fin N) :
    pairMoment N k i i = (k.val:ℝ)/N := by
  have he : (fun X => occ i X * occ i X) = occ i := by
    funext X
    unfold occ
    split <;> norm_num
  rw [pairMoment,he]
  exact (uniform_group (k:=k.val) (by omega) hn).1.2.2.2 i

theorem factorial_pair (hn : 2 ≤ N) (k : Fin (N+1)) {i j : Fin N} (h : i ≠ j) :
    (N:ℝ) * ((N:ℝ)-1) * pairMoment N k i j = (k.val:ℝ) * (k.val-1:ℝ) := by
  have he := (uniform_group (k:=k.val) (by omega) hn).2 i j
  rw [if_neg h] at he
  have h1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h0 := zero_lt_one.trans h1
  have h2 := sub_pos.mpr h1
  rw [pairMoment,eq_add_of_sub_eq he]
  field_simp
  ring

theorem mixed_one (hn : 2 ≤ N) (hm : weighted p (fun _ => 1) = 1)
    (h0 : weighted p (fun k => (k.val:ℝ) - φ*N) = 0) (i : Fin N) :
    weighted p (fun k => pairMoment N k i i) = φ := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ = weighted p (fun k => 1/(N:ℝ) * ((k.val:ℝ)-φ*N) + φ*1) := by
      apply sum_congr rfl
      intro k _
      dsimp only
      rw [conditional_one hn]
      field_simp
    _ = _ := by rw [weighted_add,weighted_scale,weighted_scale,h0,hm];ring

theorem mixed_pair (hn : 2 ≤ N) (hm : weighted p (fun _ => 1) = 1)
    (h0 : weighted p (fun k => (k.val:ℝ) - φ*N) = 0)
    (h2 : weighted p (fun k => ((k.val:ℝ) - φ*N)^2) = (b:ℝ)/12) (i j : Fin N) :
    weighted p (fun k => pairMoment N k i j) - φ^2 =
      if i = j then φ*(1-φ) else offDiag φ N b := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,mixed_one hn hm h0]
    ring
  rw [if_neg he,offDiag]
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hh := mul_pos (zero_lt_one.trans hn') (sub_pos.mpr hn')
  have hc : (N:ℝ)*((N:ℝ)-1)*weighted p (fun k => pairMoment N k i j) =
      weighted p (fun k => ((k.val:ℝ) - φ*N)^2 + (2*φ*N-1)*((k.val:ℝ)-φ*N) +
        (φ*N*(φ*N-1))*1) := by
    rw [← weighted_scale]
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [factorial_pair hn k he]
    ring
  rw [weighted_add,weighted_add,weighted_scale,weighted_scale,h0,hm,h2] at hc
  apply (eq_div_iff hh.ne').mpr
  linarith

theorem masked_same (hd : 2 ≤ d) (φ : ℝ) (A : Finset (Grid d)) (hn : 2 ≤ A.card)
    (hb : (boundarySize (axis d 0) (axis d 1) A:ℝ) ≤ min φ (1-φ)*A.card) :
    let u := axis d 0
    let v := axis d 1
    ∀ᵐ w ∂Paper1.Boxes.Arrow.law d,
    let f := fun U => fluxCount u v φ A (masked u v φ w U)
    let p := countWeight A.card f
    ∀ i j : Fin A.card, weighted p (fun k => pairMoment A.card k i j) - φ^2 =
      if i = j then φ*(1-φ) else offDiag φ A.card (boundarySize u v A) := by
  intro u v
  filter_upwards [count_law hd φ A hb] with w hw
  obtain ⟨_,hm,_,h0,h2⟩ := hw
  exact mixed_pair hn hm h0 h2

#print axioms pairMoment
#print axioms conditional_one
#print axioms factorial_pair
#print axioms mixed_one
#print axioms mixed_pair
#print axioms masked_same
end Paper1.Closure.Flow
end
