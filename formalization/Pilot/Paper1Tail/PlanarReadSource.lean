import Pilot.Paper1Tail.PlanarTableLocalWeights
import Pilot.Paper1Tail.PlanarLatticeData

/-! An entire source, including its outgoing barycentric vector, is
stable as soon as its finite table and nearby spots are known. An empty
table selects the zero displacement and stays inside the same window. -/
open Finset Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
set_option maxHeartbeats 2200000

theorem draw_or_default {I : Type} (d : I) (w : I → ℝ) (l : List I) (u : ℝ) :
    drawList d w l u = d ∨ drawList d w l u ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [drawList]
    split
    · exact ih.imp_right (List.mem_cons_of_mem _)
    · exact Or.inr List.mem_cons_self

theorem table_or_default {I : Type} (d : I) (s : Finset I) (w : I → ℝ) (u : ℝ) :
    table d s w u = d ∨ table d s w u ∈ s :=
  (draw_or_default d (fun i => w i / ∑ j ∈ s, w j) s.toList u).imp_right mem_toList.mp

variable {B J R : ℝ} {k : ℕ} {r r' : Priorities} {w w' : Marks} {v v' : Post → ℝ}
  (hB : 100 ≤ B)
  (he : ∀ i ≤ k+1, ∀ y, dist (point y) 0 ≤ R → (mesh point B r i y ↔ mesh point B r' i y))
  (hu : ∀ c j y, dist (point y) 0 ≤ R → w.1 (c,j,y) = w'.1 (c,j,y))
  (hw : ∀ c y, dist (point y) 0 ≤ R → w.2 (c,y) = w'.2 (c,y))
  (hc : completed B r w.1)
  {n : Post} (hj : L B r w n + 2 ≤ k)
  (hx : dist (point n.2) 0 + 10*(B*100^k) ≤ R)
  (hy : dist (point n.2) 0 + span B J (L B r w n) + 10*(B*100^k) ≤ R)
include hB he hu hc hj hx

theorem L_local : L B r w n = L B r' w' n :=
  level_local hB he hu hx _ (hc n.2 n.1) ((Nat.le_succ _).trans hj)

include hy

theorem T_local : T B J r w n = T B J r' w' n := by
  have hl := L_local (w:=w) (w':=w') (n:=n) hB he hu hc hj hx
  rw [T,T,← hl,triples_local hB he hu hj hy]

include hw

theorem W_local (ε : ℝ) {b : Triple} (hb : b ∈ T B J r w n) :
    W B J ε r w n b = W B J ε r' w' n b := by
  have hl := L_local (w:=w) (w':=w') (n:=n) hB he hu hc hj hx
  rw [W,W,← hl]
  exact chargeWeight_local hB he hw ε hj hx hy hb

theorem V_local (ε Λ : ℝ) : V B J ε Λ r w n = V B J ε Λ r' w' n := by
  have ht := T_local (w:=w) (w':=w') (n:=n) hB he hu hc hj hx hy
  rw [V,V,variance,variance,← ht]
  exact congrArg (Λ * ·) (sum_congr rfl fun _ hb => W_local (w:=w) (w':=w') (n:=n) hB he hu hw hc hj hx hy ε hb)

variable (hv : v n = v' n)
include hv

theorem selected_local (ε : ℝ) :
    Planar.select (0:Triple) (T B J r w) (W B J ε r w) v n =
    Planar.select (0:Triple) (T B J r' w') (W B J ε r' w') v' n := by
  have ht := T_local (w:=w) (w':=w') (n:=n) hB he hu hc hj hx hy
  rw [Planar.select,Planar.select,← ht,hv]
  exact table_congr _ _ _ fun _ hb => W_local (w:=w) (w':=w') (n:=n) hB he hu hw hc hj hx hy ε hb

theorem beta_local (ε : ℝ) (m : Post) : beta B J ε r w v n m = beta B J ε r' w' v' n m := by
  let b := Planar.select (0:Triple) (T B J r w) (W B J ε r w) v n
  have hh : b = 0 ∨ b ∈ T B J r w n := table_or_default _ _ _ _
  have hd (t : Fin 3) : dist (point (recipient n b t).2) 0 + 10*(B*100^k) ≤ R := by
    rcases hh with hb|hb
    · simpa only [hb,recipient,Pi.zero_apply,add_zero] using hx
    · have ht : dist (point (recipient n b t).2) (point n.2) ≤ span B J (L B r w n) :=
        triple_distance hb t
      linarith [dist_triangle (point (recipient n b t).2) (point n.2) 0]
  have ha : displacement (X B r w) recipient n b = displacement (X B r' w') recipient n b := by
    funext t
    exact congrArg₂ (· - ·) (spot_local hB he hw _ (hd t)) (spot_local hB he hw _ hx)
  rw [beta,beta,← selected_local (w:=w) (w':=w') (n:=n) hB he hu hw hc hj hx hy hv ε]
  change rates B r w n b m = rates B r' w' n b m
  simp only [rates,arrows,ha]

#print axioms draw_or_default
#print axioms table_or_default
#print axioms L_local
#print axioms T_local
#print axioms W_local
#print axioms V_local
#print axioms selected_local
#print axioms beta_local
end Paper1Tail.Planar.Lattice.Algorithm
end
