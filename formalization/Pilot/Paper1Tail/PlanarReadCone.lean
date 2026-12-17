import Pilot.Paper1Tail.PlanarReadSource
import Pilot.Paper1Tail.PlanarCountLocal

/-! A single window at grade g contains every predecessor of the four
slots, the full table at each encountered source, all three recipients,
and the lower-level area and parent queries of these nodes. -/
open Finset Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
set_option maxHeartbeats 2600000

def enlargement (J : ℝ) := 3*(200*J+4)+16

variable {A B J : ℝ} {g : ℕ} {r r' : Priorities} {w w' : Marks} {v v' : Aux}
  (hB : 100 ≤ B) (hJ : 0 < J) (hA : enlargement J ≤ A)
include hB hJ hA

theorem window_room : (3*(200*J+4)+1)*(B*100^g) + 10*(B*100^(g+2)) ≤ A*(B*100^(g+2)) := by
  have hb : 0 < B := by linarith
  have hh := mul_le_mul_of_nonneg_right (show 3*(200*J+4)+1+10 ≤ A by unfold enlargement at hA; linarith)
    (show 0 ≤ B*100^(g+2) by positivity)
  have ht := mul_le_mul_of_nonneg_left (radius_mono (by omega : g ≤ g+2) hB)
    (show 0 ≤ 3*(200*J+4)+1 by positivity)
  linarith

theorem source_room {x : Site} (hd : dist (point x) 0 ≤ (2*(200*J+4)+1)*(B*100^g)) :
    dist (point x) 0 + 10*(B*100^(g+2)) ≤ A*(B*100^(g+2)) ∧
    ∀ j ≤ g, dist (point x) 0 + span B J j + 10*(B*100^(g+2)) ≤ A*(B*100^(g+2)) := by
  have hb : 0 < B := by linarith
  have hh := window_room (g:=g) hB hJ hA
  constructor
  · linarith [show 0 ≤ (200*J+4)*(B*100^g) by positivity]
  · intro j hj
    unfold span
    linarith [mul_le_mul_of_nonneg_left (radius_mono hj hB) (show 0 ≤ 200*J+4 by positivity)]

variable (he : ∀ i ≤ g+2+1, ∀ y, dist (point y) 0 ≤ A*(B*100^(g+2)) →
      (mesh point B r i y ↔ mesh point B r' i y))
  (hu : ∀ c j y, dist (point y) 0 ≤ A*(B*100^(g+2)) → w.1 (c,j,y) = w'.1 (c,j,y))
  (hw : ∀ c y, dist (point y) 0 ≤ A*(B*100^(g+2)) → w.2 (c,y) = w'.2 (c,y))
  (hv : ∀ n : Post, dist (point n.2) 0 ≤ A*(B*100^(g+2)) → v.1 n = v'.1 n ∧ v.2 n = v'.2 n)
  (hc : completed B r w.1)
include he hu hw hv hc

theorem count_cone (k : ℕ) (ε φ Λ : ℝ) {a : Site} (ha : dist (point a) 0 ≤ B*100^g)
    (hj : ∀ i ∈ Field.fiber a, L B r w i ≤ g) :
    total B J ε φ Λ r w k v a = total B J ε φ Λ r' w' k v' a := by
  have hb : 0 < B := by linarith
  have hs : 0 ≤ B*100^(g+2) := by positivity
  have hD : 0 ≤ 200*J+4 := by positivity
  have hh : 0 ≤ (200*J+4)*(B*100^g) := by positivity
  unfold total
  refine Field.count_local hD hb.le (layered B J r w hc) (predecessor_distance B J r w hc) k ha hj ?_
  intro n hn hd
  have h₀ := source_room (x:=n.2) (g:=g) hB hJ hA (by linarith)
  have h₁ : L B r w n + 2 ≤ g+2 := by omega
  have h₂ := L_local (w:=w) (w':=w') (n:=n) hB he hu hc h₁ h₀.1
  refine ⟨h₂,?_,?_,V_local (w:=w) (w':=w') (n:=n) hB he hu hw hc h₁ h₀.1
    (h₀.2 _ hn) ε Λ,(hv n (by linarith [h₀.1])).2,?_⟩
  · rw [P,P,← h₂]
    exact incoming_local hB he hu (by omega) (fun i hi => h₀.2 i (by omega))
  · rw [baseLoad,baseLoad,mass,mass,sites_local hB he (Nat.zero_le _) (c:=n.2) (by linarith [h₀.1])]
  · intro m hm
    have h₃ := layered B J r w hc n m hm
    have h₄ : L B r w m ≤ g := by omega
    have h₅ : dist (point m.2) (point n.2) ≤ (200*J+4)*(B*100^g) :=
      (predecessor_distance B J r w hc n m hm).trans
        (mul_le_mul_of_nonneg_left (radius_mono h₄ hB) hD)
    have h₆ := source_room (x:=m.2) (g:=g) hB hJ hA
      (by linarith [dist_triangle (point m.2) (point n.2) 0])
    exact beta_local (w:=w) (w':=w') (n:=m) (v:=v.1) (v':=v'.1) hB he hu hw hc (by omega)
      h₆.1 (h₆.2 _ h₄) (hv m (by linarith [h₆.1])).1 ε n

#print axioms window_room
#print axioms source_room
#print axioms count_cone
end Paper1Tail.Planar.Lattice.Algorithm
end
