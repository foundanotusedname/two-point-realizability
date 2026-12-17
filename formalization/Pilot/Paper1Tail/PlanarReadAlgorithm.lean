import Pilot.Paper1Tail.PlanarReadLocal
import Pilot.Paper1Tail.PlanarReadCone

/-! The actual finite coding radius governs the count, center and set of
sites simultaneously. The alternative input is completely arbitrary. -/
open MeasureTheory Paper1Full.Resampling Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 2600000

def inputMatch (N : ℕ) (r : Priorities) (w : Marks) (v : Aux)
    (r' : Priorities) (w' : Marks) (v' : Aux) := ∀ x ∈ box 2 N,
  (∀ j, r j x = r' j x) ∧ (∀ c j, w.1 (c,j,x) = w'.1 (c,j,x)) ∧
  (∀ c, w.2 (c,x) = w'.2 (c,x)) ∧ (∀ c, v.1 (c,x) = v'.1 (c,x)) ∧ (∀ c, v.2 (c,x) = v'.2 (c,x))

variable {A B J : ℝ} {r r' : Priorities} {w w' : Marks} {v v' : Aux}
  (hB : 100 ≤ B) (hJ : 0 < J) (hA : enlargement J ≤ A)
  (hr : regular B r) (hg : readGood A B (r,w.1))
  (hm : inputMatch (readBound A B (r,w.1)) r w v r' w' v')

include hJ hA in
theorem enlargement_min : 16 ≤ A := by unfold enlargement at hA; linarith

include hm in
theorem inputMatch_agrees : agrees (readBound A B (r,w.1)) (r,w.1) (r',w'.1) :=
  fun x hx => ⟨(hm x hx).1,(hm x hx).2.1⟩

include hB hJ hA hr hg hm

theorem total_fixed (k : ℕ) (ε φ Λ : ℝ) : let a := ancestor B r 1 0
    total B J ε φ Λ r w k v a = total B J ε φ Λ r' w' k v' a := by
  intro a
  let z : ReadInput := (r,w.1)
  let g := limitLevel B z
  have ha : dist (point a) 0 ≤ B*100^g := by
    have hp := (up_spec hr (j:=0) (x:=0) True.intro).2.1
    rw [point_zero,dist_comm] at hp
    exact hp.trans (radius_mono (Nat.zero_le g) hB)
  have hj (i : Post) (hi : i ∈ Field.fiber a) : L B r w i ≤ g := by
    have hs : ancestor B r 1 i.2 = ancestor B r 1 0 := by
      rw [Field.fiber_mem.mp hi]
      exact bottom_self hr (⟨a,ancestor_mem hr 1 0⟩ : Bottom B r)
    exact (common_level (u:=w.1) hs i.1).trans_le (limitLevel_ge B z i.1)
  have hb (x : Site) (hx : dist (point x) 0 ≤ A*(B*100^(g+2))) : x ∈ box 2 (readBound A B z) :=
    budget_box (z:=z) le_rfl (hx.trans (region_inner point A B (g+2) (by linarith) r))
  have he := inputMatch_agrees hm
  exact count_cone (r:=r) (r':=r') (w:=w) (w':=w') (v:=v) (v':=v') (g:=g)
    hB hJ hA (budget_fixed hB hg he le_rfl).2 (pool_fixed hB he le_rfl)
    (fun c x hx => (hm x (hb x hx)).2.2.1 c)
    (fun n hn => ⟨(hm _ (hb _ hn)).2.2.2.1 n.1,(hm _ (hb _ hn)).2.2.2.2 n.1⟩)
    hg.1 k ε φ Λ ha hj

theorem fixed (k : ℕ) (ε φ Λ : ℝ) : let a := ancestor B r 1 0
    a ∈ box 2 (readBound A B (r,w.1)) ∧ readBound A B (r,w.1) = readBound A B (r',w'.1) ∧
    a = ancestor B r' 1 0 ∧ sites B r 0 a = sites B r' 0 a ∧
    total B J ε φ Λ r w k v a = total B J ε φ Λ r' w' k v' a := by
  have ha := enlargement_min hJ hA
  have he := inputMatch_agrees hm
  obtain ⟨hs,ho,hc⟩ := origin_sites_fixed ha hB hg he
  exact ⟨hs,readBound_fixed ha hB hg he,ho,hc,total_fixed hB hJ hA hr hg hm k ε φ Λ⟩

#print axioms enlargement_min
#print axioms inputMatch_agrees
#print axioms total_fixed
#print axioms fixed
end Paper1Tail.Planar.Lattice.Algorithm
end
