import Pilot.Paper1Tail.PlanarReadEvent

/-! Readability of the actual radius, the bottom set and the four exit
levels under arbitrary changes outside the certified lattice box. -/
open MeasureTheory Paper1Full.Resampling Paper1Phase.FluxReal Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 2300000

def agrees (n : ℕ) (z z' : ReadInput) := ∀ x ∈ box 2 n,
  (∀ i, z.1 i x = z'.1 i x) ∧ (∀ c j, z.2 (c,j,x) = z'.2 (c,j,x))

def readGood (A B : ℝ) (z : ReadInput) := completed B z.1 z.2 ∧
  ∀ k, ∃ t, succeeds point A B k z.1 t

theorem box_of_floor {x : Site} {s : ℝ} {n : ℕ} (hx : dist (point x) 0 ≤ s) (hn : ⌊s⌋₊ ≤ n) :
    x ∈ box 2 n := by
  apply (box_mem _).mpr
  intro i
  have h : ((x i).natAbs : ℝ) ≤ s := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact (coordinate_le x i).trans hx
  have hh : (x i).natAbs ≤ n := (Nat.le_floor h).trans hn
  omega

variable {A B : ℝ} {z z' : ReadInput} (hA : 16 ≤ A) (hB : 100 ≤ B)
include hA hB in
theorem readGood_ae : ∀ᵐ z ∂readLaw, readGood A B z := by
  have hh : ∀ᵐ z ∂readLaw, ∀ k, ∃ t, succeeds point A B k z.1 t :=
    Measure.quasiMeasurePreserving_fst.ae (attempt_ae point separated (by linarith : 1 ≤ A) hB)
  exact (completed_joint hB).and hh

theorem budget_box {j : ℕ} (hj : j ≤ limitLevel B z) {x : Site}
    (hx : dist (point x) 0 ≤ budget A B j z.1) : x ∈ box 2 (readBound A B z) :=
  box_of_floor hx (scan_ge (budget A B) z.1 hj)

variable (hg : readGood A B z) (hz : agrees (readBound A B z) z z')
include hB hg hz

theorem budget_fixed {j : ℕ} (hj : j ≤ limitLevel B z) :
    budget A B j z.1 = budget A B j z'.1 ∧ (∀ i ≤ j+2+1, ∀ x,
    dist (point x) 0 ≤ A*(B*100^(j+2)) → (mesh point B z.1 i x ↔ mesh point B z'.1 i x)) :=
  region_local point A B (j+2) (by linarith) (hg.2 _) fun i _ x hx =>
    (hz x (budget_box hj hx)).1 i

omit hg in
theorem pool_fixed {j : ℕ} (hj : j ≤ limitLevel B z) (c : Fin 4) (i : ℕ) (x : Site)
    (hx : dist (point x) 0 ≤ A*(B*100^(j+2))) : z.2 (c,i,x) = z'.2 (c,i,x) :=
  (hz x (budget_box hj (hx.trans (region_inner point A B (j+2) (by linarith) z.1)))).2 c i

include hA

theorem origin_level_fixed (c : Fin 4) : level B z.1 z.2 c 0 = level B z'.1 z'.2 c 0 := by
  let j := limitLevel B z
  have hb : 0 < B := by linarith
  have hx : dist (point 0) 0 + 10*(B*100^(j+2)) ≤ A*(B*100^(j+2)) := by
    rw [point_zero,dist_self,zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact level_local hB (budget_fixed hB hg hz le_rfl).2 (pool_fixed hB hz le_rfl) hx c (hg.1 _ c)
    (by have hh := limitLevel_ge B z c; omega)

theorem readBound_fixed : readBound A B z = readBound A B z' := by
  have hj : limitLevel B z = limitLevel B z' :=
    sup_congr rfl fun c _ => origin_level_fixed hA hB hg hz c
  rw [readBound,readBound,← hj]
  exact scan_local _ _ _ _ fun _ hi => (budget_fixed hB hg hz hi).1

theorem origin_sites_fixed : let a := ancestor B z.1 1 0
    a ∈ box 2 (readBound A B z) ∧ a = ancestor B z'.1 1 0 ∧ sites B z.1 0 a = sites B z'.1 0 a := by
  intro a
  have ht : dist (point a) 0 ≤ 2*B := by
    have hh := ancestor_bound z.1 hB 0 0
    rw [point_zero,pow_zero,mul_one,dist_comm] at hh
    exact hh
  have hb : 0 < B := by linarith
  have hh : 16*(B*100^(0+2)) ≤ A*(B*100^(0+2)) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  norm_num at hh
  rw [dist_zero_right] at ht
  have he := (budget_fixed hB hg hz (Nat.zero_le _)).2
  refine ⟨budget_box (Nat.zero_le _) ((show dist (point a) 0 ≤ A*(B*100^(0+2)) by norm_num; linarith).trans
    (region_inner point A B (0+2) (by linarith) z.1)),?_,?_⟩
  · exact ancestor_local hB he (by decide : 1 ≤ 0+2+1) (x:=0) (by rw [point_zero,dist_self]; norm_num; linarith)
  · exact sites_local hB he (by decide : 0 ≤ 0+2) (c:=a) (by norm_num; linarith)

#print axioms box_of_floor
#print axioms readGood_ae
#print axioms budget_box
#print axioms budget_fixed
#print axioms pool_fixed
#print axioms origin_level_fixed
#print axioms readBound_fixed
#print axioms origin_sites_fixed
end Paper1Tail.Planar.Lattice
end
