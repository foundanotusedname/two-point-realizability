import Pilot.Paper1Phase.RankPhaseSegment

/-! Finite support and exact sign pattern at the obstruction endpoint.
The transverse directions and one diagonal generate the entire group. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 900000
variable {d m n : ℕ} {i j : Fin d} {h : Grid d} {K v t : ℝ}

def steps (C : Grid d → ℝ) := {h | h ≠ 0 ∧ C h ≠ 0}

theorem support_finite (hm : 2 ≤ m) (hn : m ≤ n) (i : Fin d) (K v t : ℝ) :
    (Function.support (segment i m n K v t)).Finite := by
  apply (insert (0:Grid d) (offsets d n)).finite_toSet.subset
  intro h hh
  by_contra hx
  have ho : h ∉ insert (0:Grid d) (offsets d n) := hx
  rw [mem_insert,not_or] at ho
  exact hh (segment_vanish hm hn ho.1 (window_zero (by omega) ho.2) i K v t)

theorem segment_pattern (hm : 2 ≤ m) (hn : m ≤ n) (hk : (m:ℝ)+2 ≤ K) (hv : 0 < v)
    (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (i : Fin d) (h : Grid d) :
    (0 < segment i m n K v t h ↔ 0 < block i m h) ∧
    (segment i m n K v t h < 0 ↔ block i m h = 0 ∧ 0 < window n h) ∧
    (segment i m n K v t h ≠ 0 ↔ 0 < window n h) := by
  by_cases hh : h = 0
  · subst h
    rw [segment_zero i n v t hm hk]
    have ha : axial i 0 := by simp [axial]
    simp [block,ha,window,sideWeight,hv,not_lt.mpr hv.le,hv.ne']
  rcases (block_nonneg i m h).eq_or_lt with hb|hb
  · have he := hb.symm
    rcases (window_bounds n h).1.eq_or_lt with hw|hw
    · rw [segment_vanish hm hn hh hw.symm,he,← hw]
      simp
    · have hneg := segment_negative hm hk hv ⟨ht.1,by linarith [ht.2]⟩ hh he hw
      simp [he,hw,hneg,hneg.ne,not_lt.mpr hneg.le]
  · have hp := segment_positive (n:=n) hm hk hv ht hh hb
    simp [hp,hb,block_window (by omega) hn hb,not_lt.mpr hp.le,hp.ne',hb.ne']

theorem axis_eval (i j : Fin d) : axis d i.val j = if j = i then 1 else 0 := by
  simp [axis,Fin.ext_iff]

theorem span_axes {H : AddSubgroup (Grid d)} (hs : ∀ i : Fin d, axis d i.val ∈ H) : H = ⊤ := by
  apply top_unique
  intro h _
  have he : (∑ i : Fin d, h i • axis d i.val) = h := by
    funext j
    rw [sum_apply,sum_eq_single j]
    · simp [axis_eval]
    · intro i _ hi
      simp [axis_eval,Ne.symm hi]
    · simp
  rw [← he]
  exact H.sum_mem fun i _ => H.zsmul_mem (hs i) _

theorem full_rank {C : Grid d → ℝ} (hij : j ≠ i)
    (ht : ∀ k : Fin d, k ≠ i → C (axis d k.val) < 0)
    (ha : C (axis d i.val + axis d j.val) < 0) : AddSubgroup.closure (steps C) = ⊤ := by
  let H := AddSubgroup.closure (steps C)
  have hs (k : Fin d) (hk : k ≠ i) : axis d k.val ∈ H := by
    apply AddSubgroup.subset_closure
    refine ⟨fun he => ?_,(ht k hk).ne⟩
    have hx := congrFun he k
    simp [axis_eval] at hx
  apply span_axes
  intro k
  by_cases hk : k = i
  · subst k
    have hh : axis d i.val + axis d j.val ∈ H := by
      apply AddSubgroup.subset_closure
      refine ⟨fun he => ?_,ha.ne⟩
      have hx := congrFun he j
      simp [axis_eval,hij] at hx
    simpa only [add_sub_cancel_right] using H.sub_mem hh (hs j hij)
  exact hs k hk

theorem segment_generates (hij : j ≠ i) (hm : 2 ≤ m) (hn : m ≤ n) (hk : (m:ℝ)+2 ≤ K)
    (hv : 0 < v) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    AddSubgroup.closure (steps (segment i m n K v t)) = ⊤ := by
  have neg (x : Grid d) (k : Fin d) (hki : k ≠ i) (hx : x k = 1)
      (hh : ∀ r, x r = 0 ∨ x r = 1) : segment i m n K v t x < 0 := by
    have hx' : x ≠ 0 := fun e => by simp [e] at hx
    have ha : ¬ axial i x := fun h => by simp [h k hki] at hx
    refine segment_negative hm hk hv ht hx' (by simp [block,ha]) ?_
    apply prod_pos
    intro r _
    rw [side_pos_iff (by omega : 0 < n)]
    rcases hh r with h|h <;> rw [h] <;> simp <;> omega
  apply full_rank hij
  · intro k hk'
    apply neg _ k hk' (by simp [axis_eval])
    intro r
    rw [axis_eval]
    split <;> simp
  · apply neg _ j hij (by simp [axis_eval,hij])
    intro r
    simp only [Pi.add_apply,axis_eval]
    by_cases hri : r = i
    · subst r
      simp [Ne.symm hij]
    · by_cases hrj : r = j <;> simp [hri,hrj,hij]

#print axioms support_finite
#print axioms segment_pattern
#print axioms axis_eval
#print axioms span_axes
#print axioms full_rank
#print axioms segment_generates
end Paper1.RankPhase
end
