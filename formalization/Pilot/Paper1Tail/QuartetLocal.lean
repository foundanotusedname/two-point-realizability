import Pilot.Paper1Tail.QuartetActive

/-! A fixed finite read radius works on all input configurations at every finite stage. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} {D : Finset (Grid d)} (hD : D ⊆ box d 1)
include hD

theorem free_local (ω ω' : Sample d) (x : Grid d)
    (h : ∀ u ∈ box d 4, ω (x+u) = ω' (x+u)) : free D ω x ↔ free D ω' x := by
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  apply not_congr
  apply start_local
  intro y hy
  have hb : y-x ∈ box d 4 := by
    rw [window_mem,box_mem] at hy
    apply (box_mem _).mpr
    intro i
    have hu' := (box_mem _).mp (hD hu) i
    have hi := hy i
    simp only [Pi.sub_apply] at hi ⊢
    omega
  have he := h _ hb
  rw [add_sub_cancel] at he
  rw [seed,seed,he]

theorem active_local (ω ω' : Sample d) (k : ℕ) (x : Grid d)
    (h : ∀ u ∈ box d (4*2^k), ω (x+u) = ω' (x+u)) : active D ω k x = active D ω' k x := by
  induction k generalizing x with
  | zero =>
    have he := free_local hD ω ω' x (by simpa using h)
    apply Bool.eq_iff_iff.mpr
    rw [active_zero,active_zero,he]
  | succ k ih =>
    have ha : 2*scale k ≤ 4*2^(k+1) := by unfold scale; omega
    have hb : scale k ≤ 4*2^(k+1) := by omega
    have hc : scale k + 4*2^k ≤ 4*2^(k+1) := by unfold scale; rw [pow_succ]; omega
    have hx := ih x (fun u hu => h _ (box_mono (by omega : 4*2^k ≤ 4*2^(k+1)) hu))
    have hm : nextMate D ω k x = nextMate D ω' k x := by
      apply mate_local
      · intro u hu
        rw [ranking,ranking,h _ (box_mono ha hu)]
      · intro u hu
        apply ih
        intro v hv
        rw [add_assoc]
        exact h _ (box_mono hc (Paper1Full.TorusCoupling.box_add hu hv))
      · intro u hu
        rw [nominees,nominees,h _ (box_mono hb hu)]
    unfold nextMate at hm
    simp only [active,hx,hm]

theorem nextMate_local (ω ω' : Sample d) (k : ℕ) (x : Grid d)
    (h : ∀ u ∈ box d (4*scale k), ω (x+u) = ω' (x+u)) : nextMate D ω k x = nextMate D ω' k x := by
  apply mate_local
  · intro u hu
    rw [ranking,ranking,h _ (box_mono (by omega : 2*scale k ≤ 4*scale k) hu)]
  · intro u hu
    apply active_local hD
    intro v hv
    rw [add_assoc]
    have hc : scale k + 4*2^k ≤ 4*scale k := by unfold scale; rw [pow_succ]; omega
    exact h _ (box_mono hc (Paper1Full.TorusCoupling.box_add hu hv))
  · intro u hu
    rw [nominees,nominees,h _ (box_mono (by omega : scale k ≤ 4*scale k) hu)]

#print axioms free_local
#print axioms active_local
#print axioms nextMate_local
end Paper1Tail.Pairing
end
