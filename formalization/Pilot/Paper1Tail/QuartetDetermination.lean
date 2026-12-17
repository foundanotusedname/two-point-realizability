import Pilot.Paper1Tail.QuartetTicketAt
import Pilot.Paper1Tail.QuartetDecide
import Pilot.Paper1Tail.QuartetWindow

/-! Reading the site mark and its finite neighbourhood fixes the incident
ticket, its representative and the radius, even for exceptional completions. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.QuartetMesh Paper1Tail.Pairing Paper1Tail.Reserve
noncomputable section
namespace Paper1Tail.Request
set_option maxHeartbeats 1200000
variable {K d : ℕ} {L A : ℝ} {e : Grid d} {P : Grid d → ℝ} {x : Grid d} {ω ω' : Fields d}

theorem ticket_fixed (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hw : agrees x (reach hd K (ω.1.2 x)) ω ω') :
    ticketAt K A L e P ω x = ticketAt K A L e P ω' x := by
  obtain ⟨_,hh,hu⟩ := all_decided (A:=A) hd hl he hp hw
  cases ht : ticketAt K A L e P ω x with
  | none => exact (ticket_none.mpr (mt hu.mpr (ticket_none.mp ht))).symm
  | some t =>
    obtain ⟨hx,ht'⟩ := (ticket_some hd hl he hp t).mp ht
    exact ((ticket_some hd hl he hp t).mpr ⟨hx,(hh t hx).mp ht'⟩).symm

theorem reach_fixed (hd : 0 < d) (hw : agrees x (reach hd K (ω.1.2 x)) ω ω') :
    reach hd K (ω.1.2 x) = reach hd K (ω'.1.2 x) ∧ (ω.1.1 ∈ reserved x ↔ ω'.1.1 ∈ reserved x) := by
  refine ⟨congrArg (reach hd K) (hw x (by simp)).2.1,start_local ?_⟩
  intro u hu
  have h : ‖u-x‖ ≤ (3:ℝ) := by simpa using box_length (window_mem.mp hu)
  exact congrArg Prod.fst (hw u (h.trans (by unfold reach; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (depth hd K (ω.1.2 x))]))).1

theorem within_scan (hd : 0 < d) {v : Bool × Bool → Grid d} (hv : ∀ p, ‖v p-x‖ ≤ 1)
    (hw : agrees x (scan hd K v ω) ω ω') (p : Bool × Bool) :
    agrees (v p) (reach hd K (ω.1.2 (v p))) ω ω' := by
  intro y hy
  have hc : (reach hd K (ω.1.2 (v p)):ℝ) + 1 ≤ (scan hd K v ω : ℝ) := by
    exact_mod_cast scan_covers hd K v ω p
  exact hw y ((norm_sub_le_norm_sub_add_norm_sub y (v p) x).trans ((add_le_add hy (hv p)).trans hc))

theorem scan_fixed (hd : 0 < d) {v : Bool × Bool → Grid d} (hv : ∀ p, ‖v p-x‖ ≤ 1)
    (hw : agrees x (scan hd K v ω) ω ω') : scan hd K v ω = scan hd K v ω' := by
  have h : (fun p => reach hd K (ω.1.2 (v p))) = (fun p => reach hd K (ω'.1.2 (v p))) :=
    funext fun p => (reach_fixed hd (within_scan hd hv hw p)).1
  unfold scan
  rw [h]

#print axioms ticket_fixed
#print axioms reach_fixed
#print axioms within_scan
#print axioms scan_fixed
end Paper1Tail.Request
end
