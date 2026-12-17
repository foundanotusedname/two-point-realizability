import Pilot.Paper1Boxes.CellBalance

/-! Transfer lattice sites, with all choices made in coordinates relative to
one source. The new cells have cardinality divisible by q. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.Transfer
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Balance
set_option maxHeartbeats 1500000
variable {d q r s : ℕ} {w : Tape d} {f : Flow d q} {b c x : Grid d}

def nbr (r : ℕ) (w : Tape d) (b : Grid d) := (nearby r w b).erase b

theorem nbr_spec (hc : c ∈ nbr r w b) :
    c ≠ b ∧ c-b ∈ square d (2*r+1) ∧ centers (square d r) w c := by
  obtain ⟨hne,hh⟩ := mem_erase.mp hc
  obtain ⟨ht,hc⟩ := mem_filter.mp hh
  exact ⟨hne,(ball_iff _ _ _).mp ht,hc⟩

theorem nbr_reverse (hb : centers (square d r) w b) (hc : c ∈ nbr r w b) : b ∈ nbr r w c := by
  obtain ⟨hne,hh,_⟩ := nbr_spec hc
  exact mem_erase.mpr ⟨Ne.symm hne,mem_filter.mpr ⟨(ball_iff _ _ _).mpr
    (by simpa using square_neg hh),hb⟩⟩

def relSet (b : Grid d) (A : Finset (Grid d)) := A.image (·-b)

theorem relSet_mem {A : Finset (Grid d)} : x-b ∈ relSet b A ↔ x ∈ A := by simp [relSet]

theorem relSet_card (b : Grid d) (A : Finset (Grid d)) : (relSet b A).card = A.card :=
  card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)

def dispatch (r : ℕ) (w : Tape d) (f : Flow d q) (b : Grid d) :=
  let N := relSet b (nbr r w b)
  table N (relSet b (cell r w b)) (fun z => if z ∈ N then amount r w f b (b+z) else 0)

def sent (r : ℕ) (w : Tape d) (f : Flow d q) (b c : Grid d) :=
  (dispatch r w f b (c-b)).image (b+·)

theorem sent_mem : x ∈ sent r w f b c ↔ x-b ∈ dispatch r w f b (c-b) := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa using hz
  · exact fun hx => mem_image.mpr ⟨_,hx,by abel⟩

theorem sent_spec [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (hb : centers (square d (4*s)) w b) (f : Flow d q) :
    Assigned (nbr (4*s) w b) (cell (4*s) w b) (amount (4*s) w f b) (sent (4*s) w f b) := by
  let N := relSet b (nbr (4*s) w b)
  let m := fun z => if z ∈ N then amount (4*s) w f b (b+z) else 0
  have hn : N.card ≤ 15 := by unfold N; rw [relSet_card]; exact neighbor_bound hd hb
  have ht : 16*q ≤ (relSet b (cell (4*s) w b)).card := by
    rw [relSet_card]; exact capacity hd hs hb
  have hm (z) (hz : z ∈ N) : m z < q := by
    rw [show m z = amount (4*s) w f b (b+z) by simp [m,hz]]
    exact ZMod.val_lt _
  have hp : Assigned N (relSet b (cell (4*s) w b)) m (dispatch (4*s) w f b) := table_spec hn ht hm
  constructor
  · intro c hc
    have hcn : c-b ∈ N := relSet_mem.mpr hc
    obtain ⟨hsub,hcard⟩ := hp.1 _ hcn
    refine ⟨fun x hx => relSet_mem.mp (hsub (sent_mem.mp hx)),?_⟩
    rw [sent,card_image_of_injective _ (fun _ _ he => add_left_cancel he),hcard]
    simp [m,hcn]
  · intro c hc t ht hne
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (hp.2 (c-b) (relSet_mem.mpr hc) (t-b) (relSet_mem.mpr ht)
      (fun he => hne (sub_left_inj.mp he))) (sent_mem.mp hx) (sent_mem.mp hy)

def regroup (r : ℕ) (w : Tape d) (f : Flow d q) (b : Grid d) :=
  (cell r w b \ (nbr r w b).biUnion (sent r w f b)) ∪
    (nbr r w b).biUnion (fun c => sent r w f c b)

theorem regroup_dvd [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (h : ∀ x, (options (4*s) w x).Nonempty) (hf : unitDivergence f)
    (hb : centers (square d (4*s)) w b) : q ∣ (regroup (4*s) w f b).card := by
  have hin (c) (hc : c ∈ nbr (4*s) w b) :=
    (sent_spec hd hs (nbr_spec hc).2.2 f).1 b (nbr_reverse hb hc)
  unfold regroup
  refine reassigned_dvd (sent_spec hd hs hb f) (u:=fun c => amount (4*s) w f c b)
    (J:=fun c => sent (4*s) w f c b) ?_ ?_ (amount_balance h hf b)
  · intro c hc
    exact ⟨(hin c hc).2,Disjoint.mono_right (hin c hc).1 (cell_disjoint h (Ne.symm (nbr_spec hc).1))⟩
  · intro c hc t ht hne
    exact Disjoint.mono (hin c hc).1 (hin t ht).1 (cell_disjoint h hne)

#print axioms nbr
#print axioms nbr_spec
#print axioms nbr_reverse
#print axioms relSet
#print axioms relSet_mem
#print axioms relSet_card
#print axioms dispatch
#print axioms sent
#print axioms sent_mem
#print axioms sent_spec
#print axioms regroup
#print axioms regroup_dvd
end Paper1.Boxes.Balance
end
