import Pilot.Paper1Boxes.CellRegroup
import Pilot.Paper1Boxes.ShellCoding

/-! A site has precisely one destination. Its destination is visible in the
square of radius 3r+1 about the site, even if the site was transferred. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.Greedy
  Paper1.Boxes.Transfer Paper1.Boxes.ShellGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Balance
set_option maxHeartbeats 1500000
variable {d q r s : ℕ} {w : Tape d} {f : Flow d q} {b c x : Grid d}

def claims (r : ℕ) (w : Tape d) (f : Flow d q) (x b : Grid d) :=
  centers (square d r) w b ∧ x ∈ regroup r w f b

theorem claims_iff [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (h : ∀ x, (options (4*s) w x).Nonempty) (x b : Grid d) (f : Flow d q) :
    claims (4*s) w f x b ↔
      (owner (4*s) w x = b ∧ x ∉ (nbr (4*s) w (owner (4*s) w x)).biUnion
        (sent (4*s) w f (owner (4*s) w x))) ∨
      (b ∈ nbr (4*s) w (owner (4*s) w x) ∧ x ∈ sent (4*s) w f (owner (4*s) w x) b) := by
  constructor
  · intro hh
    rcases mem_union.mp hh.2 with ha | ha
    · obtain ⟨hx,hn⟩ := mem_sdiff.mp ha
      have he := (cell_iff h _ _).mp hx
      exact Or.inl ⟨he,by rw [he]; exact hn⟩
    · obtain ⟨c,hc,hx⟩ := mem_biUnion.mp ha
      have hn := nbr_reverse hh.1 hc
      have he := (cell_iff h _ _).mp (((sent_spec hd hs (nbr_spec hc).2.2 f).1 b hn).1 hx)
      rw [he]
      exact Or.inr ⟨hn,hx⟩
  · have ho := (owner_member (h x)).1
    rintro (⟨rfl,hn⟩|⟨hb,hx⟩)
    · exact ⟨ho,mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨(cell_iff h _ _).mpr rfl,hn⟩))⟩
    · exact ⟨(nbr_spec hb).2.2,mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨_,nbr_reverse ho hb,hx⟩))⟩

theorem unique_claim [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (h : ∀ x, (options (4*s) w x).Nonempty) (x : Grid d) (f : Flow d q) :
    ∃! b, claims (4*s) w f x b := by
  let a := owner (4*s) w x
  by_cases hh : x ∈ (nbr (4*s) w a).biUnion (sent (4*s) w f a)
  · obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hh
    refine ⟨b,(claims_iff hd hs h x b f).mpr (Or.inr ⟨hb,hx⟩),?_⟩
    intro c hc
    rcases (claims_iff hd hs h x c f).mp hc with ht | ht
    · exact False.elim (ht.2 hh)
    · by_contra hne
      exact disjoint_left.mp ((sent_spec hd hs (owner_member (h x)).1 f).2 c ht.1 b hb hne) ht.2 hx
  · refine ⟨a,(claims_iff hd hs h x a f).mpr (Or.inl ⟨rfl,hh⟩),?_⟩
    intro c hc
    rcases (claims_iff hd hs h x c f).mp hc with ht | ht
    · exact ht.1.symm
    · exact False.elim (hh (mem_biUnion.mpr ⟨c,ht.1,ht.2⟩))

theorem claim_dist [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (h : ∀ x, (options (4*s) w x).Nonempty) (hh : claims (4*s) w f x b) :
    b-x ∈ square d (3*(4*s)+1) := by
  have ho := (owner_member (h x)).2
  have hb : b-owner (4*s) w x ∈ square d (2*(4*s)+1) := by
    rcases (claims_iff hd hs h x b f).mp hh with ht | ht
    · rw [ht.1, sub_self]; exact square_zero _ _
    · exact (nbr_spec ht.1).2.1
  rw [square_mem] at ho hb ⊢
  constructor
  · intro i
    have h1 := ho.1 i
    have h2 := hb.1 i
    simp only [Pi.sub_apply] at h1 h2 ⊢
    omega
  · intro i hi
    have h1 := ho.2 i hi
    have h2 := hb.2 i hi
    simp only [Pi.sub_apply] at h1 h2 ⊢
    omega

def target (r : ℕ) (w : Tape d) (f : Flow d q) (x : Grid d) :=
  x + nearest ((square d (3*r+1)).filter fun z => claims r w f x (x+z))

theorem target_iff [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (h : ∀ x, (options (4*s) w x).Nonempty) (f : Flow d q) (x b : Grid d) :
    target (4*s) w f x = b ↔ claims (4*s) w f x b := by
  obtain ⟨c,hc,hu⟩ := unique_claim hd hs h x f
  have ha : ((square d (3*(4*s)+1)).filter fun z => claims (4*s) w f x (x+z)).Nonempty :=
    ⟨c-x,mem_filter.mpr ⟨claim_dist hd hs h hc,by simpa using hc⟩⟩
  have ht : target (4*s) w f x = c := hu _ (mem_filter.mp (nearest_spec ha).1).2
  rw [ht]
  exact ⟨fun he => he ▸ hc,fun hb => (hu b hb).symm⟩

def chunks (q : ℕ) (A : Finset (Grid d)) : Groups d :=
  if h : Grouped q (fun _ _ => True) A then h.choose else fun _ => ∅

theorem chunks_spec (hq : 0 < q) {A : Finset (Grid d)} (ha : q ∣ A.card) (hx : x ∈ A) :
    x ∈ chunks q A x ∧ chunks q A x ⊆ A ∧ (chunks q A x).card = q ∧
    ∀ y ∈ chunks q A x, chunks q A y = chunks q A x := by
  have hg : Grouped q (fun _ _ => True) A := grouped_of_dvd hq ha (fun _ _ _ _ => trivial)
  rw [chunks,dif_pos hg]
  obtain ⟨h1,h2,h3,h4⟩ := hg.choose_spec x hx
  exact ⟨h1,h2,h3,fun y hy => (h4 y hy).1⟩

def old (r : ℕ) (w : Tape d) (f : Flow d q) (x : Grid d) :=
  let b := target r w f x
  let A := relSet b (regroup r w f b)
  (chunks q A (x-b)).image (fun z => z-(x-b))

theorem abs_old (r : ℕ) (w : Tape d) (f : Flow d q) (x b : Grid d)
    (hb : target r w f x = b) :
    absGroup (old r w f) x = (chunks q (relSet b (regroup r w f b)) (x-b)).image (b+·) := by
  simp only [absGroup,old,hb,image_image,Function.comp_def]
  apply image_congr
  intro z _
  abel

theorem old_full [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s)
    (h : ∀ x, (options (4*s) w x).Nonempty) (hf : unitDivergence f) :
    FullGroups q (6*(4*s)+2) (absGroup (old (4*s) w f)) := by
  intro x
  let b := target (4*s) w f x
  have hc := (target_iff hd hs h f x b).mp rfl
  let A := relSet b (regroup (4*s) w f b)
  have ha : q ∣ A.card := by unfold A; rw [relSet_card]; exact regroup_dvd hd hs h hf hc.1
  obtain ⟨hx,hsu,hn,he⟩ := chunks_spec (NeZero.pos q) ha (relSet_mem.mpr hc.2)
  rw [abs_old _ _ _ x b rfl]
  refine ⟨mem_image.mpr ⟨_,hx,by abel⟩,?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he)]
    exact hn
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hy : b+z ∈ regroup (4*s) w f b := (relSet_mem (b:=b) (x:=b+z)).mp (by rw [add_sub_cancel_left]; exact hsu hz)
    have hcy : claims (4*s) w f (b+z) b := ⟨hc.1,hy⟩
    constructor
    · rw [abs_old _ _ _ _ b ((target_iff hd hs h f _ b).mpr hcy),add_sub_cancel_left]
      exact congrArg (fun C : Finset (Grid d) => C.image (b+·)) (he z hz)
    · have h1 := claim_dist hd hs h hc
      have h2 := claim_dist hd hs h hcy
      rw [square_mem] at h1 h2
      rw [box_mem]
      intro i
      have ha1 := h1.1 i
      have ha2 := h2.1 i
      simp only [Pi.sub_apply,Pi.add_apply] at ha1 ha2 ⊢
      omega

#print axioms claims
#print axioms claims_iff
#print axioms unique_claim
#print axioms claim_dist
#print axioms target
#print axioms target_iff
#print axioms chunks
#print axioms chunks_spec
#print axioms old
#print axioms abs_old
#print axioms old_full
end Paper1.Boxes.Balance
end
