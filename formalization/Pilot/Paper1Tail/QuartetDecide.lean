import Pilot.Paper1Tail.QuartetBudget
import Pilot.Paper1Tail.QuartetSelect
import Pilot.Paper1Tail.QuartetDecay

/-! For every input, the observation window fixes the complete list of chosen
requests touching its centre. No regularity of the completion is required. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.QuartetMesh Paper1Tail.Pairing Paper1Tail.Reserve
noncomputable section
namespace Paper1Tail.Request
set_option maxHeartbeats 1000000
variable {K d : ℕ} {L A : ℝ} {e : Grid d} {P : Grid d → ℝ} {x : Grid d} {ω ω' : Fields d}

def agrees (x : Grid d) (n : ℕ) (ω ω' : Fields d) : Prop :=
  ∀ y, ‖y-x‖ ≤ (n:ℝ) → ω.1.1 y = ω'.1.1 y ∧ ω.1.2 y = ω'.1.2 y ∧ ω.2 y = ω'.2 y

theorem agrees_symm {n : ℕ} (h : agrees x n ω ω') : agrees x n ω' ω := by
  intro y hy
  obtain ⟨a,b,c⟩ := h y hy
  exact ⟨a.symm,b.symm,c.symm⟩

theorem chosen_scale (hd : 0 < d) (hl : 0 < L) {t : Ticket d} (hx : x ∈ footprint t)
    (ht : ω ∈ chosen K A L e P t) : 8 * size L t.2.1 + 3 ≤ (reach hd K (ω.1.2 x):ℝ) := by
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (keep_info ht).2.2
  exact role_scale hd (by unfold size; positivity) (prescribed_at hc.1 hx)

theorem chosen_transfer (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {t : Ticket d} (hx : x ∈ footprint t)
    (hw : agrees x (reach hd K (ω.1.2 x)) ω ω') (ht : ω ∈ chosen K A L e P t) :
    ω' ∈ chosen K A L e P t := by
  have hl' : 0 < L := by linarith
  have hs : 0 < size L t.2.1 := by unfold size; positivity
  have hn := chosen_scale hd hl' hx ht
  have hf := (chosen_bounds hl he hp ht).2
  have hc := hf x hx
  have hi (a) (ha : a ∈ footprint t) : ‖a-x‖ < 4 * size L t.2.1 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub a t.1 x,norm_sub_rev t.1 x,hf a ha]
  have hr (a) (ha : a ∈ footprint t) : ω'.1.1 ∈ reserved a := by
    apply (start_local (ω:=seed ω.1.1) (ω':=seed ω'.1.1) (x:=a) (r:=3) ?_).mp
      (chosen_reserved ht a ha)
    intro u hu
    have hu' : ‖u-a‖ ≤ (3:ℝ) := by simpa using box_length (window_mem.mp hu)
    have hb : ‖u-x‖ ≤ (reach hd K (ω.1.2 x):ℝ) := by
      linarith [hi a ha,norm_sub_le_norm_sub_add_norm_sub u a x]
    exact congrArg Prod.fst (hw u hb).1
  obtain ⟨c,hc'⟩ := Set.mem_iUnion.mp (keep_info ht).2.2
  have hm : ω'.1.2 ∈ eligible K t.1 (footprint t) (assign t) (size L t.2.1) := by
    refine Set.mem_iUnion.mpr ⟨c,?_,?_⟩
    · exact (prescribed_reads _ _ _ _ ω.1.2 ω'.1.2 (fun a ha => (hw a (by linarith [hi a ha])).2.1)).mp hc'.1
    · refine (clear_reads (mesh t.1 (6 * size L t.2.1) \ footprint t) c _ ω.1.2 ω'.1.2 ?_).mp hc'.2
      intro y hy
      have hb := (in_mesh _ _ (by positivity : 0 ≤ 6 * size L t.2.1)).mp (mem_sdiff.mp hy).1
      exact (hw y (by linarith [norm_sub_le_norm_sub_add_norm_sub y t.1 x,norm_sub_rev t.1 x])).2.1
  refine ⟨⟨Set.mem_iInter₂.mpr hr,hm⟩,?_⟩
  have hu := (hw t.1 (by rw [norm_sub_rev]; linarith)).2.2
  change ω'.2 t.1 ∈ Set.Ico _ _
  rw [← hu]
  exact ht.2

theorem all_decided (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hw : agrees x (reach hd K (ω.1.2 x)) ω ω') :
    reach hd K (ω.1.2 x) = reach hd K (ω'.1.2 x) ∧
    (∀ t : Ticket d, x ∈ footprint t → (ω ∈ chosen K A L e P t ↔ ω' ∈ chosen K A L e P t)) ∧
    (ω ∈ usedAt K A L e P x ↔ ω' ∈ usedAt K A L e P x) := by
  have hr := congrArg (reach hd K) (hw x (by simp)).2.1
  have hw' := agrees_symm hw
  rw [hr] at hw'
  have hh (t : Ticket d) (hx : x ∈ footprint t) : ω ∈ chosen K A L e P t ↔ ω' ∈ chosen K A L e P t :=
    ⟨chosen_transfer hd hl he hp hx hw,chosen_transfer hd hl he hp hx hw'⟩
  refine ⟨hr,hh,?_,?_⟩
  · rintro ⟨t,hx,ht⟩
    exact ⟨t,hx,(hh t hx).mp ht⟩
  · rintro ⟨t,hx,ht⟩
    exact ⟨t,hx,(hh t hx).mpr ht⟩

#print axioms agrees_symm
#print axioms chosen_scale
#print axioms chosen_transfer
#print axioms all_decided
end Paper1Tail.Request
end
