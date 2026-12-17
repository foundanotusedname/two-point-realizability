import Pilot.Paper1Tail.QuartetSwitchForce
import Pilot.Paper1Tail.QuartetBaseLaw

/-! A simultaneous two-edge event of strictly positive probability in the
actual infinite law, for every separation avoiding 0 and ±e. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Tail.Pairing
open Paper1Tail.Pivotal (scale)
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 2000000

def firstPair (D : Finset (Grid d)) (i : Fin d) (h x : Grid d) :=
  {ω : Sample d | nextMate D ω 0 x = x+unitVec i ∧ nextMate D ω 0 (x+h) = x+h+unitVec i}

theorem first_positive (D : Finset (Grid d)) (i : Fin d) (h : Grid d)
    (h₀ : h ≠ 0) (h₁ : h ≠ unitVec i) (h₂ : h ≠ -unitVec i) :
    0 < (law d).real (firstPair D i h 0) := by
  simp only [firstPair,zero_add]
  obtain ⟨a,b,hab,ha,hc,hb,hd,hf,hg,hk,hl⟩ := separate i h h₀ h₁ h₂
  let B : Finset (Grid d) := {a,b}
  let S₁ := checkSites i D 0 ∪ checkSites i D (unitVec i)
  let S₂ := checkSites i D h ∪ checkSites i D (h+unitVec i)
  let p : Grid d → Pick d (scale 0) := fun z =>
    if z = a then (⟨0-a,ha⟩,⟨unitVec i-a,hc⟩) else (⟨h-b,hb⟩,⟨h+unitVec i-b,hd⟩)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  refine (cylinder_pos i B (S₁ ∪ S₂) p).trans_le (measure_mono ?_)
  intro ω hw
  constructor
  · refine forced_edge (a:=a) hw (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left) (unit_ne i).symm ha hc (by simp [B]) ?_ (if_pos rfl)
    intro z hz hz'
    rcases mem_insert.mp hz with he|he
    · exact he
    · rw [mem_singleton.mp he] at hz'
      exact False.elim (hz'.elim hf hg)
  · have hn : h ≠ h+unitVec i := fun he => unit_ne i (add_left_cancel (he.symm.trans (add_zero h).symm))
    refine forced_edge (a:=b) hw (subset_union_left.trans subset_union_right)
      (subset_union_right.trans subset_union_right) hn hb hd (by simp [B]) ?_ (if_neg hab.symm)
    intro z hz hz'
    rcases mem_insert.mp hz with he|he
    · rw [he] at hz'
      exact False.elim (hz'.elim hk hl)
    · exact mem_singleton.mp he

theorem pair_positive (D : Finset (Grid d)) (i : Fin d) (h : Grid d)
    (h₀ : h ≠ 0) (h₁ : h ≠ unitVec i) (h₂ : h ≠ -unitVec i) :
    0 < (law d).real (edge D 0 (unitVec i) ∩ edge D h (h+unitVec i)) := by
  refine (first_positive D i h h₀ h₁ h₂).trans_le (measureReal_mono ?_)
  intro ω hw
  simp only [firstPair,Set.mem_setOf_eq,zero_add] at hw
  have hn : h ≠ h+unitVec i := fun he => unit_ne i (add_left_cancel (he.symm.trans (add_zero h).symm))
  exact ⟨⟨(unit_ne i).symm,0,hw.1⟩,⟨hn,0,hw.2⟩⟩

theorem edge_positive (D : Finset (Grid d)) (i : Fin d) :
    0 < (law d).real (edge D 0 (unitVec i)) := by
  let h := unitVec i + unitVec i
  have h₀ : h ≠ 0 := by intro he; have := congrFun he i; norm_num [h,unitVec] at this
  have h₁ : h ≠ unitVec i := by intro he; have := congrFun he i; norm_num [h,unitVec] at this
  have h₂ : h ≠ -unitVec i := by intro he; have := congrFun he i; norm_num [h,unitVec] at this
  exact (pair_positive D i h h₀ h₁ h₂).trans_le (measureReal_mono Set.inter_subset_left)

theorem unit_rates (D : Finset (Grid d)) (i : Fin d) :
    0 < baseRate D (unitVec i) ∧ 0 < baseRate D (-unitVec i) := by
  rw [baseRate_even]
  exact ⟨div_pos (edge_positive D i) (by norm_num),div_pos (edge_positive D i) (by norm_num)⟩

#print axioms firstPair
#print axioms first_positive
#print axioms pair_positive
#print axioms edge_positive
#print axioms unit_rates
end Paper1Tail.QuartetSwitch
end
