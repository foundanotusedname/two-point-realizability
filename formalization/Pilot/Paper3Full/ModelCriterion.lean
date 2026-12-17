import Pilot.Paper3Full.Construction
import Pilot.Paper3Full.ModelEarly
import Pilot.Paper3Full.ModelSuffices
import Pilot.Paper3Full.OptimizedExpansion

/-! The strength set of the time-independent blocking class is exactly the
image of all pairs passing the countably many mass tests. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked Paper3.BallSlice
open Paper3.Construction Paper3.ModelOptimum Paper3.ModelDominated
noncomputable section
namespace Paper3.ModelCriterion
set_option maxHeartbeats 900000
variable {d : ℕ} {η H r : ℝ}

/-- The restriction is on the generating rules. No radial or fixed point
condition on the kernel occurs in this definition. Values of p on negative
times are immaterial since the time measure is restricted to [0,∞). -/
def attainable (d : ℕ) : Set ℝ := {η | ∃ (ρ : ℝ) (p : ℝ → ℝ) (b : Space d → ℝ),
  Measurable p ∧ (∀ t, p t ∈ Icc (0:ℝ) 1) ∧ Measurable b ∧ Integrable b ∧
  (∀ x, b x ∈ Icc (0:ℝ) 1) ∧ (∀ x, b (-x) = b x) ∧
  IsStep (sampleLaw (intensity d)) (output p b) ρ ∧ η = ρ*V d}

def U (d : ℕ) := sSup (attainable d)

def feasible (d : ℕ) : Set ℝ := {η | ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧
  Passes d H (V d/r) ∧ η = H*r}

theorem subset (d : ℕ) : attainable d ⊆ strengths d := by
  rintro η ⟨ρ,p,b,_,_,_,_,_,_,hs,he⟩
  exact ⟨ρ,⟨Sample (SpaceTime d),inferInstance,sampleLaw (intensity d),sample_prob _,output p b,hs⟩,he⟩

theorem bounded (d : ℕ) : BddAbove (attainable d) := (strengths_bdd d).mono (subset d)

theorem necessity (hd : 0 < d) : attainable d ⊆ feasible d := by
  rintro η ⟨ρ,p,b,hp,bp,hm,hi,hb,he,hs,rfl⟩
  exact ModelEarly.output_passes hd hp bp hm hi hb he hs.positive
    (hs.first (B d) measurableSet_closedBall) (fun w hw => (hs.second w hw).2)

theorem sufficiency (hd : 0 < d) : feasible d ⊆ attainable d := by
  rintro η ⟨H,r,hh,hr,hpass,rfl⟩
  obtain ⟨p,b,hp,bp,hm,hi,hb,_,he,_,h1,h2⟩ :=
    ModelSuffices.exists_step_of_passes d hd hh hr hpass
  exact ⟨H*r/V d,p,b,hp,bp,hm,hi,hb,he,
    of_density hd (div_pos (mul_pos hh.1 hr.1) (V_pos d)) hp bp hm hi hb he h1 h2,
    (div_mul_cancel₀ _ (V_pos d).ne').symm⟩

theorem criterion (hd : 0 < d) : attainable d = feasible d ∧ U d = sSup (feasible d) := by
  have he := Subset.antisymm (necessity hd) (sufficiency hd)
  exact ⟨he,congrArg sSup he⟩

theorem root_mem (hd : 0 < d) (hh : H ∈ Ioc (0:ℝ) 1) : scalar (A d) H ∈ attainable d := by
  have hf := LowerConstants.root_feasible d hd hh
  rw [← A_eq hd] at hf
  obtain ⟨p,b,hp,bp,hm,hi,hb,he,_,hs,_,heq⟩ := construction hd hh hf.1 hf.2
  exact ⟨_,p,b,hp,bp,hm,hi,hb,he,hs,heq.symm⟩

theorem nonempty (hd : 0 < d) : (attainable d).Nonempty :=
  ⟨_,root_mem hd (H:=1) ⟨zero_lt_one,le_rfl⟩⟩

theorem overlap_mem (hd : 0 < d) : A d ∈ Ioo (0:ℝ) 1 := by
  rw [A_eq hd]
  exact LowerConstants.overlap_range d hd

theorem optimum_mem (hd : 0 < d) : P (A d) ∈ attainable d := by
  have ha := overlap_mem hd
  have hmax := max_attained ha.1.le ha.2
  obtain ⟨H,hH,e⟩ := hmax.1
  have hpos : 0 < P (A d) := by
    have hle := hmax.2 ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
    have hp := (LowerConstants.root_feasible d hd (H:=1) ⟨zero_lt_one,le_rfl⟩).1.1
    rw [← A_eq hd] at hp
    exact lt_of_lt_of_le (by simpa [scalar] using hp) hle
  have hh : 0 < H := by
    refine lt_of_le_of_ne hH.1 ?_
    intro he
    rw [← e,← he,scalar,zero_mul] at hpos
    exact hpos.false
  rw [← e]
  exact root_mem hd ⟨hh,hH.2⟩

theorem lower (hd : 0 < d) : P (A d) ≤ U d := le_csSup (bounded d) (optimum_mem hd)

theorem upper (hd : 0 < d) : U d ≤ etaStar d :=
  csSup_le_csSup (strengths_bdd d) (nonempty hd) (subset d)

theorem upper_of_passes (hd : 0 < d) {L : ℝ}
    (h : ∀ H r : ℝ, H ∈ Ioc (0:ℝ) 1 → r ∈ Ioc (0:ℝ) 1 → Passes d H (V d/r) → H*r ≤ L) :
    U d ≤ L := by
  apply csSup_le (nonempty hd)
  intro η hη
  obtain ⟨H,r,hh,hr,hp,rfl⟩ := necessity hd hη
  exact h H r hh hr hp

theorem upper_one (hd : 0 < d) : U d ≤ 1 := by
  apply upper_of_passes hd
  exact fun _ _ hh hr _ => mul_le_one₀ hh.2 hr.1.le hr.2

/-- In the first three dimensions the stated error already covers the
whole remaining interval up to the elementary bound U ≤ 1. -/
theorem small_dim (hd : 0 < d) (hd3 : d ≤ 3) :
    U d ≤ P (A d) + 7*κ^d/(8*(1-A d)) := by
  have hq : FPS.q d ≤ 17/32 := by
    rw [← FPS.q_three]
    interval_cases d
    · exact (FPS.q_succ (d:=1) (by decide)).trans (FPS.q_succ (by decide))
    · exact FPS.q_succ (by decide)
    · exact le_rfl
  have ha := overlap_mem hd
  have hk : 3/4 ≤ κ := by linarith only [kappa_lb]
  have hkl : (3/4:ℝ)^3 ≤ κ^d :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hd3).trans
      (pow_le_pow_left₀ (by norm_num) hk d)
  have he : (1/2:ℝ) ≤ 7*κ^d/(8*(1-A d)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ha.2)),A_eq hd]
    linarith only [hq,hkl]
  have hp := (max_attained ha.1.le ha.2).2 ⟨H₀,H₀_unit,rfl⟩
  have hc : 0 ≤ coeff H₀ := mul_nonneg (mul_nonneg H₀_unit.1 (mean_range H₀_unit).1) (sq_nonneg _)
  have hlo := (scalar_lower ha.1.le ha.2).trans hp
  exact (upper_one hd).trans (by linarith only [he,hlo,narrow.1,mul_nonneg ha.1.le hc])

#print axioms small_dim
#print axioms subset
#print axioms bounded
#print axioms necessity
#print axioms sufficiency
#print axioms criterion
#print axioms root_mem
#print axioms nonempty
#print axioms overlap_mem
#print axioms optimum_mem
#print axioms lower
#print axioms upper
#print axioms upper_of_passes
#print axioms upper_one
end Paper3.ModelCriterion
end
