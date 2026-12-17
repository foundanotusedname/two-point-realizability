import Pilot.Paper2Full.RareSmall
import Pilot.Paper2Full.CoxCost
import Pilot.Paper2Full.SpecificPositive

/-! Specific entropy in the positive-spectrum obstruction, part 3.
The set includes all stationary realizations and permits infinite entropy. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
open Cox
set_option maxHeartbeats 1100000
variable {d : ℕ} {ρ α : ℝ} {k : Space d → ℝ}

def entropyValues (ρ : ℝ) (g : Space d → ℝ) : Set ℝ≥0∞ :=
  {s | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Measure (Space d)),
    IsProbabilityMeasure P ∧ IsPair P Z ρ g ∧
    Tendsto (ratio P Z (law d) (draw (fun _ => ρ))) atTop (𝓝 s)}

theorem specific_infimum (hd : 0 < d) (hr : 0 < ρ) (ha : 0 < α)
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ u, 0 ≤ k u)
    (hm : (∫ u, k u) = 1) :
    let S := entropyValues ρ (fun x => 1+α*targetKernel k x)
    IsGLB S 0 ∧ 0 ∉ S ∧ ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, s < ENNReal.ofReal ε := by
  intro S
  have happ : ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, s < ENNReal.ofReal ε := by
    intro ε he
    obtain ⟨Ω,M,P,L,hp,hl,hpos,hpair,hi,hb⟩ := small_field hd hr ha hs hc hn hm (half_pos he)
    letI : MeasurableSpace Ω := M
    letI : IsProbabilityMeasure P := hp
    have hu := cox_specific_le hd hr hl hpos hi hb
    exact ⟨_,⟨Ω × Noise d,inferInstance,P.prod (law d),_,inferInstance,hpair,
      specific_entropy hd hpair⟩,lt_of_le_of_lt hu ((ENNReal.ofReal_lt_ofReal_iff he).mpr
        (half_lt_self he))⟩
  refine ⟨⟨fun _ _ => zero_le _,?_⟩,?_,happ⟩
  · intro b hb
    by_contra! h
    obtain ⟨r,_,hr0,hrb⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨s,hs',hsr⟩ := happ r (ENNReal.ofReal_pos.mp hr0)
    exact (not_lt_of_ge (hb hs')) (hsr.trans hrb)
  · rintro ⟨Ω,M,P,Z,hp,hpair,ht⟩
    letI : MeasurableSpace Ω := M
    letI : IsProbabilityMeasure P := hp
    obtain ⟨s,hpos,_,hlim⟩ := specific_positive hd hr ha hs hc hm hpair
    exact hpos.ne' (tendsto_nhds_unique hlim ht)

#print axioms entropyValues
#print axioms specific_infimum
end Paper2.Rare
end
