import Pilot.Paper2Full.RareClusterApprox
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Group.Arithmetic

/-! An invariant event of a stationary random measure has a representative
measurable from the outside of each bounded window. This works without
any mixing, simplicity, or moment assumption on the random measure. -/
open MeasureTheory Set Filter Metric Paper2.Rare.Cox
open scoped Classical ENNReal symmDiff
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 650000

theorem exterior_of_approx {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] (X : Ω → Y) (A : Set Ω)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Set Y, MeasurableSet S ∧ P.real (A ∆ (X ⁻¹' S)) < ε) :
    ∃ S : Set Y, MeasurableSet S ∧ A =ᵐ[P] X ⁻¹' S := by
  obtain ⟨δ,hd,hs⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose S hm he using fun n => h _ (show (0 : ℝ) < (δ n : ℝ) from hd n)
  let D := fun n => A ∆ (X ⁻¹' S n)
  have hb : ∀ n, P (D n) ≤ (δ n : ℝ≥0∞) := by
    intro n
    rw [← ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.coe_ne_top,ENNReal.coe_toReal]
    exact (he n).le
  have ht : (∑' n, P (D n)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum hb).trans hs.le)
  refine ⟨⋃ n : ℕ, ⋂ k ≥ n, S k,MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hm k,?_⟩
  filter_upwards [ae_eventually_not_mem ht] with ω hω
  obtain ⟨n,hn⟩ := eventually_atTop.1 hω
  have hi (k : ℕ) (hk : n ≤ k) : ω ∈ A ↔ X ω ∈ S k := by
    have h' := hn k hk
    simp only [D,mem_symmDiff,mem_preimage] at h'
    tauto
  apply propext
  change ω ∈ A ↔ X ω ∈ ⋃ n : ℕ, ⋂ k ≥ n, S k
  simp only [mem_iUnion,mem_iInter]
  exact ⟨fun ha => ⟨n,fun k hk => (hi k hk).mp ha⟩, fun ⟨m,hm'⟩ =>
    (hi _ (le_max_left n m)).mpr (hm' _ (le_max_right n m))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem invariant_exterior {P : Measure (Measure E)} [IsFiniteMeasure P]
    (hp : ∀ w : E, P.map (fun ξ => ξ.map (fun z => w+z)) = P)
    {A : Set (Measure E)} (ha : MeasurableSet A)
    (hi : ∀ w : E, (fun ξ : Measure E => ξ.map (fun z => w+z)) ⁻¹' A =ᵐ[P] A)
    {s : Set E} (hs : Bornology.IsBounded s) :
    ∃ S : Set (Measure E), MeasurableSet S ∧ A =ᵐ[P] {ξ | ξ.restrict sᶜ ∈ S} := by
  let B (n : ℕ) := closedBall (0 : E) (n : ℝ)
  have hm : ∀ n, MeasurableSet (B n) := fun _ => isClosed_closedBall.measurableSet
  have hb : Monotone B := fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have hu : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.mpr ⟨n,mem_closedBall.mpr hn.le⟩
  obtain ⟨R,hR⟩ := hs.subset_closedBall (0 : E)
  apply exterior_of_approx (fun ξ : Measure E => ξ.restrict sᶜ) A
  intro ε hε
  obtain ⟨W,⟨n,S,hS,rfl⟩,he⟩ := window_approx P hm hb hu ha ε hε
  obtain ⟨w,hw⟩ := NormedSpace.exists_lt_norm ℝ E (n + R)
  let f := fun z : E => w+z
  let T := fun ξ : Measure E => ξ.map f
  have hf : Measurable f := measurable_const.add measurable_id
  have hT : Measurable T := Measure.measurable_map _ hf
  have hd : f ⁻¹' B n ⊆ sᶜ := by
    intro y hy hys
    have h1 : ‖w+y‖ ≤ (n:ℝ) := by simpa [mem_closedBall,dist_zero_right] using
      (show w+y ∈ closedBall (0:E) (n:ℝ) from hy)
    have h2 : ‖y‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hR hys
    have h3 := norm_sub_le (w+y) y
    rw [add_sub_cancel_right] at h3
    exact (not_le_of_gt hw) (h3.trans (add_le_add h1 h2))
  let D := (fun ξ : Measure E => ξ.restrict (B n)) ⁻¹' S
  have hD : MeasurableSet D := window_map (hm n) hS
  refine ⟨T ⁻¹' D,hT hD,?_⟩
  have heq : (fun ξ : Measure E => ξ.restrict sᶜ) ⁻¹' (T ⁻¹' D) = T ⁻¹' D := by
    ext ξ
    change ((ξ.restrict sᶜ).map f).restrict (B n) ∈ S ↔ (ξ.map f).restrict (B n) ∈ S
    rw [Measure.restrict_map hf (hm n),Measure.restrict_restrict_of_subset hd,
      Measure.restrict_map hf (hm n)]
  have heq' : P (A ∆ (T ⁻¹' D)) = P (A ∆ D) := by
    calc
      _ = P ((T ⁻¹' A) ∆ (T ⁻¹' D)) :=
        measure_congr (ae_eq_set_symmDiff (hi w).symm Filter.EventuallyEq.rfl)
      _ = P (A ∆ D) := by
        rw [← preimage_symmDiff,← Measure.map_apply hT (ha.symmDiff hD),show P.map T = P from hp w]
  rw [heq,Measure.real,heq']
  exact he

#print axioms exterior_of_approx
#print axioms invariant_exterior
end Paper2.Selection
end
