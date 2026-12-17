import Pilot.Paper2Full.RareClusterApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-window independence implies mixing for all measurable events of
the random measure. The order is any finite cardinality. -/
open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal Classical Topology symmDiff
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 380000
variable {Ω E ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem event_bound (P : Measure Ω) [IsProbabilityMeasure P] (A C : Set Ω) :
    |P.real A - P.real C| ≤ P.real (A ∆ C) := by
  have hsub : A ⊆ C ∪ (A ∆ C) := by
    intro x; simp only [mem_union,mem_symmDiff]; tauto
  have hsub' : C ⊆ A ∪ (A ∆ C) := by
    intro x; simp only [mem_union,mem_symmDiff]; tauto
  have h : P.real A ≤ P.real C + P.real (A ∆ C) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h' : P.real C ≤ P.real A + P.real (A ∆ C) :=
    (measureReal_mono hsub').trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem joint_bound (P : Measure Ω) [IsProbabilityMeasure P] [Fintype ι] (A C : ι → Set Ω) :
    |P.real (⋂ i, A i) - P.real (⋂ i, C i)| ≤ ∑ i, P.real (A i ∆ C i) := by
  have hsub : (⋂ i, A i) ∆ (⋂ i, C i) ⊆ ⋃ i, A i ∆ C i := by
    intro x hx
    simp only [mem_symmDiff,mem_iInter] at hx
    rcases hx with ⟨ha,hc⟩ | ⟨hc,ha⟩
    · obtain ⟨i,hi⟩ := not_forall.mp hc
      exact mem_iUnion.mpr ⟨i,mem_symmDiff.mpr (Or.inl ⟨ha i,hi⟩)⟩
    · obtain ⟨i,hi⟩ := not_forall.mp ha
      exact mem_iUnion.mpr ⟨i,mem_symmDiff.mpr (Or.inr ⟨hc i,hi⟩)⟩
  exact (event_bound P _ _).trans ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _))

theorem product_bound (P : Measure Ω) [IsProbabilityMeasure P] (A C : ι → Set Ω) (s : Finset ι) :
    |(∏ i ∈ s, P.real (A i)) - ∏ i ∈ s, P.real (C i)| ≤ ∑ i ∈ s, P.real (A i ∆ C i) := by
  have hp (S : Set Ω) : P.real S ≤ 1 := by
    simpa using measureReal_mono (μ:=P) (subset_univ S)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    let a := ∏ j ∈ s, P.real (A j)
    let c := ∏ j ∈ s, P.real (C j)
    have ha : 0 ≤ a := Finset.prod_nonneg fun _ _ => measureReal_nonneg
    have h1 : a ≤ 1 := Finset.prod_le_one (fun _ _ => measureReal_nonneg) (fun _ _ => hp _)
    change |P.real (A i) * a - P.real (C i) * c| ≤ _
    rw [show P.real (A i) * a - P.real (C i) * c =
        (P.real (A i)-P.real (C i))*a + P.real (C i)*(a-c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ P.real (C i) from measureReal_nonneg)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h1).trans (event_bound P _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) (hp _)).trans ih)

variable [Fintype ι] {B : ℕ → Set E} {μ : Measure (Measure E)} [IsProbabilityMeasure μ]

theorem mixing_from_local (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (hu : (⋃ i, B i) = univ) (Y : ℕ → ι → Ω → Measure E)
    (hY : ∀ n i S, MeasurableSet S → P.real (Y n i ⁻¹' S) = μ.real S)
    (hloc : ∀ W : ι → Set (Measure E), (∀ i, W i ∈ windowEvents B) →
      ∀ᶠ n in atTop, P.real (⋂ i, Y n i ⁻¹' W i) = ∏ i, μ.real (W i))
    (A : ι → Set (Measure E)) (ha : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun n => P.real (⋂ i, Y n i ⁻¹' A i)) atTop (𝓝 (∏ i, μ.real (A i))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let m : ℝ := Fintype.card ι
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  let δ := ε / (2*m+1)
  have hd : 0 < δ := div_pos hε (by linarith)
  have hδ : δ * (2*m+1) = ε := div_mul_cancel₀ _ (by linarith)
  choose W hw hnear using fun i => window_approx μ hm hb hu (ha i) δ hd
  have hs (i : ι) : MeasurableSet (W i) := by
    obtain ⟨j,S,hS,he⟩ := hw i
    rw [he]
    exact window_map (hm j) hS
  have hsum : ∑ i, μ.real (A i ∆ W i) ≤ m * δ := by
    calc
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum (fun i _ => (hnear i).le)
      _ = _ := by simp [m]
  filter_upwards [hloc W hw] with n hn
  have hri (i : ι) : P.real ((Y n i ⁻¹' A i) ∆ (Y n i ⁻¹' W i)) = μ.real (A i ∆ W i) :=
    hY n i _ ((ha i).symmDiff (hs i))
  have h1 := joint_bound P (fun i => Y n i ⁻¹' A i) (fun i => Y n i ⁻¹' W i)
  simp only [hri] at h1
  have h2 := product_bound μ A W Finset.univ
  rw [Real.dist_eq]
  refine (abs_sub_le _ (P.real (⋂ i, Y n i ⁻¹' W i)) _).trans_lt ?_
  rw [hn,abs_sub_comm (∏ i, μ.real (W i))]
  rw [hn] at h1
  linarith

#print axioms event_bound
#print axioms joint_bound
#print axioms product_bound
#print axioms mixing_from_local
end Paper2.Rare.Cox
end
