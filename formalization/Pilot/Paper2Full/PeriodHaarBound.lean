import Pilot.Paper2Full.PeriodHaarObservable
import Pilot.Paper2Full.PeriodCountTest

/-!
# Second moments under random orientation

All rotated observation windows are covered by one larger fixed window.
The original process therefore supplies an integrable count bound on the
product space without any moment hypothesis on a rotated sample.
-/

open Set Matrix MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d Ω : Type} [Fintype d] [DecidableEq d]

theorem rotated_window (d : Type) [Fintype d] [DecidableEq d] (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Q : Orientation d, ∀ y ∈ window d r, Q.valᵀ *ᵥ y ∈ window d R := by
  letI := compact_orientations d
  let F (p : Orientation d × (d → ℝ)) := p.1.valᵀ *ᵥ p.2
  have hf : Continuous F :=
    (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec continuous_snd
  have hk := ((isCompact_univ (X := Orientation d)).prod (compact_window (d := d) r)).image hf
  obtain ⟨M,hM⟩ := hk.isBounded.exists_norm_le
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro Q y hy i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (F (Q,y)) i).trans ((hM (F (Q,y))
    ⟨(Q,y),⟨mem_univ _,hy⟩,rfl⟩).trans (le_max_right _ _))

theorem oriented_count_bound (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite) (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Orientation d × Ω,
      massAt (orientedSet X) (orientedSet_finite X hx) r z ≤ massAt X hx R z.2 := by
  classical
  obtain ⟨R,hR,hw⟩ := rotated_window d r
  refine ⟨R,hR,?_⟩
  intro z
  let S := (hx z.2 _ (compact_window R)).toFinset
  have h : (orientedSet_finite X hx z _ (compact_window r)).toFinset ⊆
      S.image (fun x => z.1.val *ᵥ x) := by
    intro y hy
    have ht := (orientedSet_finite X hx z _ (compact_window r)).mem_toFinset.mp hy
    refine Finset.mem_image.mpr ⟨z.1.valᵀ *ᵥ y,
      (hx z.2 _ (compact_window R)).mem_toFinset.mpr ⟨ht.1,hw z.1 y ht.2⟩,?_⟩
    change z.1.val *ᵥ (z.1.valᵀ *ᵥ y) = y
    rw [mulVec_mulVec,mul_eq_one_comm.mp z.1.property,one_mulVec]
  unfold massAt
  exact Nat.cast_le.mpr ((Finset.card_le_card h).trans Finset.card_image_le)

variable [MeasurableSpace Ω] [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)]
  {ν : Measure (Orientation d)} {μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [BorelSpace (Orientation d)] in
theorem oriented_count_second (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (r : ℝ) (hm : Measurable (massAt (orientedSet X) (orientedSet_finite X hx) r)) :
    Integrable (fun z => massAt (orientedSet X) (orientedSet_finite X hx) r z ^ 2) (ν.prod μ) := by
  obtain ⟨R,hR,h⟩ := oriented_count_bound X hx r
  have hp : MeasurePreserving Prod.snd (ν.prod μ) μ := by
    refine ⟨measurable_snd,?_⟩
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    rw [show (Prod.snd : Orientation d × Ω → Ω) ⁻¹' s = univ ×ˢ s by ext; simp]
    rw [Measure.prod_prod,measure_univ,one_mul]
  have hi' := (hp.integrable_comp (hi R hR).aestronglyMeasurable).mpr (hi R hR)
  apply hi'.mono' (hm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by unfold massAt; positivity) (h z) 2

#print axioms rotated_window
#print axioms oriented_count_bound
#print axioms oriented_count_second

end Paper2.Period
