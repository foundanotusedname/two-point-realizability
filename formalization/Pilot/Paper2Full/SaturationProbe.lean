import Pilot.Paper2Full.SaturationRange
import Pilot.Paper2Full.SaturationOrbit

/-! The capped distance to a configuration is a measurable radius-one local
observation. Its value is one on the empty configuration. -/
open Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1700000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {X Y : Set (Fin d → ℝ)} {p q : Fin d → ℝ} {r : ℝ}

def probe (X : Set (Fin d → ℝ)) (p : Fin d → ℝ) : ℝ :=
  sInf (insert 1 ((dist p) '' X))

theorem probe_lt : probe X p < r ↔ (1 : ℝ) < r ∨ ∃ x ∈ X, dist p x < r := by
  have hb : BddBelow (insert 1 ((dist p) '' X)) := by
    refine ⟨0,?_⟩
    rintro a (rfl | ⟨x,_,rfl⟩)
    · exact zero_le_one
    · exact dist_nonneg
  rw [probe,csInf_lt_iff hb (insert_nonempty _ _)]
  constructor
  · rintro ⟨a,rfl | ⟨x,hx,rfl⟩,ha⟩
    · exact Or.inl ha
    · exact Or.inr ⟨x,hx,ha⟩
  · rintro (ha | ⟨x,hx,ha⟩)
    · exact ⟨1,Or.inl rfl,ha⟩
    · exact ⟨_,Or.inr (mem_image_of_mem _ hx),ha⟩

theorem probe_le : probe X p ≤ 1 := by
  by_contra! h
  exact (lt_irrefl _) (probe_lt.mpr (Or.inl h) : probe X p < probe X p)

theorem probe_le_dist (hx : q ∈ X) : probe X p ≤ dist p q := by
  by_contra! h
  exact (lt_irrefl _) (probe_lt.mpr (Or.inr ⟨q,hx,h⟩) : probe X p < probe X p)

theorem probe_lipschitz (X : Set (Fin d → ℝ)) (p q : Fin d → ℝ) :
    probe X p ≤ dist p q + probe X q := by
  by_contra! h
  rcases probe_lt.mp (show probe X q < probe X p - dist p q by linarith) with ht | ⟨y,hy,ht⟩
  · linarith [probe_le (X:=X) (p:=p),show 0 ≤ dist p q from dist_nonneg]
  · linarith [probe_le_dist (p:=p) hy,dist_triangle p q y]

theorem continuous_probe (X : Set (Fin d → ℝ)) : Continuous (probe X) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have h := probe_lipschitz X q p
  rw [dist_comm q p] at h
  constructor <;> linarith [probe_lipschitz X p q]

theorem probe_view (X : Set (Fin d → ℝ)) (p x : Fin d → ℝ) :
    probe (view X x) p = probe X (x+p) := by
  unfold probe view
  rw [Set.image_image]
  have h : (fun y => dist p (-x+y)) = dist (x+p) := by
    funext y
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  rw [h]

theorem probe_local (h : dist p 0 + 1 ≤ r)
    (he : X ∩ closedBall 0 r = Y ∩ closedBall 0 r) : probe X p = probe Y p := by
  suffices hs : ∀ A B : Set (Fin d → ℝ), A ∩ closedBall 0 r = B ∩ closedBall 0 r →
      probe A p ≤ probe B p from le_antisymm (hs X Y he) (hs Y X he.symm)
  intro A B hab
  by_contra! hlt
  rcases probe_lt.mp hlt with ht | ⟨x,hx,ht⟩
  · exact (not_le.mpr ht) probe_le
  have hxr : x ∈ closedBall 0 r := by
    rw [mem_closedBall]
    linarith [dist_triangle_left x 0 p,dist_comm x p,dist_comm p 0,probe_le (X:=A) (p:=p)]
  have hx' : x ∈ A ∩ closedBall 0 r := hab.symm ▸ (show x ∈ B ∩ closedBall 0 r from ⟨hx,hxr⟩)
  exact (not_le.mpr ht) (probe_le_dist hx'.1)

def measureProbe (p : Fin d → ℝ) (μ : Measure (Fin d → ℝ)) :=
  sInf (insert (1 : ℝ) {t | 0 ≤ t ∧ μ (ball p t) ≠ 0})

theorem measureProbe_lt (μ : Measure (Fin d → ℝ)) :
    measureProbe p μ < r ↔ (1 : ℝ) < r ∨ μ (ball p r) ≠ 0 := by
  have hb : BddBelow (insert (1 : ℝ) {t | 0 ≤ t ∧ μ (ball p t) ≠ 0}) := by
    refine ⟨0,?_⟩
    rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1
  rw [measureProbe,csInf_lt_iff hb (insert_nonempty _ _)]
  constructor
  · rintro ⟨a,rfl | ha,ht⟩
    · exact Or.inl ht
    · exact Or.inr fun hz => ha.2 (measure_mono_null (ball_subset_ball ht.le) hz)
  · rintro (ha | ha)
    · exact ⟨1,Or.inl rfl,ha⟩
    by_contra! h
    apply ha
    apply measure_mono_null (t := ⋃ q : ℚ, if (q : ℝ) < r then ball p (q : ℝ) else ∅)
    · intro y hy
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (mem_ball.mp hy)
      exact mem_iUnion.mpr ⟨q,by rw [if_pos hq']; exact mem_ball.mpr hq⟩
    · apply measure_iUnion_null
      intro q
      split_ifs with hq
      · by_cases hq0 : 0 ≤ (q : ℝ)
        · by_contra hne
          exact (not_le.mpr hq) (h _ (Or.inr ⟨hq0,hne⟩))
        · rw [ball_eq_empty.mpr (not_le.mp hq0).le,measure_empty]
      · exact measure_empty

theorem measureProbe_measurable (p : Fin d → ℝ) : Measurable (measureProbe p) := by
  apply measurable_of_Iio
  intro t
  by_cases ht : 1 < t
  · have he : measureProbe p ⁻¹' Iio t = univ := eq_univ_of_forall fun μ =>
      (measureProbe_lt μ).mpr (Or.inl ht)
    rw [he]
    exact MeasurableSet.univ
  · have he : measureProbe p ⁻¹' Iio t = (fun μ : Measure (Fin d → ℝ) => μ (ball p t)) ⁻¹' {0}ᶜ := by
      ext μ
      simp only [mem_preimage,mem_Iio,measureProbe_lt,ht,false_or,mem_compl_iff,mem_singleton_iff]
    rw [he]
    exact (Measure.measurable_coe (measurableSet_ball)) (measurableSet_singleton 0).compl

theorem measureProbe_count (X : Set (Fin d → ℝ)) (p : Fin d → ℝ) :
    measureProbe p (Measure.count.restrict X) = probe X p := by
  apply eq_of_forall_gt_iff
  intro t
  rw [measureProbe_lt,probe_lt,Measure.restrict_apply measurableSet_ball,
    ne_eq,Measure.count_eq_zero_iff,← ne_eq,← Set.nonempty_iff_ne_empty]
  apply or_congr_right
  constructor
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x,hx',by rw [dist_comm]; exact mem_ball.mp hx⟩
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x,mem_ball.mpr (by rw [dist_comm]; exact hx'),hx⟩

theorem probe_sample {Ω : Type} [MeasurableSpace Ω] {X : Ω → Set (Fin d → ℝ)}
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω))) (p : Fin d → ℝ) :
    Measurable (fun ω => probe (X ω) p) := by
  have h : Measurable (fun ω => measureProbe p (Measure.count.restrict (X ω))) :=
    (measureProbe_measurable p).comp hZ
  simp only [measureProbe_count] at h
  exact h

theorem probe_pair {Ω : Type} [MeasurableSpace Ω] {X : Ω → Set (Fin d → ℝ)}
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω))) :
    Measurable (fun z : (Fin d → ℝ) × Ω => probe (X z.2) z.1) := by
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (y : Fin d → ℝ) (ω : Ω) => probe (X ω) y)
    (fun ω => continuous_probe (X ω)) (probe_sample hZ)

theorem probe_joint {Ω : Type} [MeasurableSpace Ω] {X : Ω → Set (Fin d → ℝ)}
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω))) (p : Fin d → ℝ) :
    Measurable (Function.uncurry fun ω x => probe (view (X ω) x) p) := by
  let t := fun z : Ω × (Fin d → ℝ) => (z.2 + p,z.1)
  have ht : Measurable t := (measurable_snd.add measurable_const).prodMk measurable_fst
  have he : (Function.uncurry fun ω x => probe (view (X ω) x) p) =
      (fun z : (Fin d → ℝ) × Ω => probe (X z.2) z.1) ∘ t := by
    funext z
    exact probe_view (X z.1) p z.2
  rw [he]
  exact (probe_pair hZ).comp ht

#print axioms probe_sample
#print axioms probe_pair
#print axioms probe_lt
#print axioms probe_le
#print axioms probe_le_dist
#print axioms probe_lipschitz
#print axioms continuous_probe
#print axioms probe_view
#print axioms probe_local
#print axioms measureProbe_lt
#print axioms measureProbe_measurable
#print axioms measureProbe_count
#print axioms probe_joint
end Paper2.Saturation
end
