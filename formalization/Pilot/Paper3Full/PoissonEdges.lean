import Pilot.Paper3Full.PoissonDiffuse

/-! Independent directed marks for the inserted proposals of Paper 3, Section 3.
An edge blocks when its uniform is below its threshold. The diagonal is
available for an independent pass test. All arguments condition on the
proposals, so the thresholds in the product formulas are deterministic. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper3.PoissonEdges
open Paper3.PoissonDiffuse
attribute [local instance] uniform_prob

abbrev law (ι : Type*) : Measure (ι → ℝ) := Measure.infinitePi (fun _ : ι => uniform)
variable {ι κ : Type*}

theorem law_prob (ι : Type*) : IsProbabilityMeasure (law ι) := inferInstance

theorem marginal (i : ι) : (law ι).map (fun ω => ω i) = volume.restrict (Set.Ico 0 1) :=
  PoissonDiffuse.marginal (fun _ => uniform) i

theorem independent (ι : Type*) :
    iIndepFun (fun i : ι => fun ω : ι → ℝ => ω i) (law ι) :=
  PoissonDiffuse.independent (fun _ => uniform)

/-- Changing the enumeration or retaining an injective subfamily preserves the law. -/
theorem reindex (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun ω : ι → ℝ => fun k => ω (f k)) (law ι) (law κ) := by
  have hm : Measurable (fun ω : ι → ℝ => fun k => ω (f k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (f k)
  refine ⟨hm, Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet ht)]
  have he : (fun ω : ι → ℝ => fun k => ω (f k)) ⁻¹' Set.pi (s : Set κ) t =
      ⋂ i ∈ s, (fun ω : ι → ℝ => ω (f i)) ⁻¹' t i := by
    ext ω
    simp [Set.mem_pi]
  have h := iIndepFun_iff_measure_inter_preimage_eq_mul.mp ((independent ι).precomp hf) s ht
  rw [he]
  refine h.trans ?_
  exact prod_congr rfl fun i hi => by
    change law ι ((fun ω => ω (f i)) ⁻¹' t i) = uniform (t i)
    rw [← Measure.map_apply (measurable_pi_apply (f i)) (ht i hi), marginal]

theorem uniform_above (a : ℝ) (ha : 0 ≤ a) :
    uniform (Set.Ici a) = ENNReal.ofReal (1 - a) := by
  rw [uniform, Measure.restrict_apply measurableSet_Ici,
    show Set.Ici a ∩ Set.Ico 0 1 = Set.Ico a 1 by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans h.1, h.2⟩⟩,
    Real.volume_Ico]

theorem uniform_below (a : ℝ) (ha : a ≤ 1) :
    uniform (Set.Iio a) = ENNReal.ofReal a := by
  rw [uniform, Measure.restrict_apply measurableSet_Iio,
    show Set.Iio a ∩ Set.Ico 0 1 = Set.Ico 0 a by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le ha⟩⟩,
    Real.volume_Ico, sub_zero]

theorem finite_survival (s : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    law ι {ω | ∀ i ∈ s, b i ≤ ω i} = ∏ i ∈ s, ENNReal.ofReal (1 - b i) := by
  have he : {ω : ι → ℝ | ∀ i ∈ s, b i ≤ ω i} =
      Set.pi (s : Set ι) (fun i => Set.Ici (b i)) := by ext ω; simp [Set.mem_pi]
  rw [he, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici)]
  exact prod_congr rfl fun i hi => uniform_above _ (hb i hi)

/-- Continuity from above along the full net of finite subfamilies. -/
theorem tendsto_finite_tests [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : ι → Ω → Prop)
    (hP : ∀ i, MeasurableSet {ω | P i ω}) :
    Tendsto (fun s : Finset ι => μ {ω | ∀ i ∈ s, P i ω}) atTop
      (𝓝 (μ {ω | ∀ i, P i ω})) := by
  classical
  let A := fun s : Finset ι => {ω | ∀ i ∈ s, P i ω}
  have hm (s : Finset ι) : MeasurableSet (A s) := by
    rw [show A s = ⋂ i ∈ s, {ω | P i ω} by ext ω; simp [A]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hP i
  have ha : Antitone A := fun _ _ h _ hx i hi => hx i (h hi)
  have he : (⋂ s, A s) = {ω | ∀ i, P i ω} := by
    ext ω
    rw [Set.mem_iInter]
    exact ⟨fun h i => h {i} i (mem_singleton_self _), fun h _ i _ => h i⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun s => (hm s).nullMeasurableSet)
    ha ⟨∅, measure_ne_top _ _⟩
  rw [he] at ht
  exact ht

theorem countable_survival [Countable ι] (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    Tendsto (fun s : Finset ι => ∏ i ∈ s, ENNReal.ofReal (1 - b i)) atTop
      (𝓝 (law ι {ω | ∀ i, b i ≤ ω i})) := by
  have ht := tendsto_finite_tests (law ι) (fun i ω => b i ≤ ω i)
    (fun i => (measurable_pi_apply i) measurableSet_Ici)
  exact ht.congr (fun s => finite_survival s b (fun i _ => hb i))

theorem directed_field : IsProbabilityMeasure (law (ℕ × ℕ)) ∧
    (∀ i : ℕ × ℕ, (law (ℕ × ℕ)).map (fun ω => ω i) = volume.restrict (Set.Ico 0 1)) ∧
    iIndepFun (fun i : ℕ × ℕ => fun ω : ℕ × ℕ → ℝ => ω i) (law (ℕ × ℕ)) :=
  ⟨law_prob _, marginal, independent _⟩

/-- Two distinct targets can be tested on the same list of earlier proposals. -/
theorem two_finite (s : Finset ι) (x y : κ) (hxy : x ≠ y)
    (b c : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    law (ι × κ) {ω | ∀ i ∈ s, b i ≤ ω (i,x) ∧ c i ≤ ω (i,y)} =
      ∏ i ∈ s, (ENNReal.ofReal (1 - b i) * ENNReal.ofReal (1 - c i)) := by
  classical
  let a := fun e : ι × κ => if e.2 = x then b e.1 else c e.1
  have ha (e : ι × κ) (he : e ∈ s ×ˢ ({x,y} : Finset κ)) : 0 ≤ a e := by
    have h := (mem_product.mp he).1
    unfold a
    split
    · exact hb _ h
    · exact hc _ h
  have he : {ω : ι × κ → ℝ | ∀ i ∈ s, b i ≤ ω (i,x) ∧ c i ≤ ω (i,y)} =
      {ω | ∀ e ∈ s ×ˢ ({x,y} : Finset κ), a e ≤ ω e} := by
    ext ω
    constructor
    · intro h e he
      obtain ⟨hi,hj⟩ := mem_product.mp he
      rcases e with ⟨i,j⟩
      change j ∈ ({x,y} : Finset κ) at hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [a] using (h i hi).1
      · obtain rfl := mem_singleton.mp hj
        simpa [a,hxy.symm] using (h i hi).2
    · intro h i hi
      constructor
      · simpa [a] using h (i,x) (by simp [hi])
      · simpa [a,hxy.symm] using h (i,y) (by simp [hi])
  rw [he, finite_survival _ a ha, prod_product]
  exact prod_congr rfl fun i _ => by simp [a,hxy,hxy.symm]

theorem two_countable [Countable ι] (x y : κ) (hxy : x ≠ y)
    (b c : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    Tendsto (fun s : Finset ι =>
      ∏ i ∈ s, (ENNReal.ofReal (1 - b i) * ENNReal.ofReal (1 - c i))) atTop
      (𝓝 (law (ι × κ) {ω | ∀ i, b i ≤ ω (i,x) ∧ c i ≤ ω (i,y)})) := by
  have ht := tendsto_finite_tests (law (ι × κ)) (fun i ω => b i ≤ ω (i,x) ∧ c i ≤ ω (i,y))
    (fun i => ((measurable_pi_apply (i,x)) measurableSet_Ici).inter
      ((measurable_pi_apply (i,y)) measurableSet_Ici))
  exact ht.congr (fun s => two_finite s x y hxy b c
    (fun i _ => hb i) (fun i _ => hc i))

theorem ae_range (ι : Type*) [Countable ι] :
    ∀ᵐ ω ∂law ι, ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  have h : ∀ᵐ u ∂(law ι).map (fun ω => ω i), u ∈ Set.Ico (0 : ℝ) 1 := by
    rw [marginal]
    exact ae_restrict_mem measurableSet_Ico
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

/-- Joint measurability allows the proposal configuration to set all thresholds. -/
theorem measurable_survival [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    (b : Ω → ι → ℝ) (hb : ∀ i, Measurable (fun z => b z i)) :
    MeasurableSet {z : Ω × (ι → ℝ) | ∀ i, b z.1 i ≤ z.2 i} := by
  rw [show {z : Ω × (ι → ℝ) | ∀ i, b z.1 i ≤ z.2 i} =
      ⋂ i, {z : Ω × (ι → ℝ) | b z.1 i ≤ z.2 i} by ext z; simp]
  exact MeasurableSet.iInter fun i => measurableSet_le ((hb i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

#print axioms law
#print axioms law_prob
#print axioms marginal
#print axioms independent
#print axioms reindex
#print axioms uniform_above
#print axioms uniform_below
#print axioms finite_survival
#print axioms tendsto_finite_tests
#print axioms countable_survival
#print axioms directed_field
#print axioms two_finite
#print axioms two_countable
#print axioms ae_range
#print axioms measurable_survival
end Paper3.PoissonEdges
end
