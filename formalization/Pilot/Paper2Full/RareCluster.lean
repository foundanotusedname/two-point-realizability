import Pilot.Paper2Full.RepulsiveRealization

/-! A Cox process obtained by projection of a Poisson process below a graph.
The graph may be random. No deterministic upper bound is required. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked
open Paper3.PoissonSimple Paper3.PoissonSweep Paper3.PoissonSlotSum Paper3.PoissonSample
open Paper3.PoissonTransport Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 12000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
abbrev Noise (d : ℕ) := Table (SpaceTime d)
abbrev law (d : ℕ) := processLaw (intensity d)

def under (l : Space d → ℝ) (f : Space d → ℝ≥0∞) (a : SpaceTime d) : ℝ≥0∞ :=
  if a.2 < l a.1 then f a.1 else 0

def underTwo (l : Space d → ℝ) (w : Space d → Space d → ℝ≥0∞) (a b : SpaceTime d) : ℝ≥0∞ :=
  under l (fun x => under l (w x) b) a

def draw (l : Space d → ℝ) (η : Noise d) : Measure (Space d) :=
  Measure.sum (fun s : Slot η => if (point η s).2 < l (point η s).1 then
    Measure.dirac (point η s).1 else 0)

theorem draw_test (l : Space d → ℝ) (η : Noise d) (f : Space d → ℝ≥0∞) :
    (∫⁻ x, f x ∂draw l η) = ∑' s : Slot η, under l f (point η s) := by
  rw [draw,lintegral_sum_measure]
  apply tsum_congr
  intro s
  by_cases h : (point η s).2 < l (point η s).1 <;> simp [under,h]

theorem draw_apply (l : Space d → ℝ) (η : Noise d) {A : Set (Space d)} (ha : MeasurableSet A) :
    draw l η A = ∑' s : Slot η, under l (A.indicator (fun _ => 1)) (point η s) := by
  rw [← draw_test,lintegral_indicator ha,setLIntegral_one]

variable {l : Space d → ℝ} {f : Space d → ℝ≥0∞} {w : Space d → Space d → ℝ≥0∞}
variable {L : Ω → Space d → ℝ}

theorem meas_under (hl : Measurable l) (hf : Measurable f) : Measurable (under l f) :=
  Measurable.ite (measurableSet_lt measurable_snd (hl.comp measurable_fst))
    (hf.comp measurable_fst) measurable_const

theorem meas_two (hl : Measurable l) (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (underTwo l w)) := by
  exact Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst)
    (hl.comp (measurable_fst.comp measurable_fst)))
    (Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_snd)
      (hl.comp (measurable_fst.comp measurable_snd)))
      (hw.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
      measurable_const) measurable_const

theorem meas_draw (hL : Measurable (Function.uncurry L)) :
    Measurable (fun p : Ω × Noise d => draw (L p.1) p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A ha
  simp_rw [draw_apply _ _ ha,← sweep_eq_tsum]
  apply sweep_with_parameter (F:=fun z a _ => under (L z) (A.indicator (fun _ => 1)) a)
  have hm : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator ha
  exact Measurable.ite (measurableSet_lt (measurable_snd.comp (measurable_fst.comp measurable_snd))
    (hL.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))))
    (hm.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))) measurable_const

theorem meas_pairs (hL : Measurable (Function.uncurry L)) (hw : Measurable (Function.uncurry w)) :
    Measurable (fun p : Ω × Noise d => ∑' s : Slot p.2, ∑' t : Slot p.2,
      if s = t then 0 else underTwo (L p.1) w (point p.2 s) (point p.2 t)) := by
  simp_rw [← sweep_two_eq_tsum]
  apply sweep_with_parameter (F:=fun z a => sweep (fun b _ => underTwo (L z) w a b))
  have hm : Measurable (fun p : (Ω × SpaceTime d) × Noise d =>
      sweep (fun b _ => underTwo (L p.1.1) w p.1.2 b) p.2) := by
    apply sweep_with_parameter (F:=fun (z : Ω × SpaceTime d) b _ => underTwo (L z.1) w z.2 b)
    let U := (Ω × SpaceTime d) × SpaceTime d × Noise d
    have hz : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_fst
    have ha : Measurable (fun p : U => p.1.2) := measurable_snd.comp measurable_fst
    have hb : Measurable (fun p : U => p.2.1) := measurable_fst.comp measurable_snd
    exact Measurable.ite (measurableSet_lt ha.snd (hL.comp (hz.prodMk ha.fst)))
      (Measurable.ite (measurableSet_lt hb.snd (hL.comp (hz.prodMk hb.fst)))
        (hw.comp (ha.fst.prodMk hb.fst)) measurable_const) measurable_const
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

theorem draw_simple (l : Space d → ℝ) {η : Noise d}
    (hinj : Function.Injective (fun s : Slot η => (point η s).1)) :
    ∃ S : Set (Space d), S.Countable ∧ draw l η = Measure.count.restrict S := by
  let S := range (fun s : Slot η => (point η s).1)
  have hc : S.Countable := countable_range _
  have hz : draw l η Sᶜ = 0 := by
    rw [draw_apply _ _ hc.measurableSet.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    have hs : (point η s).1 ∈ S := mem_range_self s
    simp [under,hs]
  refine ⟨_,countable_measure_atoms (draw l η) hc hz ?_⟩
  intro x
  rw [draw_apply _ _ (measurableSet_singleton x)]
  by_cases hx : x ∈ S
  · obtain ⟨s,rfl⟩ := hx
    rw [tsum_eq_single s]
    · by_cases h : (point η s).2 < l (point η s).1 <;> simp [under,h]
    · intro t hts
      have hn : (point η t).1 ≠ (point η s).1 := fun h => hts (hinj h)
      simp [under,hn]
  · left
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    have hn : (point η s).1 ≠ x := fun h => hx ⟨s,h⟩
    simp [under,hn]

theorem draw_factorial (l : Space d → ℝ) {η : Noise d}
    (hinj : Function.Injective (fun s : Slot η => (point η s).1)) (w : Space d → Space d → ℝ≥0∞) :
    factorialTwo (draw l η) w = ∑' s : Slot η, ∑' t : Slot η,
      if s = t then 0 else underTwo l w (point η s) (point η t) := by
  unfold factorialTwo
  rw [draw_test]
  apply tsum_congr
  intro s
  by_cases h : (point η s).2 < l (point η s).1
  · simp only [under,if_pos h]
    rw [draw_test]
    apply tsum_congr
    intro t
    have he : (point η s).1 = (point η t).1 ↔ s = t := hinj.eq_iff
    by_cases heq : s = t <;> simp [underTwo,under,h,he,heq]
  · simp [underTwo,under,h]

theorem under_mass (hl : Measurable l) (hf : Measurable f) :
    (∫⁻ a, under l f a ∂intensity d) = ∫⁻ x, f x * ENNReal.ofReal (l x) := by
  rw [intensity,lintegral_prod _ (meas_under hl hf).aemeasurable]
  apply lintegral_congr
  intro x
  have he : (fun t : ℝ => under l f (x,t)) = (Iio (l x)).indicator (fun _ => f x) := by
    funext t
    simp [under,Set.indicator]
  rw [he,lintegral_indicator measurableSet_Iio,setLIntegral_const,
    Measure.restrict_apply measurableSet_Iio,
    show Iio (l x) ∩ Ici 0 = Ico 0 (l x) by ext t; simp [and_comm],Real.volume_Ico,sub_zero]

theorem two_mass (hl : Measurable l) (hw : Measurable (Function.uncurry w)) :
    (∫⁻ a, ∫⁻ b, underTwo l w a b ∂intensity d ∂intensity d) =
      ∫⁻ x, ∫⁻ y, w x y * (ENNReal.ofReal (l x) * ENNReal.ofReal (l y)) := by
  let g := fun x => ∫⁻ y, w x y * ENNReal.ofReal (l y)
  have hg : Measurable g :=
    (hw.mul (hl.ennreal_ofReal.comp measurable_snd)).lintegral_prod_right
  have hx (x : Space d) : Measurable (w x) := hw.comp measurable_prodMk_left
  have he (a : SpaceTime d) : (∫⁻ b, underTwo l w a b ∂intensity d) = under l g a := by
    by_cases h : a.2 < l a.1
    · simp only [underTwo,under,if_pos h]
      exact under_mass hl (hx _)
    · simp [underTwo,under,h]
  simp_rw [he]
  rw [under_mass hl hg]
  apply lintegral_congr
  intro x
  unfold g
  rw [← lintegral_mul_const _ ((hx x).mul hl.ennreal_ofReal)]
  apply lintegral_congr
  intro y
  rw [mul_assoc,mul_comm (ENNReal.ofReal (l y))]

theorem conditional_first (hl : Measurable l) {A : Set (Space d)} (ha : MeasurableSet A) :
    (∫⁻ η, draw l η A ∂law d) = ∫⁻ x, A.indicator (fun _ => 1) x * ENNReal.ofReal (l x) := by
  have hi : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator ha
  simp_rw [draw_apply _ _ ha]
  rw [slot_first_moment _ (meas_under hl hi),under_mass hl hi]

theorem conditional_second (hd : 0 < d) (hl : Measurable l) (hw : Measurable (Function.uncurry w)) :
    (∫⁻ η, factorialTwo (draw l η) w ∂law d) =
      ∫⁻ x, ∫⁻ y, w x y * (ENNReal.ofReal (l x) * ENNReal.ofReal (l y)) := by
  have he := (ae_simple d hd).mono fun _ h => draw_factorial l h.1 w
  rw [lintegral_congr_ae he,slot_second_moment _ (meas_two hl hw),two_mass hl hw]

#print axioms Noise
#print axioms law
#print axioms under
#print axioms underTwo
#print axioms draw
#print axioms draw_test
#print axioms draw_apply
#print axioms meas_under
#print axioms meas_two
#print axioms meas_draw
#print axioms meas_pairs
#print axioms draw_simple
#print axioms draw_factorial
#print axioms under_mass
#print axioms two_mass
#print axioms conditional_first
#print axioms conditional_second
end Paper2.Rare.Cox
end
