import Pilot.Paper2Full.RareClusterPair

/-! The projected Poisson law on a deterministic subgraph. Parents are
sampled from the constant-height strip of an independent Poisson table. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked Paper3.PoissonVoid
open Paper3.PoissonSimple Paper3.PoissonSweep Paper3.PoissonSlotSum Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 250000
variable {d : ℕ} {b : ℝ} {l : Space d → ℝ} {A : Set (Space d)}

def subgraph (l : Space d → ℝ) (A : Set (Space d)) :=
  {a : SpaceTime d | a.2 < l a.1 ∧ a.1 ∈ A}

theorem subgraph_meas (hl : Measurable l) (ha : MeasurableSet A) : MeasurableSet (subgraph l A) :=
  (measurableSet_lt measurable_snd (hl.comp measurable_fst)).inter (measurable_fst ha)

theorem subgraph_count (hl : Measurable l) (ha : MeasurableSet A) (η : Noise d) :
    draw l η A = counting η (subgraph l A) := by
  rw [draw_apply _ _ ha,counting_apply _ (subgraph_meas hl ha),sweep_eq_tsum]
  apply tsum_congr
  intro s
  by_cases h : (point η s).2 < l (point η s).1 <;> simp [under,subgraph,h,Set.indicator]

theorem subgraph_mass (hl : Measurable l) (ha : MeasurableSet A) :
    intensity d (subgraph l A) = ∫⁻ x in A, ENNReal.ofReal (l x) := by
  rw [← mean_count _ (subgraph_meas hl ha)]
  simp_rw [← subgraph_count hl ha]
  rw [conditional_first hl ha,← lintegral_indicator ha]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ A <;> simp [h]

theorem conditional_void (hl : Measurable l) (ha : MeasurableSet A)
    (hfin : (∫⁻ x in A, ENNReal.ofReal (l x)) < ∞) :
    law d {η | draw l η A = 0} =
      ENNReal.ofReal (Real.exp (-(∫⁻ x in A, ENNReal.ofReal (l x)).toReal)) := by
  have h := subgraph_meas hl ha
  have he : {η | draw l η A = 0} = avoid (subgraph l A) := by
    ext η
    rw [mem_setOf_eq,subgraph_count hl ha,avoid_count h]
  have hf : intensity d (subgraph l A) < ∞ := (subgraph_mass hl ha).trans_lt hfin
  rw [he,avoid_prob _ h hf,Measure.real,subgraph_mass hl ha]

theorem fixed_meas (hl : Measurable l) : Measurable (draw l) := by
  apply Measure.measurable_of_measurable_coe
  intro A ha
  simp_rw [subgraph_count hl ha]
  exact measurable_count (subgraph_meas hl ha)

theorem fixed_first (b : ℝ) (ha : MeasurableSet A) :
    (∫⁻ η, draw (fun _ => b) η A ∂law d) = volume A * ENNReal.ofReal b := by
  rw [conditional_first measurable_const ha]
  have hi : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator ha
  rw [lintegral_mul_const _ hi,lintegral_indicator ha,setLIntegral_one]

theorem fixed_local (d : ℕ) (b : ℝ) :
    ∀ᵐ η ∂law d, IsLocallyFiniteMeasure (draw (fun _ => b) η) := by
  have hall : ∀ᵐ η ∂law d, ∀ n : ℕ, draw (fun _ => b) η (Metric.closedBall 0 (n:ℝ)) < ∞ := by
    apply ae_all_iff.mpr
    intro n
    have hm : Measurable (fun η : Noise d => draw (fun _ => b) η (Metric.closedBall 0 (n:ℝ))) :=
      (Measure.measurable_coe measurableSet_closedBall).comp (fixed_meas measurable_const)
    apply ae_lt_top hm
    rw [fixed_first b measurableSet_closedBall]
    exact ENNReal.mul_ne_top (isCompact_closedBall (0:Space d) (n:ℝ)).measure_lt_top.ne
      ENNReal.ofReal_ne_top
  filter_upwards [hall] with η hη
  refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩⟩
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Space d)).mp
    (Metric.isBounded_ball (x:=x) (r:=1))
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hη n)

theorem fixed_isometry (hd : 0 < d) (b : ℝ) (e : Space d ≃ᵢ Space d) :
    (law d).map (fun η => (draw (fun _ => b) η).map e) = (law d).map (draw (fun _ => b)) := by
  ext A ha
  let f := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator ha
  have hm : Measurable (draw (d:=d) (fun _ => b)) := fixed_meas measurable_const
  have hm' : Measurable (fun η : Noise d => (draw (fun _ => b) η).map e) :=
    (Measure.measurable_map _ e.continuous.measurable).comp hm
  have h := draw_transport (l:=fun _ => b) (r:=fun _ => b) hd measurable_const measurable_const e
    (fun _ => rfl) hf
  rw [← lintegral_map hf hm',← lintegral_map hf hm] at h
  simpa only [f,lintegral_indicator ha,setLIntegral_one] using h

theorem parent_pair (hd : 0 < d) (hb : 0 ≤ b) :
    IsPair (law d) (draw (fun _ => b)) b (fun _ => 1) := by
  refine ⟨hb,fun _ => zero_le_one,measurable_const,fixed_meas measurable_const,fixed_local d b,
    (ae_simple d hd).mono fun _ h => draw_simple _ h.1,
    fun v => fixed_isometry hd b (IsometryEquiv.addLeft v),fun _ h => fixed_first b h,?_⟩
  intro w hw
  have he := (ae_simple d hd).mono fun _ h => draw_factorial (fun _ => b) h.1 w
  have hm := pair_measurable (meas_two (l:=fun _ => b) measurable_const hw)
  refine ⟨hm.aemeasurable.congr (Filter.EventuallyEq.symm he),?_⟩
  rw [conditional_second hd measurable_const hw]
  simp only [mul_one,sq,ENNReal.ofReal_mul hb]

#print axioms subgraph
#print axioms subgraph_meas
#print axioms subgraph_count
#print axioms subgraph_mass
#print axioms conditional_void
#print axioms fixed_meas
#print axioms fixed_first
#print axioms fixed_local
#print axioms fixed_isometry
#print axioms parent_pair
end Paper2.Rare.Cox
end
