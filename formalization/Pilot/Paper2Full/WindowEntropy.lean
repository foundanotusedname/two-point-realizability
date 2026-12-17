import Pilot.Paper2Full.ShotProduct
import Pilot.Paper2Full.TargetKernel
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The target has strictly positive relative entropy on each window containing
an open ball around the origin. Only the two factorial moments are used. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess InformationTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {ρ α : ℝ} {k g : Space d → ℝ} {D A : Set (Space d)}

theorem count_square (h : IsPair P Z ρ g) (hd : MeasurableSet D) :
    (∫⁻ z, Z z D * Z z D ∂P) =
      (∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (ρ^2*g (x-y))) + volume D * ENNReal.ofReal ρ := by
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hd
  have hw : Measurable (Function.uncurry (fun x y => f x*f y)) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  obtain ⟨hm,he⟩ := h.second _ hw
  calc
    _ = ∫⁻ z, factorialTwo (Z z) (fun x y => f x*f y) + Z z D ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h.simple] with z hz
      obtain ⟨S,hs,ez⟩ := hz
      have hh := product_split hs ez hf hf
      have ef : (fun x => f x * f x) = f := by
        funext x
        by_cases hx : x ∈ D <;> simp [f,hx]
      rw [ef,show (∫⁻ x, f x ∂Z z) = Z z D from lintegral_indicator_one hd] at hh
      exact hh
    _ = _ := by
      rw [lintegral_add_left' hm,he,h.first D hd]
      congr 1
      rw [← lintegral_indicator hd]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx,← lintegral_indicator hd]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ D <;> simp [f,hx,hy]
      · simp [f,hx]

theorem kernel_origin (hs : Continuous k) (hc : HasCompactSupport k) (hm : (∫ x, k x) = 1) :
    0 < targetKernel k 0 := by
  have hi : Integrable (fun u => k u * k u) :=
    (hs.mul hs).integrable_of_hasCompactSupport (hc.mul_right (f':=k))
  unfold targetKernel
  simp only [sub_zero]
  have hn : 0 ≤ (fun u => k u * k u) := fun u => mul_self_nonneg _
  refine lt_of_le_of_ne (integral_nonneg (fun u => mul_self_nonneg _)) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  have hk : k =ᵐ[volume] 0 := by
    filter_upwards [hz] with u hu
    exact mul_self_eq_zero.mp hu
  rw [integral_congr_ae hk] at hm
  simp at hm

theorem excess_window (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hm : (∫ x, k x) = 1) (hA : A ∈ 𝓝 (0 : Space d)) :
    ∃ D : Set (Space d), MeasurableSet D ∧ D ⊆ A ∧
      (∫⁻ _x in D, ∫⁻ _y in D, ENNReal.ofReal (ρ^2*(1:ℝ))) + volume D * ENNReal.ofReal ρ <
      (∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (ρ^2*(1+α*targetKernel k (x-y)))) +
        volume D * ENNReal.ofReal ρ := by
  let c := targetKernel k 0 / 2
  have cp : 0 < c := half_pos (kernel_origin hs hc hm)
  have hn : {u | c < targetKernel k u} ∈ 𝓝 (0 : Space d) :=
    (targetKernel_continuous hs hc).continuousAt.preimage_mem_nhds
      (lt_mem_nhds (half_lt_self (kernel_origin hs hc hm)))
  obtain ⟨r,hrp,hrD⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hA hn)
  let D := Metric.ball (0 : Space d) (r/2)
  have hd : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hv : 0 < volume D := Metric.measure_ball_pos volume _ (half_pos hrp)
  have ht : volume D < ∞ := measure_ball_lt_top
  refine ⟨D,hd,fun x hx => (hrD (Metric.ball_subset_ball (half_lt_self hrp).le hx)).1,?_⟩
  apply ENNReal.add_lt_add_right (ENNReal.mul_ne_top ht.ne ENNReal.ofReal_ne_top)
  calc
    _ < ∫⁻ _x in D, ∫⁻ _y in D, ENNReal.ofReal (ρ^2*(1+α*c)) := by
      simp only [setLIntegral_const,mul_one]
      have hl : ρ^2 < ρ^2*(1+α*c) := by nlinarith [show 0 < ρ^2*(α*c) by positivity]
      exact (ENNReal.mul_lt_mul_right hv.ne' ht.ne).mpr
        ((ENNReal.mul_lt_mul_right hv.ne' ht.ne).mpr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hl))
    _ ≤ _ := by
      apply setLIntegral_mono' hd
      intro x hx
      apply setLIntegral_mono' hd
      intro y hy
      have hh : x-y ∈ Metric.ball (0 : Space d) r := by
        rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm]
        exact lt_of_le_of_lt (dist_triangle x 0 y) (by
          rw [dist_comm (0 : Space d) y]
          linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy])
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (show c < targetKernel k (x-y) from
          (hrD hh).2).le ha.le) _) (sq_nonneg _))

def marginal (P : Measure Ω) (Z : Ω → Measure (Space d)) (A : Set (Space d)) :=
  P.map (fun z => (Z z).restrict A)

theorem marginal_meas (h : Measurable Z) (ha : MeasurableSet A) :
    Measurable (fun z => (Z z).restrict A) := by
  refine Measure.measurable_of_measurable_coe _ fun B hb => ?_
  simp_rw [Measure.restrict_apply hb]
  exact (Measure.measurable_coe (hb.inter ha)).comp h

theorem marginal_test (h : Measurable Z) (ha : MeasurableSet A) (hd : MeasurableSet D) (hs : D ⊆ A) :
    (∫⁻ μ, μ D * μ D ∂marginal P Z A) = ∫⁻ z, Z z D * Z z D ∂P := by
  unfold marginal
  rw [lintegral_map ((Measure.measurable_coe hd).mul (Measure.measurable_coe hd)) (marginal_meas h ha)]
  simp_rw [Measure.restrict_apply hd, inter_eq_left.mpr hs]

theorem marginal_positive [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hm : (∫ x, k x) = 1) (hA : A ∈ 𝓝 (0 : Space d)) (hmA : MeasurableSet A)
    (h : IsPair P Z ρ (fun x => 1+α*targetKernel k x)) (j : IsPair Q Y ρ (fun _ => 1)) :
    0 < klDiv (marginal P Z A) (marginal Q Y A) := by
  haveI : IsProbabilityMeasure (marginal P Z A) := isProbabilityMeasure_map
    (marginal_meas h.measurable hmA).aemeasurable
  haveI : IsProbabilityMeasure (marginal Q Y A) := isProbabilityMeasure_map
    (marginal_meas j.measurable hmA).aemeasurable
  refine pos_iff_ne_zero.mpr (fun he => ?_)
  have heq := klDiv_eq_zero_iff.mp he
  obtain ⟨D,hd,hda,hlt⟩ := excess_window hr ha hs hc hm hA
  rw [← count_square j hd, ← count_square h hd, ← marginal_test j.measurable hmA hd hda,
    ← marginal_test h.measurable hmA hd hda, heq] at hlt
  exact lt_irrefl _ hlt

#print axioms count_square
#print axioms kernel_origin
#print axioms excess_window
#print axioms marginal
#print axioms marginal_meas
#print axioms marginal_test
#print axioms marginal_positive
end Paper2.Rare
end
