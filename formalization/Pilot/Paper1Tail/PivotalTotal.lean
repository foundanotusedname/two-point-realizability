import Pilot.Paper1Tail.PivotalRow
import Pilot.Paper1Tail.PivotalExpect

/-! Conservation on every finite set containing the box of possible
interactions. This version works under the original iid law. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Phase.FluxReal Paper1Full.RiskSummability
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d : ℕ} {φ : ℝ}

def moment (φ : ℝ) (k : ℕ) (x : Grid d) := ∫ ω, loads φ ω k 0 * loads φ ω k x ∂source d

theorem sum_layer {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : I → A → B → ℝ) (hm : ∀ i, Measurable (Function.uncurry (f i)))
    (hb : ∀ i a b, 0 ≤ f i a b ∧ f i a b ≤ 1) (S : Finset I) :
    (∑ i ∈ S, ∫ a, ∫ b, f i a b ∂ν ∂μ) = ∫ a, ∑ i ∈ S, ∫ b, f i a b ∂ν ∂μ := by
  have hi (i : I) : Integrable (Function.uncurry (f i)) (μ.prod ν) :=
    bounded_integrable (hm i) (fun p => hb i p.1 p.2)
  exact (integral_finset_sum S (fun i _ => (hi i).integral_prod_left)).symm

theorem sum_transfer {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : I → A → B → ℝ) (g : I → A → ℝ) (m : I → ℝ) (S : Finset I)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hr : ∀ i a b, 0 ≤ f i a b ∧ f i a b ≤ 1)
    (hi : ∀ i, Integrable (g i) μ)
    (hstep : ∀ i, m i = ∫ a, ∫ b, f i a b ∂ν ∂μ)
    (he : ∀ a b, ∑ i ∈ S, f i a b = ∑ i ∈ S, g i a) :
    (∑ i ∈ S, m i) = ∑ i ∈ S, ∫ a, g i a ∂μ := by
  simp_rw [hstep]
  rw [sum_layer μ ν f hf hr S,← integral_finset_sum S (fun x _ => hi x)]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  have hj (i : I) : Integrable (fun b => f i a b) ν :=
    bounded_integrable (show Measurable (fun b => f i a b) from
      (hf i).comp (measurable_const (a:=a) |>.prodMk measurable_id)) (hr i a)
  change (∑ i ∈ S, ∫ b, f i a b ∂ν) = ∑ i ∈ S, g i a
  rw [← integral_finset_sum S (fun i _ => hj i)]
  simp_rw [he a]
  simp

set_option maxHeartbeats 600000 in
theorem moment_succ_row (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) (S : Finset (Grid d))
    (hs : box d (scale k) ⊆ S) : (∑ x ∈ S, moment φ (k+1) x) = ∑ x ∈ S, moment φ k x := by
  let W := Grid d → ℝ
  let U := Grid d → Tape d (scale k)
  let ν := iid uniform (Grid d)
  let τ := tapes d (scale k)
  let g := fun (x : Grid d) (ω : Field d) (w : W) (t : U) =>
    stage (scale_pos k) w (loads φ ω k) t 0 * stage (scale_pos k) w (loads φ ω k) t x
  have hg (x : Grid d) : Measurable (fun p : (Field d × W) × U => g x p.1.1 p.1.2 p.2) := by
    have hh : Measurable (fun p : (Field d × W) × U =>
        stage (scale_pos k) p.1.2 (loads φ p.1.1 k) p.2) :=
      stage_measurable _ (measurable_snd.comp measurable_fst)
        ((loads_measurable _ _).comp (measurable_fst.comp measurable_fst)) measurable_snd
    exact ((measurable_pi_apply 0).comp hh).mul ((measurable_pi_apply x).comp hh)
  have hb (x : Grid d) (ω : Field d) (w : W) (t : U) : 0 ≤ g x ω w t ∧ g x ω w t ≤ 1 :=
    pair_range _ (stage_range (scale_pos k) w (loads_range hφ ω k) t) 0 x
  let f := fun (x : Grid d) (ω : Field d) (w : W) => ∫ t, g x ω w t ∂τ
  have hf (x : Grid d) : Measurable (Function.uncurry (f x)) :=
    (hg x).stronglyMeasurable.integral_prod_right'.measurable
  have hr (x : Grid d) (ω : Field d) (w : W) : 0 ≤ f x ω w ∧ f x ω w ≤ 1 := by
    refine ⟨integral_nonneg fun t => (hb x ω w t).1,?_⟩
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun t => (hb x ω w t).1)
      (integrable_const (1:ℝ)) (ae_of_all _ fun t => (hb x ω w t).2)) ?_
    simp
  have hstep (x : Grid d) : moment φ (k+1) x = ∫ ω, ∫ w, f x ω w ∂ν ∂source d :=
    split_layer hφ k (F:=fun y => y 0 * y x) ((measurable_pi_apply 0).mul (measurable_pi_apply x))
      (fun y h => pair_range y h 0 x)
  exact sum_transfer (source d) ν f (fun i ω => loads φ ω k 0 * loads φ ω k i)
    (moment φ (k+1)) S hf hr (loads_product_integrable hφ k 0) hstep
    (fun ω w => stage_row (scale_pos k) w (loads_range hφ ω k) S hs)

theorem moment_row (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) (S : Finset (Grid d))
    (hs : box d (2^k) ⊆ S) : ∑ x ∈ S, (moment φ k x - φ^2) = 0 := by
  induction k with
  | zero => simp [moment,loads,pow_two]
  | succ k ih =>
    have hle : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
    have hh := ih ((box_mono hle).trans hs)
    rw [sum_sub_distrib,moment_succ_row hφ k S hs,← sum_sub_distrib]
    exact hh

#print axioms sum_layer
#print axioms sum_transfer
#print axioms moment_succ_row
#print axioms moment_row
end Paper1Tail.Pivotal
end
