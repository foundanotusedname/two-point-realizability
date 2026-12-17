import Pilot.Paper1Closure.RigidityVariance
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Measurable recovery from the exterior coordinates alone. -/
open MeasureTheory Finset Filter Topology Paper1Full.Resampling Paper1Full.RiskSummability
open scoped Classical
noncomputable section
namespace Paper1.Closure.Rigidity
variable {φ : ℝ} {μ : Measure (Field 2)} {n b : ℕ} {A : Finset (Grid 2)}

theorem cut_in_measure [IsProbabilityMeasure μ]
    (ht : Tendsto (fun n : ℕ => ∫ ω, (centeredCut φ b n ω)^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (centeredCut φ b) atTop (fun _ => 0) := by
  intro ε hε
  have hfin (n : ℕ) : μ {ω | ε ≤ dist (centeredCut φ b n ω) (0:ℝ)} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top,ENNReal.toReal_zero]
  have he : Tendsto (fun n : ℕ => (∫ ω, (centeredCut φ b n ω)^2 ∂μ) / ε^2) atTop (𝓝 0) := by
    simpa using ht.div_const (ε^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => ENNReal.toReal_nonneg) ?_
  intro n
  have hi : Integrable (fun ω => (centeredCut φ b n ω)^2) μ :=
    ((test_cont φ (cover b n) (averagedCut b n)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => sq_nonneg (centeredCut φ b n ω)) hi (ε^2)
  have hs : {ω | ε ≤ dist (centeredCut φ b n ω) (0:ℝ)} ⊆ {ω | ε^2 ≤ (centeredCut φ b n ω)^2} := by
    intro ω hw
    simp only [Set.mem_setOf_eq,Real.dist_eq,sub_zero] at hw ⊢
    rw [← sq_abs (centeredCut φ b n ω)]
    exact pow_le_pow_left₀ hε.le hw 2
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hs)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < ε^2),mul_comm]
  exact hh

abbrev Exterior (A : Finset (Grid 2)) := {x : Grid 2 // x ∉ A} → Bool

def eraseInside (A : Finset (Grid 2)) (z : Exterior A) : Field 2 :=
  fun x => if h : x ∈ A then false else z ⟨x,h⟩

theorem erase_meas (A : Finset (Grid 2)) : Measurable (eraseInside A) := by
  apply measurable_pi_lambda
  intro x
  by_cases h : x ∈ A
  · simp only [eraseInside,dif_pos h]
    exact measurable_const
  · simp only [eraseInside,dif_neg h]
    exact measurable_pi_apply _

theorem erased_count (hA : A ⊆ box 2 b) (hn : 0 < n) (ω : Field 2) :
    -centeredCut φ b n (eraseInside A (fun x => ω x.val)) =
      (∑ x ∈ A, readAt x ω) - centeredCut φ b n ω := by
  let z := eraseInside A (fun x => ω x.val)
  let a := averagedCut b n
  have hsub : A ⊆ cover b n := hA.trans (box_mono (by have := scale_large b n; omega))
  have he : centeredCut φ b n ω - centeredCut φ b n z = ∑ x ∈ A, readAt x ω := by
    unfold centeredCut test
    rw [← sum_sub_distrib]
    calc
      _ = ∑ x ∈ A, (a x * deviation φ x ω - a x * deviation φ x z) := by
        symm
        refine sum_subset hsub fun x _ hx => ?_
        simp [deviation,readAt,z,eraseInside,hx,a]
      _ = _ := by
        refine sum_congr rfl fun x hx => ?_
        have hx' : a x = 1 := cut_one hn ((height_box x b).mp (hA hx))
        have hz : readAt x z = 0 := by simp [readAt,z,eraseInside,hx]
        rw [hx',deviation,deviation,hz]
        ring
  rw [← he]
  change -centeredCut φ b n z = _
  ring

theorem number_rigid {C : Grid 2 → ℝ} (hμ : BinaryLaw φ C μ)
    (hs : (Function.support C).Finite) (hz : (∑' h, C h) = 0) (A : Finset (Grid 2)) :
    ∃ f : Exterior A → ℝ, Measurable f ∧
      ∀ᵐ ω ∂μ, f (fun x => ω x.val) = ∑ x ∈ A, readAt x ω := by
  letI := hμ.1
  let H := hs.toFinset
  obtain ⟨b,hb⟩ := box_cover (A ∪ H)
  have hA : A ⊆ box 2 b := subset_union_left.trans hb
  have hH : H ⊆ box 2 b := subset_union_right.trans hb
  have hc (h) (hh : h ∉ H) : C h = 0 := by
    by_contra hne
    exact hh (hs.mem_toFinset.mpr hne)
  obtain ⟨s,hs',ht⟩ := (cut_in_measure (variance_zero hμ hH hc hz)).exists_seq_tendsto_ae
  let p (k : ℕ) (z : Exterior A) := -centeredCut φ b (s k) (eraseInside A z)
  have hm (k : ℕ) : Measurable (p k) :=
    ((test_cont φ (cover b (s k)) (averagedCut b (s k))).measurable.comp (erase_meas A)).neg
  refine ⟨fun z => limsup (fun k => p k z) atTop,Measurable.limsup hm,?_⟩
  filter_upwards [ht] with ω hω
  have ht' : Tendsto (fun k => p k (fun x => ω x.val)) atTop (𝓝 (∑ x ∈ A, readAt x ω)) := by
    have hlim := (tendsto_const_nhds (x:=∑ x ∈ A, readAt x ω)).sub hω
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hs'.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    exact (erased_count hA hk ω).symm
  exact ht'.limsup_eq

#print axioms cut_in_measure
#print axioms Exterior
#print axioms eraseInside
#print axioms erase_meas
#print axioms erased_count
#print axioms number_rigid
end Paper1.Closure.Rigidity
end
