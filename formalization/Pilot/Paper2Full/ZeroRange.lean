import Pilot.Paper2Full.GibbsMoments
import Pilot.Paper2Full.LatticeGibbs

/-! The range-zero conditional law needs no boundary words. -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace Paper2.Lattice.Interval

def OnSite (μ : Measure Config) : Prop := stationary μ ∧
  ∃ u : Bool → ℝ, (∀ b, 0 ≤ u b) ∧ 0 < u false + u true ∧
  ∀ (t : ℤ) (E : Set Config), outside t 1 E → ∀ f : Bool → ℝ,
    (∫ ω in E, f (ω (t+1)) ∂μ) = μ.real E *
      ((u false * f false + u true * f true) / (u false + u true))

theorem onSite_frozen : OnSite (Measure.dirac frozen) := by
  refine ⟨(frozen_pairLaw 0).1,fun b => if b then 1 else 0,?_,?_,?_⟩
  · intro b
    cases b <;> simp
  · norm_num
  intro t E hE f
  rw [← integral_indicator hE.1,integral_dirac,measureReal_def,Measure.dirac_apply' _ hE.1]
  by_cases h : frozen ∈ E
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    simp [frozen]
  · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem h]
    simp

theorem onSite_corr {μ : Measure Config} [IsProbabilityMeasure μ] (h : OnSite μ) :
    (∫ ω, spin (ω 0) * spin (ω 1) ∂μ) = (∫ ω, spin (ω 0) ∂μ)^2 := by
  obtain ⟨_,u,_,_,hd⟩ := h
  let c := (u false * spin false + u true * spin true) / (u false + u true)
  have hc : (∫ ω, spin (ω 0) ∂μ) = c := by
    simpa [c] using hd (-1) Set.univ (outside_univ _ _) spin
  let E := fun b : Bool => {ω : Config | ω 0 = b}
  have he (b) : outside 0 1 (E b) := by
    refine ⟨measurableSet_eq_fun (measurable_pi_apply 0) measurable_const,?_⟩
    intro ω ω' hh
    change ω 0 = b ↔ ω' 0 = b
    rw [hh 0 (Or.inl le_rfl)]
  have hi := finite_integrable μ (fun ω => (ω 0,ω 1))
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (fun y => spin y.1 * spin y.2)
  have hj := finite_integrable μ (fun ω => ω 0) (measurable_pi_apply _) spin
  have ha := finite_partition (fun ω => ω 0) (fun i => (he i).1) Set.univ MeasurableSet.univ _ hi
  have hb := finite_partition (fun ω => ω 0) (fun i => (he i).1) Set.univ MeasurableSet.univ _ hj
  simp only [Set.univ_inter,setIntegral_univ] at ha hb
  rw [sq]
  conv_rhs => rhs; rw [hc]
  refine ha.symm.trans ?_
  rw [← hb,sum_mul]
  apply sum_congr rfl
  intro i _
  have h1 : (∫ ω in E i, spin (ω 0) * spin (ω 1) ∂μ) =
      ∫ ω in E i, spin i * spin (ω 1) ∂μ := by
    apply setIntegral_congr_fun (he i).1
    intro ω hw
    dsimp only
    rw [show ω 0 = i from hw]
  have h2 : (∫ ω in E i, spin (ω 0) ∂μ) = ∫ _ in E i, spin i ∂μ := by
    apply setIntegral_congr_fun (he i).1
    intro ω hw
    exact congrArg spin (show ω 0 = i from hw)
  have heq : (∫ ω in E i, spin (ω 1) ∂μ) = μ.real (E i) * c := by
    simpa only [zero_add] using hd 0 (E i) (he i) spin
  change (∫ ω in E i, spin (ω 0) * spin (ω 1) ∂μ) = (∫ ω in E i, spin (ω 0) ∂μ) * c
  rw [h1,h2,integral_const_mul,heq,setIntegral_const,smul_eq_mul]
  ring

theorem no_onSite {s : ℝ} (hs : 0 < s) (μ : ℕ → Measure Config)
    [∀ n, IsProbabilityMeasure (μ n)] (hlaw : ∀ n, OnSite (μ n))
    (h1 : Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω 1) ∂μ n) atTop (𝓝 (-s/2))) : False := by
  have hnonneg : 0 ≤ -s/2 := by
    apply ge_of_tendsto h1
    exact Eventually.of_forall fun n => by rw [onSite_corr (hlaw n)]; exact sq_nonneg _
  linarith

def finiteRange (μ : Measure Config) : ℕ → Prop
  | 0 => OnSite μ
  | r+1 => pairLaw μ r

theorem fixed_range_obstruction (R : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (μ : ℕ → Measure Config) [∀ n, IsProbabilityMeasure (μ n)] (hlaw : ∀ n, finiteRange (μ n) R)
    (hm : Tendsto (fun n => ∫ ω, spin (ω 0) ∂μ n) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω 1) ∂μ n) atTop (𝓝 (-s/2)))
    (ht : ∀ j : ℕ, 2 ≤ j → Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω j) ∂μ n)
      atTop (𝓝 0)) : False := by
  cases R with
  | zero => exact no_onSite hs0 μ hlaw h1
  | succ r => exact lattice_obstruction (r := r) hs0 hs1 μ hlaw hm h1 ht

#print axioms onSite_frozen
#print axioms onSite_corr
#print axioms no_onSite
#print axioms fixed_range_obstruction
end Paper2.Lattice.Interval
end
