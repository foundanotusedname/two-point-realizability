import Pilot.Paper1Tail.PlanarRadius

/-! Slice the four exit events by the geometry before bounding the read
radius. The radius budgets are allowed to depend arbitrarily on one another. -/
open MeasureTheory Set
noncomputable section
namespace Paper1Tail.Planar
variable {G U : Type*} [MeasurableSpace G] [MeasurableSpace U]
  {μ : Measure G} {ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem slice_bound (A : Set (G × U)) (D : Set G) (ha : MeasurableSet A) (hd : MeasurableSet D)
    {c : ℝ} (hc : ∀ᵐ g ∂μ, ν.real {u | (g,u) ∈ A} ≤ c) :
    (μ.prod ν).real (A ∩ (Prod.fst ⁻¹' D)) ≤ c * μ.real D := by
  let E := A ∩ (Prod.fst ⁻¹' D)
  have he : MeasurableSet E := ha.inter (measurable_fst hd)
  let F := E.indicator (fun _ => (1:ℝ))
  have hi : Integrable F (μ.prod ν) := (integrable_const _).indicator he
  have h₁ : (μ.prod ν).real E = ∫ p, F p ∂μ.prod ν := by
    rw [show F = E.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator_const _ he,smul_eq_mul,mul_one]
  have h₂ : c * μ.real D = ∫ g, D.indicator (fun _ => c) g ∂μ := by
    rw [integral_indicator_const _ hd,smul_eq_mul,mul_comm]
  rw [h₁,h₂,integral_prod _ hi]
  refine integral_mono_ae hi.integral_prod_left ((integrable_const _).indicator hd) ?_
  filter_upwards [hc] with g hg
  by_cases h : g ∈ D
  · have hm : MeasurableSet {u | (g,u) ∈ A} := (measurable_const.prodMk measurable_id) ha
    have hs : (fun u => F (g,u)) = ({u | (g,u) ∈ A} : Set U).indicator (fun _ => (1:ℝ)) := by
      funext u
      by_cases hu : (g,u) ∈ A
      · rw [show F (g,u) = 1 from Set.indicator_of_mem (show (g,u) ∈ E from ⟨hu,h⟩) _, Set.indicator_of_mem (show u ∈ {v | (g,v) ∈ A} from hu)]
      · rw [show F (g,u) = 0 from Set.indicator_of_not_mem (show (g,u) ∉ E from fun hx => hu hx.1) _, Set.indicator_of_not_mem (show u ∉ {v | (g,v) ∈ A} from hu)]
    change (∫ u, F (g,u) ∂ν) ≤ D.indicator (fun _ => c) g
    rw [hs,integral_indicator_const _ hm,smul_eq_mul,mul_one,indicator_of_mem h]
    exact hg
  · simp [F,E,Set.indicator,h]

theorem four_slots (Z : Fin 4 → U → ℕ) (J : U → ℕ) (j : ℕ)
    (hj : ∀ u, ∃ i, J u ≤ Z i u) (hz : ∀ i, ν.real {u | j ≤ Z i u} ≤ 64 * penalty j) :
    ν.real {u | j ≤ J u} ≤ 256 * penalty j := by
  let A (i) := {u | j ≤ Z i u}
  have h : {u | j ≤ J u} ⊆ ⋃ i, A i := by
    intro u hu
    obtain ⟨i,hi⟩ := hj u
    exact mem_iUnion.mpr ⟨i,le_trans hu hi⟩
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hz i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem conditional_radius {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C)
    (Z : Fin 4 → G → U → ℕ) (J : G × U → ℕ) (W : ℕ → G → ℝ) (R : G × U → ℝ)
    (hj : Measurable J) (hw : ∀ j, Measurable (W j))
    (hr : ∀ᵐ p ∂μ.prod ν, ∃ j ≤ J p, R p ≤ W j p.1)
    (hmax : ∀ g u, ∃ i, J (g,u) ≤ Z i g u)
    (hs : ∀ j, ∀ᵐ g ∂μ, ∀ i, ν.real {u | j ≤ Z i g u} ≤ 64 * penalty j)
    (hc : ∀ j t, 0 < t → μ.real {g | t < W j g} ≤ C * (B*100^j/t)^4)
    {t : ℝ} (ht : 0 ≤ t) : (μ.prod ν).real {p | t < R p} ≤ 3*(256*C)*(101*B)^2/(1+t)^2 := by
  have hm (j : ℕ) (r : ℝ) : (μ.prod ν).real {p | r < W j p.1} = μ.real {g | r < W j g} := by
    have he : {p : G × U | r < W j p.1} = {g | r < W j g} ×ˢ (univ : Set U) := by ext p; simp
    rw [he,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  refine radius_tail hB hC J (fun j p => W j p.1) R hr ?_ ?_ ht
  · intro j r
    rw [hm j r]
    refine slice_bound {p | j ≤ J p} {g | r < W j g} (measurableSet_le measurable_const hj)
      (measurableSet_lt measurable_const (hw j)) ?_
    filter_upwards [hs j] with g hg
    exact four_slots (fun i => Z i g) (fun u => J (g,u)) j (hmax g) hg
  · intro j r hr'
    rw [hm j r]
    exact hc j r hr'

#print axioms slice_bound
#print axioms four_slots
#print axioms conditional_radius
end Paper1Tail.Planar
end
