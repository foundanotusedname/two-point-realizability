import Pilot.Paper2Full.PeriodTemplate
import Pilot.Paper2Full.Geometry
import Pilot.Paper2Full.RadialSequence

/-! The distance set in the separation argument is the same distance set
as in the rigidity theorem, with the Euclidean rather than coordinate norm. -/
open Matrix Set Metric Filter Paper3.PoissonMarked Paper2.Period
open scoped ContDiff Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1200000
variable {d m : ℕ} [Nonempty (Fin d)] {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

def euclideanPoint (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (u : Fin d → ℝ)
    (a : Fin m × (Fin d → ℤ)) : Space d := (EuclideanSpace.equiv (Fin d) ℝ).symm (point V u a)

theorem point_dist_mem (hv : generic V) (u : Fin d → ℝ)
    {a c : Fin m × (Fin d → ℤ)} (hne : a ≠ c) :
    dist (euclideanPoint V u a) (euclideanPoint V u c) ∈ DistSet V := by
  have ht : particleLabel a - particleLabel c ≠ 0 := by
    intro h
    apply hne
    apply point_injective hv u
    rw [point_label,point_label,sub_eq_zero.mp h]
  refine ⟨particleLabel a - particleLabel c,⟨a.1,c.1,rfl⟩,ht,?_⟩
  change dist _ _ = Real.sqrt (sizeSq (pt V (particleLabel a - particleLabel c)))
  have he : pt V (particleLabel a - particleLabel c) = point V u a - point V u c := by
    rw [pt_sub,point_label,point_label,add_sub_add_right_eq_sub]
  rw [he,size_as_sum,EuclideanSpace.dist_eq]
  simp only [Real.dist_eq,sq_abs,Pi.sub_apply]
  rfl

theorem distance_table (hv : generic V) [Nonempty (Fin m)] :
    (DistSet V).Nonempty ∧ ∃ b : ℝ, 0 < b ∧ ∀ t ∈ DistSet V, b ≤ t := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin m))
  obtain ⟨j⟩ := (inferInstance : Nonempty (Fin d))
  have hn : (i,(0 : Fin d → ℤ)) ≠ (i,(1 : Fin d → ℤ)) := by
    intro h
    exact (zero_ne_one : (0:ℤ) ≠ 1) (congrFun (congrArg Prod.snd h) j)
  obtain ⟨δ,hδ,hb⟩ := allowed_gap hv
  refine ⟨⟨_,point_dist_mem hv 0 hn⟩,Real.sqrt δ,Real.sqrt_pos.mpr hδ,?_⟩
  rintro t ⟨k,hk,hn',rfl⟩
  exact Real.sqrt_le_sqrt (hb k hk hn')

theorem template_potentials (hv : generic V) [Nonempty (Fin m)] :
    ∃ b : ℝ, 0 < b ∧ (∀ t ∈ DistSet V, b ≤ t) ∧
    ∀ᶠ j : ℕ in atTop, 0 < Real.exp ((j:ℝ)^2) ∧
    ∃ v : Space d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      (∀ x, ‖x‖ ≤ b/3 → v x = 10*(j:ℝ)^2) ∧
      (∀ u a c, a ≠ c → ∀ x y : Space d, dist x (euclideanPoint V u a) ≤ (j:ℝ)⁻¹/10 →
        dist y (euclideanPoint V u c) ≤ (j:ℝ)⁻¹/10 → v (x-y) = 0) := by
  obtain ⟨hn,b,hb,hw⟩ := distance_table hv
  refine ⟨b,hb,hw,?_⟩
  filter_upwards [radial_sequence d hn hb hw] with j hj
  obtain ⟨hp,v,hc,hs,hbnd,hrad,hbad,hzero,hnear,hpert⟩ := hj
  exact ⟨hp,v,hc,hs,hbnd,hrad,hbad,hzero,hnear,
    fun u _ _ hne x y => hpert _ _ x y (point_dist_mem hv u hne)⟩

#print axioms point_dist_mem
#print axioms distance_table
#print axioms template_potentials
end Paper2.Selection
end
