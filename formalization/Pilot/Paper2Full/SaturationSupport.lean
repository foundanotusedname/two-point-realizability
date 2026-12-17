import Pilot.Paper2Full.SaturationProjection

/-! A stationary extremizer almost surely has every finite list of distance
observations in the compact projection of the orbit. This gives equality
with a complete copy without choosing a random isometry measurably. -/
open TopologicalSpace Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology Classical
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1900000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Set (Fin d → ℝ)}

def outside (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (s : Finset ℕ) (y : ↥s → ℝ) : ℝ :=
  if y ∈ orbitProj V s then 0 else 1

theorem outside_measurable (hv : generic V) (s : Finset ℕ) : Measurable (outside V s) := by
  exact Measurable.ite (orbitProj_compact hv s).isClosed.measurableSet
    measurable_const measurable_const

theorem outside_copy (hv : generic V) (s : Finset ℕ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hq : Qᵀ * Q = 1) (b : Fin d → ℝ) :
    outside V s (proj s (copySet V Q b)) = 0 := by
  obtain ⟨u,hu,he⟩ := reduce_copy hv hq b
  rw [he]
  exact if_pos (show proj s (orbitAt V (Q,u)) ∈ orbitProj V s from ⟨(Q,u),⟨hq,hu⟩,rfl⟩)

theorem proj_local (s : Finset ℕ) : ∃ r : ℝ, 0 ≤ r ∧ ∀ A B : Set (Fin d → ℝ),
    A ∩ closedBall 0 r = B ∩ closedBall 0 r → proj s A = proj s B := by
  let w := fun i => dist (denseSeq (Fin d → ℝ) i) 0 + 1
  have hw : ∀ i : ℕ, 0 ≤ w i := fun _ => add_nonneg dist_nonneg zero_le_one
  refine ⟨∑ i ∈ s, w i,Finset.sum_nonneg fun i _ => hw i,?_⟩
  intro A B h
  funext i
  exact probe_local (Finset.single_le_sum (f:=w) (fun j _ => hw j) i.property) h

theorem saturated_proj [Nonempty (Fin d)] [Nonempty (Fin m)] (hv : generic V)
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω)))
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Measure.count.restrict (X ω)).map (v + ·)) =
      P.map (fun ω => Measure.count.restrict (X ω)))
    (hsupp : ∀ᵐ ω ∂P, supported V (X ω))
    (he : intensity P (fun ω => Measure.count.restrict (X ω)) = density V)
    (s : Finset ℕ) : ∀ᵐ ω ∂P, proj s (X ω) ∈ orbitProj V s := by
  let F := fun A : Set (Fin d → ℝ) => outside V s (proj s A)
  let G := fun μ : Measure (Fin d → ℝ) => outside V s
    (fun i => measureProbe (denseSeq (Fin d → ℝ) i) μ)
  have hG : Measurable G := (outside_measurable hv s).comp
    (measurable_pi_lambda _ fun _ => measureProbe_measurable _)
  have hrep (A : Set (Fin d → ℝ)) : G (Measure.count.restrict A) = F A := by
    exact congrArg (outside V s) (funext fun i : ↥s =>
      measureProbe_count A (denseSeq (Fin d → ℝ) i))
  have hb (A : Set (Fin d → ℝ)) : |F A| ≤ 1 := by
    unfold F outside
    split <;> simp
  have hmeas : Measurable (fun ω => F (X ω)) := by
    simp_rw [← hrep]
    exact hG.comp hZ
  obtain ⟨r,hr,hlocal⟩ := proj_local (d:=d) s
  have hclose (Q : Matrix (Fin d) (Fin d) ℝ) (hq : Qᵀ * Q = 1) (b : Fin d → ℝ) :
      F (copySet V Q b) = 0 := outside_copy hv s hq b
  have hg : Measurable (Function.uncurry fun ω x => F (view (X ω) x)) := by
    exact (outside_measurable hv s).comp (measurable_pi_lambda _ fun i =>
      probe_joint hZ (denseSeq (Fin d → ℝ) i))
  have hcopy (Q : Matrix (Fin d) (Fin d) ℝ) (hq : Qᵀ * Q = 1) :
      Measurable (fun b => F (copySet V Q b)) := by
    simp only [hclose Q hq]
    exact measurable_const
  have hphase (Q : Matrix (Fin d) (Fin d) ℝ) (hq : Qᵀ * Q = 1) :
      phaseMean F V Q ∈ Icc (0:ℝ) 0 := by
    simp only [phaseMean,hclose Q hq,integral_zero,mem_Icc,le_refl,and_self]
  have h := local_expectation_interval hv hZ hs hsupp he F hr zero_le_one
    (fun A B hab => congrArg (outside V s) (hlocal A B hab)) hg (fun _ _ => hb _)
    hcopy (fun _ _ _ => hb _) G hG (fun A _ => hrep A) hphase
  have hi : Integrable (fun ω => F (X ω)) P := by
    apply (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb _)
  have hn : 0 ≤ (fun ω => F (X ω)) := by
    intro ω
    change 0 ≤ F (X ω)
    unfold F outside
    split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp (le_antisymm h.2 h.1)] with ω hω
  change F (X ω) = 0 at hω
  by_cases hh : proj s (X ω) ∈ orbitProj V s
  · exact hh
  · simp [F,outside,hh] at hω

theorem saturation_support [Nonempty (Fin d)] [Nonempty (Fin m)] (hv : generic V)
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω)))
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Measure.count.restrict (X ω)).map (v + ·)) =
      P.map (fun ω => Measure.count.restrict (X ω)))
    (hsupp : ∀ᵐ ω ∂P, supported V (X ω))
    (he : intensity P (fun ω => Measure.count.restrict (X ω)) = density V) :
    ∀ᵐ ω ∂P, ∃ z ∈ params d, X ω = orbitAt V z := by
  filter_upwards [hsupp,ae_all_iff.mpr (saturated_proj hv hZ hs hsupp he)] with ω hω hproj
  exact all_projections hv hω hproj

#print axioms outside_measurable
#print axioms outside_copy
#print axioms proj_local
#print axioms saturated_proj
#print axioms saturation_support
end Paper2.Saturation
end
