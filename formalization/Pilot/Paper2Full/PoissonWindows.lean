import Pilot.Paper2Full.RareClusterLocal
import Pilot.Paper2Full.RareClusterPoisson
import Pilot.Paper2Full.EntropyCopies

/-! The homogeneous reference law has independent observations on disjoint
translated windows. The containing observation can cut through any window. -/
open MeasureTheory ProbabilityTheory Set Paper3.PoissonMarked Paper3.PoissonSimple
open Paper3.PoissonPartition Paper3.PoissonSweep Paper3.PoissonSample
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare
open Cox
set_option maxHeartbeats 600000
variable {d : ℕ} {I Ω X B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]

theorem independent_image {P : Measure Ω} {Z : Ω → X} {F : I → X → B}
    (hz : Measurable Z) (hf : ∀ i, Measurable (F i))
    (hi : iIndepFun (fun i => F i ∘ Z) P) : iIndepFun F (P.map Z) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S V hv
  have hv' : MeasurableSet (⋂ i ∈ S, F i ⁻¹' V i) :=
    S.measurableSet_biInter fun i h => hf i (hv i h)
  rw [Measure.map_apply hz hv']
  simp only [preimage_iInter, ← preimage_comp]
  rw [hi.measure_inter_preimage_eq_mul S hv]
  exact Finset.prod_congr rfl fun i h => (Measure.map_apply hz (hf i (hv i h))).symm

theorem projected_count {ω : Noise d} (h : Function.Injective (point ω)) (ρ : ℝ)
    {E : Set (Space d)} (he : MeasurableSet E) :
    draw (fun _ => ρ) ω E = ∑' a : SpaceTime d,
      (range (point ω)).indicator (under (fun _ => ρ) (E.indicator (fun _ => 1))) a := by
  rw [draw_apply _ _ he, ← tsum_subtype]
  exact (Equiv.ofInjective (point ω) h).tsum_eq
    (fun a => under (fun _ => ρ) (E.indicator (fun _ => 1)) a.val)

theorem projected_equal {ω η : Noise d} (ho : Function.Injective (point ω))
    (hn : Function.Injective (point η)) (ρ : ℝ) {D E : Set (Space d)}
    (he : MeasurableSet E) (hs : E ⊆ D)
    (heq : range (point ω) ∩ Prod.fst ⁻¹' D = range (point η) ∩ Prod.fst ⁻¹' D) :
    draw (fun _ => ρ) ω E = draw (fun _ => ρ) η E := by
  rw [projected_count ho ρ he,projected_count hn ρ he]
  apply tsum_congr
  intro a
  by_cases h : a.1 ∈ E
  · have hi := Set.ext_iff.mp heq a
    simp only [mem_inter_iff,mem_preimage,hs h,and_true] at hi
    simp only [Set.indicator,hi]
  · simp [Set.indicator,under,h]

theorem poisson_windows (hd : 0 < d) (ρ : ℝ) {A D : Set (Space d)}
    (ha : MeasurableSet A) (hm : MeasurableSet D) (v : I → Space d)
    (hj : Pairwise (fun i j => Disjoint ((fun u => v i + u) ⁻¹' D) ((fun u => v j + u) ⁻¹' D))) :
    iIndepFun (fun i => copy D (v i)) (marginal (law d) (draw (fun _ => ρ)) A) := by
  haveI : IsLocallyFiniteMeasure (intensity d) := by unfold intensity; infer_instance
  let T := fun i => (fun u => v i + u) ⁻¹' D
  let U := fun i => (Prod.fst : SpaceTime d → Space d) ⁻¹' T i
  have hU (i : I) : MeasurableSet (U i) :=
    measurable_fst ((measurable_const.add measurable_id) hm)
  have hdis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hj hij) hx hy
  have hp : Measurable (fun ω : Noise d => (draw (fun _ => ρ) ω).restrict A) :=
    marginal_meas (fixed_meas measurable_const) ha
  apply independent_image hp (fun i => copy_meas hm (v i))
  apply local_independence (intensity d) (ae_simple d hd) hU hdis _
    (fun i => (copy_meas hm (v i)).comp hp)
  intro i ω η ho hn heq
  ext B hb
  have hv : Measurable (fun u => v i + u) := measurable_const.add measurable_id
  simp only [Function.comp_apply,copy,Measure.restrict_apply hb,Measure.map_apply hv (hb.inter hm),
    Measure.restrict_apply (hv (hb.inter hm))]
  exact projected_equal ho.2.2 hn.2.2 ρ ((hv (hb.inter hm)).inter ha)
    (fun _ hx => hx.1.2) heq

#print axioms independent_image
#print axioms projected_count
#print axioms projected_equal
#print axioms poisson_windows
end Paper2.Rare
end
