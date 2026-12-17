import Pilot.Paper2Full.RareClusterConditional
import Pilot.Paper2Full.RareClusterWindows

/-! The graph projection in any Borel window only needs the parent process
within one support radius. Thus arbitrarily many well-separated restrictions
are jointly independent under the same law as the graph construction. -/
open MeasureTheory ProbabilityTheory Set
open Paper3.PoissonPartition Paper3.PoissonMarked Paper3.PoissonSimple
open Paper3.PoissonSweep Paper3.PoissonSample
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 18000
variable {d : ℕ} {ι : Type} {r ρ b T : ℝ} {k : Space d → ℝ}
variable {D : ι → Set (Space d)} {A : Set (Space d)}

def buffer (r : ℝ) (A : Set (Space d)) := ⋃ x ∈ A, Metric.ball x r

theorem buffer_open (r : ℝ) (A : Set (Space d)) : IsOpen (buffer r A) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem buffer_disjoint
    (hsep : Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, 2*r < dist x y)) :
    Pairwise (fun i j => Disjoint (buffer r (D i)) (buffer r (D j))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro u hui huj
  obtain ⟨x,hx,hux⟩ := mem_iUnion₂.mp hui
  obtain ⟨y,hy,huy⟩ := mem_iUnion₂.mp huj
  have h := dist_triangle x u y
  rw [dist_comm x u] at h
  linarith [hsep hij x hx y hy,Metric.mem_ball.mp hux,Metric.mem_ball.mp huy]

theorem local_field (hk : ∀ z, r ≤ ‖z‖ → k z = 0) {μ ν : Measure (Space d)}
    (he : μ.restrict (buffer r A) = ν.restrict (buffer r A)) {x : Space d} (hx : x ∈ A) :
    (∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ) = ∫⁻ u, ENNReal.ofReal (k (x-u)) ∂ν := by
  let f := fun u => ENNReal.ofReal (k (x-u))
  have eq : (buffer r A).indicator f = f := by
    funext u
    by_cases hu : u ∈ buffer r A
    · exact indicator_of_mem hu _
    · have h : r ≤ ‖x-u‖ := by
        rw [← dist_eq_norm,dist_comm]
        exact le_of_not_gt fun h => hu (mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball.mpr h⟩)
      simp [Set.indicator,hu,f,hk _ h]
  have red (ξ : Measure (Space d)) : (∫⁻ u, f u ∂ξ) = ∫⁻ u in buffer r A, f u ∂ξ := by
    rw [← lintegral_indicator (buffer_open r A).measurableSet,eq]
  exact (red μ).trans (by rw [he]; exact (red ν).symm)

theorem draw_on_set {l l' : Space d → ℝ} (hm : MeasurableSet A) (he : ∀ x ∈ A, l x = l' x) (η : Noise d) :
    (draw l η).restrict A = (draw l' η).restrict A := by
  ext B hb
  rw [Measure.restrict_apply hb,Measure.restrict_apply hb,draw_apply _ _ (hb.inter hm),
      draw_apply _ _ (hb.inter hm)]
  apply tsum_congr
  intro s
  by_cases hx : (point η s).1 ∈ A
  · simp only [under,he _ hx]
  · simp [under,Set.indicator,hx]

variable {R : Measure (Space d) → Space d → ℝ}

theorem draw_with_buffer (hk : ∀ z, r ≤ ‖z‖ → k z = 0)
    (he : ∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
      R μ x = ρ-b*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal)
    (hm : MeasurableSet A) (μ : Measure (Space d)) [hμ : IsLocallyFiniteMeasure μ]
    (η : Noise d) :
    (draw (R (μ.restrict (buffer r A))) η).restrict A = (draw (R μ) η).restrict A := by
  have hl : IsLocallyFiniteMeasure (μ.restrict (buffer r A)) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hres : (μ.restrict (buffer r A)).restrict (buffer r A) = μ.restrict (buffer r A) := by
    rw [Measure.restrict_restrict (buffer_open r A).measurableSet,inter_self]
  refine draw_on_set hm (fun x hx => ?_) η
  rw [he _ hl,he _ hμ,local_field hk hres hx]

theorem finite_dependence (hd : 0 < d) (hr : 0 < r) (hk : ∀ z, r ≤ ‖z‖ → k z = 0)
    (hR : Measurable (Function.uncurry R))
    (he : ∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
      R μ x = ρ-b*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal)
    (hm : ∀ i, MeasurableSet (D i))
    (hsep : Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, 2*r < dist x y)) :
    iIndepFun (fun i (p : Noise d × Noise d) =>
      (draw (R (draw (fun _ => b) p.1)) p.2).restrict (D i)) ((law d).prod (law d)) := by
  let Z := fun ω : Noise d => draw (fun _ => b) ω
  let U := fun i (ω : Noise d) => (Z ω).restrict (buffer r (D i))
  let F := fun i (p : Measure (Space d) × Noise d) => (draw (R p.1) p.2).restrict (D i)
  have hz : Measurable Z := fixed_meas measurable_const
  have hu : iIndepFun U (law d) :=
    window_independent (l:=fun _ => b) (D:=fun i => buffer r (D i)) hd measurable_const
      (fun i => (buffer_open r (D i)).measurableSet) (buffer_disjoint hsep)
  have hf (i : ι) : Measurable (F i) := (restrict_measurable (hm i)).comp (meas_draw hR)
  have hdis : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hx'
    have h := hsep hij x hx x hx'
    rw [dist_self] at h
    linarith
  have hc (μ : Measure (Space d)) : iIndepFun (fun i η => F i (μ,η)) (law d) :=
    window_independent (l:=R μ) (D:=D) hd (hR.comp measurable_prodMk_left) hm hdis
  refine independent_sections (μ:=law d) (ν:=law d) Z hz U hu F hf hc ?_
  intro i
  filter_upwards [fixed_local d b] with ω hω
  intro η
  exact draw_with_buffer hk he (hm i) (Z ω) η

#print axioms draw_with_buffer
#print axioms buffer
#print axioms buffer_open
#print axioms buffer_disjoint
#print axioms local_field
#print axioms draw_on_set
#print axioms finite_dependence
end Paper2.Rare.Cox
end
