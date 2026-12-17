import Pilot.Paper1Tail.PlanarDraw

/-! Sampling with normalized weights and cancellation of the normalizer
against the prescribed variance of a source node. -/
open MeasureTheory Set Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (d : I) (s : Finset I) (w : I → ℝ)

def pick (u : ℝ) := drawList d w s.toList u

theorem pick_meas {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {p : Ω → I → ℝ} {u : Ω → ℝ} (hp : ∀ i, Measurable fun x => p x i)
    (hu : Measurable u) : Measurable fun x => pick d s (p x) (u x) :=
  drawList_meas d hp hu _

theorem pick_mem (hw : ∑ i ∈ s, w i = 1) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    pick d s w u ∈ s ∧ 0 < w (pick d s w u) := by
  classical
  have ht : u < (s.toList.map w).sum := by
    rw [← List.sum_toFinset w s.nodup_toList,Finset.toList_toFinset,hw]
    exact hu.2
  exact ⟨Finset.mem_toList.mp (drawList_mem d w _ hu.1 ht).1,(drawList_mem d w _ hu.1 ht).2⟩

theorem pick_integral (hw : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, 0 ≤ w i) (f : I → ℝ) :
    Integrable (fun u => f (pick d s w u)) uniform ∧
    (∫ u, f (pick d s w u) ∂uniform) = ∑ i ∈ s, w i * f i := by
  classical
  have h := drawList_integral d w s.toList (fun i hi => hp i (Finset.mem_toList.mp hi)) f
  rw [← List.sum_toFinset w s.nodup_toList,← List.sum_toFinset (fun i => w i*f i) s.nodup_toList,
    Finset.toList_toFinset,hw] at h
  exact h

def table (u : ℝ) := pick d s (fun i => w i / ∑ j ∈ s, w j) u

theorem table_mem (hz : 0 < ∑ j ∈ s, w j) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    table d s w u ∈ s ∧ 0 < w (table d s w u) := by
  have h := pick_mem d s (fun i => w i / ∑ j ∈ s, w j)
    (by rw [← Finset.sum_div,div_self hz.ne']) hu
  exact ⟨h.1,(div_pos_iff_of_pos_right hz).mp h.2⟩

theorem table_integral (hz : 0 < ∑ j ∈ s, w j) (hp : ∀ i ∈ s, 0 ≤ w i) (Λ : ℝ) (f : I → ℝ) :
    (∫ u, (Λ * ∑ j ∈ s, w j) * f (table d s w u) ∂uniform) = ∑ i ∈ s, Λ * w i * f i := by
  unfold table
  rw [integral_const_mul,(pick_integral d s _ (by rw [← Finset.sum_div,div_self hz.ne'])
    (fun i hi => div_nonneg (hp i hi) hz.le) f).2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

#print axioms pick_meas
#print axioms pick_mem
#print axioms pick_integral
#print axioms table_mem
#print axioms table_integral
end Paper1Tail.Planar
end
