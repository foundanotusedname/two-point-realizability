import Pilot.Paper2Full.RadialObservedGNZ

/-! A uniform insertion defect for every bounded nonnegative measurable
configuration test on a fixed bounded Borel window. The same defect works
for all tests below the same constant and all strictly increasing box sizes. -/
open Set MeasureTheory Filter Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3100000
variable {d : ℕ}

theorem insertion_defect (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {s K : Set (Space d)} (hs : MeasurableSet s)
    (hK : IsCompact K) (hin : s ⊆ K) {C : ℝ≥0∞} (hc : C ≠ ∞)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let P := fun n => law (volume.restrict (latticeBox A (ψ n+1))) z (fun _ => 1) (repulsion v)
    let Q := fun n => observedLaw A (ψ n+1) (P n)
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ n,
      ∀ H : Measure (Space d) → ℝ≥0∞, Measurable H → (∀ ξ, H ξ ≤ C) →
      let L := ∫⁻ ξ, ξ s * H ξ ∂Q n
      let R := ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂Q n
      L ≤ R ∧ R ≤ L + e n := by
  intro P Q
  obtain ⟨G,hg,ht⟩ := boundary_probability A ha hK
  have hψ' : Tendsto (fun n => ψ n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (ψ n)) hψ.tendsto_atTop
  have hf : volume s ≠ ∞ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hin)
  have hB := ENNReal.mul_ne_top (ENNReal.mul_ne_top hz hc) hf
  have he := ((ENNReal.continuous_const_mul hB).tendsto 0).comp (ht.comp hψ')
  let e := fun n => z * C * volume s * uniformOrigin A (ψ n+1) (G (ψ n+1))ᶜ
  refine ⟨e,?_,?_⟩
  · change Tendsto (fun n => z * C * volume s * uniformOrigin A (ψ n+1) (G (ψ n+1))ᶜ) atTop (𝓝 0)
    simpa only [Function.comp_def,mul_zero] using he
  · intro n H hh hb
    exact observed_window_sandwich A ha (Nat.succ_pos _) hz hv hr hs (hg _).1
      (fun t ht a ha' => (hg _).2 t ht a (hin ha')) hh hb

theorem defect_limit_eq {L R e : ℕ → ℝ≥0∞} {l r : ℝ≥0∞}
    (hl : Tendsto L atTop (𝓝 l)) (hr : Tendsto R atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, L n ≤ R n ∧ R n ≤ L n + e n) : l = r := by
  have ht := hl.add he
  rw [add_zero] at ht
  exact le_antisymm (le_of_tendsto_of_tendsto' hl hr fun n => (hb n).1)
    (le_of_tendsto_of_tendsto' hr ht fun n => (hb n).2)

#print axioms insertion_defect
#print axioms defect_limit_eq
end Paper2.Selection
end
