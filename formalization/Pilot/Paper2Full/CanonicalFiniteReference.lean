import Pilot.Paper2Full.CanonicalReference
import Pilot.Paper2Full.CanonicalMassTransfer
import Pilot.Paper2Full.CanonicalClipWindow
import Pilot.Paper2Full.CubeGrid

/-! Construction of a finite reference measure from the fixed-count update.
The variance bound selects one common subsequence. This suffices for Fatou
and avoids an assumption about the intensities of ergodic components. -/
open MeasureTheory Set Filter Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem growing_cubes (d : ℕ) [NeZero d] :
    Tendsto (fun n : ℕ => (volume (cube d ((n:ℝ)+1))).toReal) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  intro n
  rw [cube_mass (by positivity),ENNReal.toReal_ofReal (by positivity)]
  exact (show (n:ℝ) ≤ n+1 by linarith).trans
    (le_self_pow₀ (by simp : (1:ℝ) ≤ (n:ℝ)+1) (NeZero.ne d))

theorem finite_reference [NeZero d] (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    : ∃ (σ : Measure (Measure (Space d))) (V : Space d × Measure (Space d) → ℝ),
      IsFiniteMeasure σ ∧ Measurable V ∧ (∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
        deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ) ∧
      (∃ M : ℝ, 1 ≤ M ∧ (ENNReal.ofReal (Real.exp (-M)) / 2) * σ univ ≤ ENNReal.ofReal ρ) ∧
      ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ := by
  obtain ⟨σ,V,hσ,hv,ev,hm,hi⟩ := reference_measure hr ha hs hc hn hk h hp hq hsym hsymq hneg hu
  haveI : SigmaFinite σ := hσ
  have hupdate : ∀ R : ℝ, 0 < R → ∃ N, CanonicalUpdate P Z p q (cube d R) N := by
    intro R hR
    obtain ⟨N,hN⟩ := hu R hR
    exact ⟨N,hN.update⟩
  obtain ⟨hf,hc',_⟩ := canonical_finite hr ha hs hc hn hk h hp hq hsym hneg hupdate
  let D (n : ℕ) := cube d ((n:ℝ)+1)
  have hD (n : ℕ) : 0 < volume (D n) ∧ volume (D n) < ∞ := cube_volume (by positivity)
  obtain ⟨M,φ,hM,_,hs'⟩ := clipped_windows ha hs hc hn hk h hp hf hc' (D:=D)
    (growing_cubes d) (fun n => (hD n).1) (fun n => (hD n).2.ne)
  obtain ⟨hb,ht⟩ := mass_from_clipped_windows hv hi h.locallyFinite h.simple hp
    (lt_of_lt_of_le zero_lt_one hM) ev (D:=fun n => D (φ n)) (fun n => (hD (φ n)).1)
    (fun n => (hD (φ n)).2.ne) ENNReal.ofReal_ne_top
    (fun n => hm _ (cube_open _).measurableSet (hD (φ n)).1 (hD (φ n)).2.ne) hs'
  exact ⟨σ,V,ht,hv,ev,⟨M,hM,hb⟩,hi⟩

#print axioms growing_cubes
#print axioms finite_reference
end Paper2.Canonical
end
