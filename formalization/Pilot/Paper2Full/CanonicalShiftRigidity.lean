import Pilot.Paper2Full.CanonicalShiftGap

/-! The equality case is handled at a countable family of displacements.
For each fixed displacement use the same distant comparison sites at both
ends. This argument does not require an ergodicity assumption. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Real
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2000000
variable {d : ℕ} {σ : Measure (Measure (Space d))}
  {V : Space d × Measure (Space d) → ℝ} {c : ℝ} {f : Space d → ℝ}

theorem shift_rigidity (hv : Measurable V) (hc : 0 < c)
    (hf : ∀ t : Space d, ∀ᵐ a ∂volume, Integrable (shiftGap V a t) σ ∧
      (∫ ξ, shiftGap V a t ξ ∂σ) = c * (f t - f 0))
    {u : ℕ → Space d} (hu : Tendsto (fun n => f (u n)) atTop (𝓝 0))
    (h0 : 0 ≤ f 0) (t : Space d) (hut : Tendsto (fun n => f (u n-t)) atTop (𝓝 0)) :
    ∀ᵐ a ∂volume, (fun ξ => V (a,ξ)) =ᵐ[σ] fun ξ => V (t+a,ξ) := by
  have he : f 0 = 0 := by
    apply le_antisymm _ h0
    apply ge_of_tendsto hu
    apply Eventually.of_forall
    intro n
    obtain ⟨a,_,ha⟩ := (hf (u n)).exists
    have hn : 0 ≤ c * (f (u n) - f 0)  := by
      rw [← ha]
      exact integral_nonneg (fun _ => gap_nonneg _ _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hc)
  have hx := ae_all_iff.mpr (fun n => hf (u n))
  have hy := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae
    (ae_all_iff.mpr (fun n => hf (u n-t)))
  filter_upwards [hx,hy] with a ha hb
  let X := fun ξ => V (a,ξ)
  let Y := fun ξ => V (t+a,ξ)
  let Z := fun n ξ => V (u n+a,ξ)
  have h1 (n : ℕ) : Integrable (fun ξ => tiltGap (X ξ) (Z n ξ)) σ ∧
      (∫ ξ, tiltGap (X ξ) (Z n ξ) ∂σ) = c * f (u n) := by
    simpa only [he,sub_zero,shiftGap,X,Z] using ha n
  have h2 (n : ℕ) : Integrable (fun ξ => tiltGap (Y ξ) (Z n ξ)) σ ∧
      (∫ ξ, tiltGap (Y ξ) (Z n ξ) ∂σ) = c * f (u n-t) := by
    have ee : u n-t+(t+a) = u n+a := by abel
    have eqfun : shiftGap V (t+a) (u n-t) = fun ξ => tiltGap (Y ξ) (Z n ξ) := by
      funext ξ
      simp only [shiftGap,ee,Y,Z]
    simpa only [he,sub_zero,eqfun] using hb n
  refine far_gap_rigidity (X:=X) (Y:=Y) (Z:=Z) (hv.comp measurable_prodMk_left)
    (hv.comp measurable_prodMk_left) (fun n => (h1 n).1) (fun n => (h2 n).1) ?_ ?_
  · simp_rw [show ∀ n, (∫ ξ, tiltGap (X ξ) (Z n ξ) ∂σ) = c * f (u n) from fun n => (h1 n).2]
    simpa only [mul_zero] using hu.const_mul c
  · simp_rw [show ∀ n, (∫ ξ, tiltGap (Y ξ) (Z n ξ) ∂σ) = c * f (u n-t) from fun n => (h2 n).2]
    simpa only [mul_zero] using hut.const_mul c

theorem distant_comparison [NeZero d] :
    ∃ u : ℕ → Space d, Tendsto (fun n => ‖u n‖) atTop atTop ∧
      ∀ t : Space d, Tendsto (fun n => ‖u n-t‖) atTop atTop := by
  let e : Space d := EuclideanSpace.single (0 : Fin d) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let u : ℕ → Space d := fun n => (n:ℝ) • e
  have hl : Tendsto (fun n => ‖u n‖) atTop atTop := by
    simpa only [u,norm_smul,he,mul_one,Real.norm_eq_abs,Nat.abs_cast] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  refine ⟨u,hl,fun t => tendsto_atTop.2 fun B => ?_⟩
  filter_upwards [hl.eventually (eventually_ge_atTop (B+‖t‖))] with n hn
  exact le_trans (le_sub_iff_add_le.mpr hn) (norm_sub_norm_le _ _)

#print axioms shift_rigidity
#print axioms distant_comparison
end Paper2.Canonical
end
