import Pilot.Paper2Full.SaturationOrbit
import Pilot.Paper2Full.PeriodTuple

/-! On the orbit the continuous compactly supported factorial statistics of
any order are locally finite sums over distinct labels. -/
open Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology Classical
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 2200000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {k : Type} [Fintype k]

theorem rotated_point (Q : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (u : Fin d → ℝ) (a : Fin m × (Fin d → ℤ)) :
    point (Q * V) u a = Q *ᵥ point V u a := by
  have hL : basis (Q * V) = Q * basis V := rfl
  have ho : offset (Q * V) a.1 = Q *ᵥ offset V a.1 := rfl
  rw [point,point,hL,ho,mulVec_add Q,mulVec_mulVec]

theorem orbit_factorial [Nonempty (Fin d)] (hv : generic V)
    (f : (k → Fin d → ℝ) → ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hq : Qᵀ * Q = 1)
    (u : Fin d → ℝ) : observable f (orbitAt V (Q,u)) = factorial f (Q * V) u := by
  have hinj : Function.Injective (point (Q * V) u) := by
    intro a b h
    rw [rotated_point,rotated_point] at h
    have he := congrArg (fun x => Qᵀ *ᵥ x) h
    simp only [mulVec_mulVec,hq,one_mulVec] at he
    exact point_injective hv u he
  rw [factorial_observable _ _ _ hinj,orbit_image]
  simp only [funext (rotated_point Q V u)]

theorem continuous_orbit_factorial [Nonempty (Fin d)] (hv : generic V)
    {f : (k → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ContinuousOn (fun z => observable f (orbitAt V z)) (params d) := by
  let K : Set (Fin d → ℝ) := ⋃ i : k, (fun x : k → Fin d → ℝ => x i) '' tsupport f
  have hk : IsCompact K := isCompact_iUnion fun i => hs.image (continuous_apply i)
  obtain ⟨s,hS⟩ := orbit_finite_labels hv hk
  let t := Finset.univ.image (fun a : k → ↥s => fun i => (a i).val)
  let A := fun (a : k → Fin m × (Fin d → ℤ))
      (z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) =>
    if Function.Injective a then f (point (z.1 * V) z.2 ∘ a) else 0
  have hc : Continuous (fun z => ∑ a ∈ t, A a z) := by
    refine continuous_finset_sum _ fun a _ => ?_
    by_cases h : Function.Injective a
    · simp only [A,if_pos h]
      exact hf.comp (continuous_pi fun i => (continuous_point (a i)).comp
        ((continuous_fst.matrix_mul continuous_const).prodMk continuous_snd))
    · simp only [A,if_neg h]
      exact continuous_const
  refine hc.continuousOn.congr ?_
  rintro ⟨Q,u⟩ ⟨hq,hu⟩
  change observable f (orbitAt V (Q,u)) = ∑ a ∈ t, A a (Q,u)
  rw [orbit_factorial (Q:=Q) hv f hq]
  unfold factorial
  trans ∑' a, A a (Q,u)
  · apply tsum_congr
    intro a
    by_cases hi : Function.Injective a
    · simp only [A,if_pos hi]
    · simp only [A,if_neg hi]
  refine tsum_eq_sum (f := fun a => A a (Q,u)) (s := t) ?_
  intro a ha
  by_cases hi : Function.Injective a
  · simp only [A,if_pos hi]
    by_contra hne
    have ht : point (Q * V) u ∘ a ∈ tsupport f := subset_tsupport _ hne
    have hm (i : k) : a i ∈ s := by
      refine hS (Q,u) ⟨hq,hu⟩ (a i) ?_
      exact mem_iUnion.mpr ⟨i,point (Q * V) u ∘ a,ht,rotated_point Q V u (a i)⟩
    exact ha (Finset.mem_image.mpr ⟨fun i => ⟨a i,hm i⟩,Finset.mem_univ _,rfl⟩)
  · simp only [A,if_neg hi]

#print axioms rotated_point
#print axioms orbit_factorial
#print axioms continuous_orbit_factorial
end Paper2.Saturation
end
