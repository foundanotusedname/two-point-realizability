import Pilot.Paper1Tail.PlanarFillRegion
import Pilot.Paper1Tail.PlanarFillKernel

/-! Fixed finite support permits averaging the complete row over the
geometry. A positive chance of sharing a cell gives a strict sign. -/
open MeasureTheory Metric Finset Paper1Tail.Kernel Paper1Tail.Planar.Lattice
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2100000
variable {G : Type} [MeasurableSpace G] {γ : Measure G} [IsProbabilityMeasure γ]
  {ε S Λ B φ : ℝ} {owner : G → Site → Site} {cell : G → Site → Finset Site}

def averaged (γ : Measure G) (ε S Λ φ : ℝ) (owner : G → Site → Site)
    (cell : G → Site → Finset Site) (y : Site) :=
  ∫ g, entry φ (owner g) (cell g) (countForm ε S Λ (cell g)) 0 y ∂γ

theorem averaged_rows (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hl : 0 ≤ Λ)
    (hc : ∀ᵐ g ∂γ, ∀ u b, u ∈ cell g b ↔ owner g u = b)
    (hd : ∀ᵐ g ∂γ, ∀ a, ∀ u ∈ region (cell g a), ∀ v ∈ region (cell g a), dist u v ≤ 4*B)
    (hn : ∀ᵐ g ∂γ, 2 ≤ (cell g (owner g 0)).card)
    (hv : ∀ᵐ g ∂γ, countForm ε S Λ (cell g) (owner g 0) (owner g 0) <
      (cell g (owner g 0)).card * (φ*(1-φ)))
    (hi : ∀ y, Integrable (fun g => entry φ (owner g) (cell g) (countForm ε S Λ (cell g)) 0 y) γ) :
    let K := averaged γ ε S Λ φ owner cell
    K 0 = φ*(1-φ) ∧ (Function.support K).Finite ∧ HasSum K 0 ∧
    (∀ y, 2*S+8*B < ‖point y‖ → K y = 0) ∧ (∀ y, y ≠ 0 → K y ≤ 0) ∧
    (∀ y, y ≠ 0 → 0 < γ {g | owner g 0 = owner g y} → K y < 0) := by
  intro K
  let D := disk (2*S+8*B)
  let f := fun y g => entry φ (owner g) (cell g) (countForm ε S Λ (cell g)) 0 y
  have hrow : ∀ᵐ g ∂γ, (∀ y, y ∉ D → f y g = 0) ∧ ∑ y ∈ D, f y g = 0 := by
    filter_upwards [hc,hd,hn] with g c a n
    have h (y) (hy : y ∉ D) : f y g = 0 := by
      apply region_support he ht hs c a
      rw [point_zero,dist_zero_left]
      exact lt_of_not_ge (mt disk_mem.mpr hy)
    exact ⟨h,(tsum_eq_sum h).symm.trans (region_row he ht hs c a n φ Λ).tsum_eq⟩
  have hout (y) (hy : y ∉ D) : K y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hrow] with g h
    exact h.1 y hy
  have hle (y) (hy : y ≠ 0) : ∀ᵐ g ∂γ, f y g ≤ 0 := by
    filter_upwards [hc,hv] with g c v
    exact off_nonpos c (Ne.symm hy) v (fun a => countForm_off he ht hs hl c a)
  refine ⟨?_,(finite_toSet D).subset ?_,?_,fun y hy => hout y (mt disk_mem.mp (not_le.mpr hy)),
    fun y hy => integral_nonpos_of_ae (hle y hy),?_⟩
  · simp [K,averaged,entry,Measure.real]
  · intro y hy
    exact of_not_not (fun h => hy (hout y h))
  · have hz : ∑ y ∈ D, K y = 0 := by
      unfold K averaged
      rw [← integral_finset_sum D (fun y _ => hi y)]
      apply integral_eq_zero_of_ae
      filter_upwards [hrow] with g h
      exact h.2
    rw [← hz]
    exact hasSum_sum_of_ne_finset_zero hout
  · intro y hy hp
    have hneg : 0 ≤ᵐ[γ] fun g => -f y g := (hle y hy).mono fun _ h => neg_nonneg.mpr h
    have hpos : 0 < γ (Function.support (fun g => -f y g)) := by
      apply hp.trans_le
      apply measure_mono_ae
      filter_upwards [hc,hv] with g c v
      exact fun a => neg_ne_zero.mpr (same_strict c (Ne.symm hy) a v).ne
    have hp' := (integral_pos_iff_support_of_nonneg_ae hneg (hi y).neg).mpr hpos
    rw [integral_neg] at hp'
    exact neg_pos.mp hp'

#print axioms averaged_rows
end Paper1Tail.PlanarFill
end
