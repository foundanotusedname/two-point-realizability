import Pilot.Paper1Closure.FullRow
import Pilot.Paper1Closure.TileProjection
import Pilot.Paper1Closure.TileLaw
import Pilot.Paper1Closure.AveragedError

/-! The retained part is an unconditional integral.  Its relative-position
average has to be taken before the absolute sum over displacements. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Closure.Tiling Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ η : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}
variable [NeZero n]

theorem averaged_box_row (μ : Measure (Field d)) [IsProbabilityMeasure μ] (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) (i : Site d n) :
    (∑ j, correctedMoment (n:=n) μ (FlowInput.cubeLaw φ d n) φ i j) = 1/(3*(n:ℝ)) := by
  obtain ⟨_,_,h2⟩ := FlowInput.cube_moments hd hp hq hn
  have ht : weighted (FlowInput.cubeLaw φ d n) (fun k => ((k.val:ℝ)-φ*(n:ℝ)^d)^2) =
      (4*(n:ℝ)^d/n)/12 := by
    rw [mul_comm φ,h2]
    ring
  apply (full_inside_sum μ ht i).trans
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  field_simp
  ring

#print axioms averaged_box_row

def retained (μ : Measure (Field d)) (φ : ℝ) (hn : 0 < n) (r : ℕ) (h : Grid d) : ℝ :=
  ∫ w, Mixed.score (byPosition h (correctedMoment (n:=n) μ (FlowInput.cubeLaw φ d n) φ))
    (atSite (min φ (1-φ)) hn r 0 w) ∂tapeLaw d

theorem retained_formula (μ : Measure (Field d)) (φ : ℝ) (hn : 0 < n) (r : ℕ) (h : Grid d) :
    retained μ φ hn r h =
      (1 - (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w}) *
        fullBox (n:=n) μ (FlowInput.cubeLaw φ d n) Fin.val φ h :=
  retained_projection (min φ (1-φ)) hn r h μ (FlowInput.cubeLaw φ d n) φ

theorem full_summable (μ : Measure (Field d)) (φ : ℝ) :
    Summable (fullBox (n:=n) μ (FlowInput.cubeLaw φ d n) Fin.val φ) := by
  apply summable_of_ne_finset_zero (s:=offsets d n)
  intro h hh
  rw [← random_projection μ (FlowInput.cubeLaw φ d n) Fin.val φ h]
  apply sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro X _
  apply mul_eq_zero_of_right
  unfold displacement
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  apply if_neg
  intro he
  exact hh ((mem_offsets h).mpr ⟨i,j,he⟩)

theorem combine_error (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hn : 0 < n)
    (hscale : 8/min φ (1-φ) ≤ (n:ℝ)) (hμ : BinaryLaw φ C μ) (hc : Summable C)
    (hz : (∑' h,C h) = 0) (X R : Grid d → ℝ) (hx : Summable X) (hr : Summable R)
    (hη : (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w} ≤ η)
    (hX : (∑' z, |X z|) ≤ 1/(3*(n:ℝ)))
    (hR : (∑' z, |R z|) ≤ (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w} * (2*(φ*(1-φ)))) :
    (∑' z, |retained μ φ hn r z + (1-(tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w}) * X z + R z - C z|)
      ≤ error φ C n η := by
  have h1 : (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w} ≤ 1 := by
    exact le_trans (measureReal_mono (Set.subset_univ _)) (measureReal_univ_eq_one (μ:=tapeLaw d)).le
  simp_rw [retained_formula,← mul_add (1 - (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w})]
  exact mixture_error hp hq measureReal_nonneg h1 hη hc (full_summable μ φ) hx hr
    (FlowInput.true_box_bound hd hp hq hscale hμ hc hz) hX hR

#print axioms retained
#print axioms retained_formula
#print axioms full_summable
#print axioms combine_error
end Paper1.Closure.Refined
end
