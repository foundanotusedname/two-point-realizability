import Pilot.Paper1Closure.FullRow
import Pilot.Paper1Closure.TileProjection
import Pilot.Paper1Closure.TileLaw

/-! A uniform position inside a retained box has conditional mean k/N.
After the actual count law has been averaged, centering both coordinates
at the prescribed real density agrees exactly with subtracting its square. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes
open Paper1Full.Conservation (shift)
open Paper1.Closure.Tiling Paper1.Closure.FlowInput
noncomputable section
namespace Paper1.Closure.Refined
variable {d n : ℕ} {φ : ℝ}
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ] [NeZero n]

def rawEntry (μ : Measure (Field d)) (i j : Site d n) (k : Fin (n^d+1)) :=
  avg (fixedLaw μ n k.val) (fun X => occ i X * occ j X)

theorem corrected_center (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) (i j : Site d n) :
    weighted (cubeLaw φ d n) (rawEntry μ i j) - φ^2 =
      correctedMoment (n:=n) μ (cubeLaw φ d n) φ i j := by
  obtain ⟨hm,h0,_⟩ := cube_moments hd hp hq hn
  have hN : (n:ℝ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne n)
  let e := fun k : Fin (n^d+1) => (k.val:ℝ) - (n:ℝ)^d*φ
  have he (k : Fin (n^d+1)) :
      avg (fixedLaw μ n k.val) (fun X => pairMatrix φ X i j) =
        rawEntry μ i j k + (-(φ^2)) * 1 + (-2*φ/(n:ℝ)^d)*e k := by
    rw [centered_fixed_pair (law_all_counts μ n k)]
    unfold rawEntry e
    field_simp
    ring
  unfold correctedMoment
  simp only [he]
  rw [weighted_add,weighted_add,weighted_scale _ _ (-(φ^2)),weighted_scale _ _ (-2*φ/(n:ℝ)^d)]
  have h1 : weighted (cubeLaw φ d n) (fun k => e k) = 0 := h0
  rw [hm,h1,mul_one,mul_zero,add_zero,sub_eq_add_neg]

theorem integral_raw_entry (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) (b : Grid d) (i j : Site d n) :
    (∫ p, rawEntry μ i j (cubeIndex φ n (shift b p)) ∂iid site (Grid d)) - φ^2 =
      correctedMoment (n:=n) μ (cubeLaw φ d n) φ i j := by
  rw [cube_translate hd φ n b (rawEntry μ i j),corrected_center μ hd hp hq hn]

#print axioms rawEntry
#print axioms corrected_center
#print axioms integral_raw_entry
end Paper1.Closure.Refined
end
