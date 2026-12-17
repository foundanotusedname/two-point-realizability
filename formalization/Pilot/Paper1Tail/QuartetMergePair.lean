import Pilot.Paper1Tail.QuartetMerge
import Pilot.Paper1Tail.QuartetOrigin
import Pilot.Paper1Tail.QuartetSwitchIntegral

/-! Pointwise splitting of the signed pair. The matching and request inputs
share randomness, so their contributions are added before integrating. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
open scoped Classical
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {P : Grid d → ℝ} {H : Type} {h : H → Grid d} {t : H → ℝ}

def mergedPair (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (m : ℕ) (h : H → Grid d)
    (t : H → ℝ) (u : Grid d) := signedPair (fun w x => (output i j K A L P m h t w x).1)
      (fun w x => (output i j K A L P m h t w x).2) 0 u

variable (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖)
  (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
  (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i)
include hd hij hl hp hm h₀ h₁ h₂

theorem merged_split (K : ℕ) (A : ℝ) (t : H → ℝ) {u : Grid d} (hu : u ≠ 0) (ω : JointField d H) :
    mergedPair i j K A L P m h t u ω =
      (active i j).indicator (reservedPair i j K A L P u) ω.1 +
      signedPair (key (tiles i j) i m h t) (sign (tiles i j) i m h t) 0 u (switchView ω) := by
  by_cases hx : free (tiles i j) ω.1.1.1 0
  · rw [Set.indicator_of_not_mem (show ω.1 ∉ active i j from fun h => h hx),zero_add]
    by_cases hy : free (tiles i j) ω.1.1.1 u
    · simp only [mergedPair,signedPair,output,if_pos hx,if_pos hy]
    · have hn : (output i j K A L P m h t ω 0).1 ≠ (output i j K A L P m h t ω u).1 :=
        fun e => hy ((output_agree_domain hd hij hl hp e).mp hx)
      have he : switchView ω ∉ rewired (tiles i j) i m h t 0 u := fun e => hy (rewired_free e).2
      rw [signed_edge hm h₀ h₁ h₂ _ _ hu.symm,Set.indicator_of_not_mem he,neg_zero,mergedPair,signedPair,if_neg hn]
  · have he : switchView ω ∉ rewired (tiles i j) i m h t 0 u := fun e => hx (rewired_free e).1
    rw [Set.indicator_of_mem (show ω.1 ∈ active i j from hx),signed_edge hm h₀ h₁ h₂ _ _ hu.symm,
      Set.indicator_of_not_mem he,neg_zero,add_zero]
    by_cases hy : free (tiles i j) ω.1.1.1 u
    · have hn : (output i j K A L P m h t ω 0).1 ≠ (output i j K A L P m h t ω u).1 :=
        fun e => hx ((output_agree_domain hd hij hl hp e).mpr hy)
      have ha : (allocation i j K A L P ω.1 0).1 ≠ (allocation i j K A L P ω.1 u).1 := by
        intro e
        apply hx
        rw [← allocation_covered hd hij hl hp K A,e,allocation_covered hd hij hl hp]
        exact hy
      rw [mergedPair,signedPair,if_neg hn,reservedPair,signedPair,if_neg ha]
    · simp only [mergedPair,signedPair,output,reservedPair,if_neg hx,if_neg hy]

#print axioms merged_split
end Paper1Tail.Merge
end
