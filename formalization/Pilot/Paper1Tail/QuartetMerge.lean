import Pilot.Paper1Tail.QuartetSpinJoint
import Pilot.Paper1Tail.QuartetSwitchBalance
import Pilot.Paper1Tail.QuartetOccurs

/-! One common sample for the reserved and free groups. The choice of group
does not inspect the independent signs. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
open scoped Classical
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {P : Grid d → ℝ} {H : Type} {h : H → Grid d} {t : H → ℝ}

def output (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (m : ℕ) (h : H → Grid d)
    (t : H → ℝ) (ω : JointField d H) (x : Grid d) : Grid d × ℝ :=
  if free (tiles i j) ω.1.1.1 x then
    (key (tiles i j) i m h t (switchView ω) x,sign (tiles i j) i m h t (switchView ω) x)
  else allocation i j K A L P ω.1 x

theorem output_sign (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (m : ℕ) (h : H → Grid d)
    (t : H → ℝ) (ω : JointField d H) (x : Grid d) :
    (output i j K A L P m h t ω x).2 = 1 ∨ (output i j K A L P m h t ω x).2 = -1 := by
  unfold output
  split
  · exact sign_values _ _ _ _ _ _ _
  · exact allocation_sign _ _ _ _ _ _ _ _

theorem output_free (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖) (K : ℕ) (A : ℝ) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (ω : JointField d H) (x : Grid d) :
    free (tiles i j) ω.1.1.1 (output i j K A L P m h t ω x).1 ↔ free (tiles i j) ω.1.1.1 x := by
  unfold output
  split
  · exact key_free_iff (ω:=switchView ω)
  · exact allocation_covered hd hij hl hp K A ω.1 x

theorem output_agree_domain (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖) {ω : JointField d H} {x y : Grid d}
    (he : (output i j K A L P m h t ω x).1 = (output i j K A L P m h t ω y).1) :
    free (tiles i j) ω.1.1.1 x ↔ free (tiles i j) ω.1.1.1 y := by
  rw [← output_free hd hij hl hp K A m h t ω x,he,output_free hd hij hl hp]

variable (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖)
  (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
  (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i)
include hd hij hl hp hm h₀ h₁ h₂

theorem output_shift (K : ℕ) (A : ℝ) (t : H → ℝ) (ω : JointField d H) (b x : Grid d) :
    output i j K A L P m h t ω (b+x) = Prod.map (b+·) id (output i j K A L P m h t (jointMove b ω) x) := by
  have ha : free (tiles i j) ω.1.1.1 (b+x) ↔ free (tiles i j) (jointMove b ω).1.1.1 x := by
    rw [← locate_none,← locate_none,locate_shift hij]
    rfl
  simp only [output,ha]
  split
  · rw [key_shift hm h₀ h₁ h₂,sign_shift hm h₀ h₁ h₂]
    rfl
  · exact allocation_shift hd hij hl hp K A ω.1 b x

theorem output_meas [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (K : ℕ) (A : ℝ) (t : H → ℝ) (x : Grid d) :
    Measurable (fun ω => output i j K A L P m h t ω x) := by
  have hs : Measurable (switchView (d:=d) (H:=H)) :=
    ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
  have hf : MeasurableSet {ω : JointField d H | free (tiles i j) ω.1.1.1 x} := by
    simp only [← locate_none]
    exact ((locate_meas hij x).comp ((measurable_fst.comp measurable_fst).comp measurable_fst))
      (measurableSet_singleton none)
  refine Measurable.ite hf ?_ ((allocation_meas hd hij hl hp K A x).comp measurable_fst)
  exact (((measurable_pi_apply x).comp (key_meas hm h₀ h₁ h₂)).comp hs).prodMk
    (((measurable_pi_apply x).comp (sign_meas hm h₀ h₁ h₂)).comp hs)

#print axioms output_sign
#print axioms output_free
#print axioms output_agree_domain
#print axioms output_shift
#print axioms output_meas
end Paper1Tail.Merge
end
