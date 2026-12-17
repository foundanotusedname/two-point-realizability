import Pilot.Paper1Closure.RealSigns
import Pilot.Paper1Closure.RealEstimate
import Pilot.Paper1Closure.RateBound

/-! Paper 1, Real densities and closure. Approximation at every real density,
with the published finite-window estimate and first-moment rate. -/
open MeasureTheory Filter Topology Paper1.Boxes Paper1.Boxes.OldGroups Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ} {C : Grid d → ℝ}

theorem real_forward (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (h : Hyperuniform φ C) :
    Approximable φ C := by
  refine ⟨h.1,fun ε hε => ?_⟩
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((error_limit φ h.1).eventually (gt_mem_nhds hε))
  obtain ⟨k,hk⟩ := exists_nat_gt (8/min φ (1-φ))
  let n := r+k+1
  have hn : 0 < n := by unfold n; omega
  have hs : 8/min φ (1-φ) ≤ (n:ℝ) := hk.le.trans (by exact_mod_cast (show k ≤ n by unfold n; omega))
  obtain ⟨D,hD,he⟩ := Refined.real_estimate hd hp hq h hs (by positivity : 0 < 1/(n:ℝ))
  exact ⟨D,hD,he.trans_lt (hr n (by unfold n; omega))⟩

theorem approximation_rate (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (h : Hyperuniform φ C)
    (hm : Summable (fun z => radius z * |C z|)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 8/min φ (1-φ) ≤ (n:ℝ) →
      ∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧ (∑' z, |D z-C z|) ≤ K/Real.sqrt n := by
  obtain ⟨K,hK,he⟩ := error_rate hp hq h.1 hm
  refine ⟨K,hK,fun n hs => ?_⟩
  have ha := lt_min hp (sub_pos.mpr hq)
  have hn : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 8/min φ (1-φ)) hs)
  obtain ⟨D,hD,hbound⟩ := Refined.real_estimate hd hp hq h hs (by positivity : 0 < 1/(n:ℝ))
  exact ⟨D,hD,hbound.trans (he n hn)⟩

theorem real_closure (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    (∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧ (∀ y, y ≠ 0 → D y ≤ 0) ∧
      (∀ i : Fin d, D (axis d i.val) < 0)) ∧
    (∀ C : Grid d → ℝ, Hyperuniform φ C ↔ Approximable φ C) ∧
    (∀ C : Grid d → ℝ, Hyperuniform φ C → ∀ n : ℕ, 8/min φ (1-φ) ≤ (n:ℝ) →
      ∀ η : ℝ, 0 < η → ∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧
        (∑' y, |D y-C y|) ≤ error φ C n η) ∧
    (∀ C : Grid d → ℝ, Hyperuniform φ C → Summable (fun z => radius z * |C z|) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 8/min φ (1-φ) ≤ (n:ℝ) →
        ∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧ (∑' z, |D z-C z|) ≤ K/Real.sqrt n) := by
  exact ⟨JoinedInput.real_signs hd hp hq,fun _ => ⟨real_forward hd hp hq,reverse_inclusion⟩,
    fun _ h _ hn _ hη => Refined.real_estimate hd hp hq h hn hη,fun _ => approximation_rate hd hp hq⟩

#print axioms real_forward
#print axioms approximation_rate
#print axioms real_closure
end Paper1.Closure
end
