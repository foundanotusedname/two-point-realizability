import Pilot.Paper1Tail.QuartetRealize
import Pilot.Paper1Tail.QuartetSwitchSharp

/-! Paper 1, Critical tails, assertion (i). The actual baseline factor
already has the exact support, and on every symmetric enlargement the
coefficient simplex contains an open set of realized kernels. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 290000
variable {d K : ℕ} {i j : Fin d} {A L : ℝ}

theorem realize_baseline (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
      targetRate A L (unitVec i) (extraPair i j A L) t) (ρ : ℝ)
    (hf : (Function.support (baseline i j K A L ρ)).Finite) :
    CriticalFactor (1/2) (baseline i j K A L ρ) := by
  obtain ⟨hm,h₀,h₁,h₂⟩ := axis_list hij
  have he := kernel_zero_switch (tiles i j) i 1 (fun _ : Unit => unitVec j) (baseline i j K A L ρ)
  rw [← he]
  exact realize_switch hd hij hl hA ht ρ hm h₀ h₁ h₂ (fun _ : Unit => 0) (by rw [he]; exact hf)

theorem realize_family (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
      targetRate A L (unitVec i) (extraPair i j A L) t) (ρ : ℝ) :
    realizesSwitches (tiles i j) i (baseline i j K A L ρ) (CriticalFactor (1/2)) := by
  intro T _ m t hm h₀ h₁ h₂ _ _ hf
  exact realize_switch hd hij hl hA ht ρ hm h₀ h₁ h₂ t hf

theorem critical_half_density (hd : 3 ≤ d) :
    ∃ (i : Fin d) (C : Grid d → ℝ) (S : Finset (Grid d)),
      CriticalFactor (1/2) C ∧ profile S C ∧ (0 : Grid d) ∉ S ∧
      (∀ u ∈ S, -u ∈ S) ∧ (∀ a, unitVec a ∈ S) ∧
      ∀ S' : Finset (Grid d), S ⊆ S' → (0 : Grid d) ∉ S' → (∀ u ∈ S', -u ∈ S') →
        openKernels i S' (CriticalFactor (1/2)) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let ρ := 1 / (7:ℝ)^d
  obtain ⟨K,A,L,_,hA,hL,_,ht,he,hf,hle,ha⟩ := baseline_parameters hd hij (show 0 < ρ by unfold ρ; positivity) le_rfl
  have hd' : 0 < d := by omega
  have hs := realize_baseline hd' hij hL hA.le ht ρ hf
  have hsum := hs.2.1.tsum_eq
  have hc := baseline_zero i j K A L ρ
  obtain ⟨S,hS,h₀,hsym,hu,_,hopen⟩ := sharp_open hd (tiles i j) i _ (CriticalFactor (1/2)) hc he hf hsum hle ha
    (realize_family hd' hij hL hA.le ht ρ)
  exact ⟨i,_,S,hs,⟨hc,he,hf,hsum,hle,ha,hS,fun u h => lt_of_le_of_ne (hle u ((hS u).mp h).1)
    ((hS u).mp h).2⟩,h₀,hsym,hu,hopen⟩

#print axioms realize_baseline
#print axioms realize_family
#print axioms critical_half_density
end Paper1Tail.Merge
end
