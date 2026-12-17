import Pilot.Paper1Tail.QuartetSwitchEnlarge

/-! The high-dimensional relative openness conclusion of Critical tails,
parametric in the probabilistic realization of a finite list of switches. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 1500000

theorem sharp_open (hd : 3 ≤ d) (D : Finset (Grid d)) (i : Fin d) (C : Grid d → ℝ)
    (Realizes : (Grid d → ℝ) → Prop) (hc : C 0 = 1/4) (he : ∀ u, C (-u) = C u)
    (hf : (Function.support C).Finite) (hsum : ∑' u, C u = 0)
    (hle : ∀ u, u ≠ 0 → C u ≤ 0) (ha : ∀ a, C (unitVec a) < 0)
    (hfamily : realizesSwitches D i C Realizes) :
    ∃ S : Finset (Grid d), (∀ u, u ∈ S ↔ u ≠ 0 ∧ C u ≠ 0) ∧ (0 : Grid d) ∉ S ∧
      (∀ u ∈ S, -u ∈ S) ∧ (∀ a, unitVec a ∈ S) ∧ (∃ K, Realizes K ∧ profile S K) ∧
      ∀ S' : Finset (Grid d), S ⊆ S' → (0 : Grid d) ∉ S' → (∀ u ∈ S', -u ∈ S') →
        openKernels i S' Realizes := by
  obtain ⟨S,hS,h₀,hs,hu⟩ := exists_support C he hf ha
  have hall (S' : Finset (Grid d)) (hsub : S ⊆ S') (h₀' : (0 : Grid d) ∉ S')
      (hs' : ∀ u ∈ S', -u ∈ S') : openKernels i S' Realizes := by
    apply enlargement_open hd D i C Realizes hc he hsum hle (ha i) hfamily S' h₀' hs'
      (fun a => hsub (hu a))
    intro u hn hout
    exact Classical.byContradiction fun h => hout (hsub ((hS u).mpr ⟨hn,h⟩))
  refine ⟨S,hS,h₀,hs,hu,?_,hall⟩
  obtain ⟨_,_,_,_,_,_,⟨q,hq⟩,hw⟩ := hall S (Finset.Subset.refl _) h₀ hs
  obtain ⟨_,K,hk,hp,_⟩ := hw q hq
  exact ⟨K,hk,hp⟩

#print axioms sharp_open
end Paper1Tail.QuartetSwitch
end
