import Pilot.Paper1Tail.QuartetSwitchCovariance
import Pilot.Paper1Tail.QuartetSwitchSimplexLaw

/-! Displacement law after switching. Only the original horizontal matched
edges are replaced. The fixed part of the covariance cancels pointwise. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
  {i : Fin d} {h : H → Grid d}
set_option maxHeartbeats 1900000

def kernel (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (C : Grid d → ℝ) (u : Grid d) :=
  C u + ((law d).real (edge D 0 u) - (switchLaw d H).real (rewired D i m h t 0 u)) / 4

theorem kernel_mass (D : Finset (Grid d)) (C : Grid d → ℝ) (t : H → ℝ)
    (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0) (he : ∀ j, ¬sameDir (h j) (unitVec i))
    {u : Grid d} (hu : u ≠ 0) :
    -8 * kernel D i m h t C u = -8 * C u + (switchLaw d H).real (newClass D i m h t 0 u) -
      (switchLaw d H).real (oldClass H D 0 u) := by
  rw [kernel,old_mass H D _ hu,new_mass D t hm h₀ (fun j e => he j (Or.inl e))
    (fun j e => he j (Or.inr e)) u hu,baseRate]
  ring

theorem kernel_open (D : Finset (Grid d)) (C : Grid d → ℝ) (S : Finset (Grid d))
    (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0) (he : ∀ j, ¬sameDir (h j) (unitVec i))
    (hd : ∀ j k, sameDir (h j) (h k) → j = k)
    (hS : ∀ u, u ∈ S ↔ ∃ j, sameDir u (disp i h j))
    (hc : C 0 = 1/4) (hsym : ∀ u, C (-u) = C u) (hle : ∀ u, u ≠ 0 → C u ≤ 0)
    (hs : ∀ u, u ≠ 0 → u ∉ S → C u = 0) (hsum : ∑' u, C u = 0) (hp : C (unitVec i) < 0) :
    ∃ U : Set (stdSimplex ℝ (Option H)), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
      (∀ j, 0 < q.val j) ∧ ∃ t : H → ℝ, (∀ j, t j ∈ Set.Ioo (0:ℝ) 1) ∧
      (∀ j, q.val j = -8 * kernel D i m h t C (disp i h j)) ∧
      (∀ u, u ∉ S → kernel D i m h t C u = C u) := by
  have hn : ∀ j, disp i h j ≠ 0 := by
    rintro (_|j)
    · exact unit_ne i
    · exact h₀ j
  have hu : ∀ j k, sameDir (disp i h j) (disp i h k) → j = k := by
    rintro (_|j) (_|k) hdir
    · rfl
    · exact (he k (dir_symm hdir)).elim
    · exact (he j hdir).elim
    · exact congrArg some (hd j k hdir)
  let p : stdSimplex ℝ (Option H) := ⟨_,simplex_law C S _ hn hu hS hc hsym hle hs hsum⟩
  have hp' : 0 < p.val none := mul_pos_of_neg_of_neg (by norm_num) hp
  obtain ⟨U,hU,hne,hw⟩ := switch_open p hp' (weight D i (4*(m+1)) h)
    (fun j => weight_pos D i _ h j (h₀ j) (fun e => he j (Or.inl e)) (fun e => he j (Or.inr e)))
  refine ⟨U,hU,hne,fun q hq => ?_⟩
  obtain ⟨hq',t,ht,hq₀,hq₁⟩ := hw q hq
  have ht' (j) := Set.Ioo_subset_Icc_self (ht j)
  refine ⟨hq',t,ht,?_,?_⟩
  · rintro (_|j)
    · rw [kernel_mass D C t hm h₀ he (hn none),hq₀,disp,horizontal_mass D hm 0 h₀ he ht']
      change -8 * C (unitVec i) - _ = _
      ring
    · rw [kernel_mass D C t hm h₀ he (hn (some j)),hq₁,disp,
        transversal_mass D hm 0 j (h₀ j) (he j) (fun k => hd k j) (ht' j)]
      change -8 * C (h j) + _ = _
      ring
  · intro u hu'
    by_cases hz : u = 0
    · subst u
      have ha : rewired D i m h t 0 0 = ∅ := by
        ext ω
        exact iff_false_intro (rewired_irrefl h₀)
      simp [kernel,ha,edge]
    have he' : ¬sameDir u (unitVec i) := fun e => hu' ((hS _).mpr ⟨none,e⟩)
    have hd' (j) : ¬sameDir (h j) u := fun e => hu' ((hS _).mpr ⟨some j,dir_symm e⟩)
    have hh := kernel_mass D C t hm h₀ he hz
    rw [outside_eq he' hd'] at hh
    linarith

#print axioms kernel
#print axioms kernel_mass
#print axioms kernel_open
end Paper1Tail.QuartetSwitch
end
