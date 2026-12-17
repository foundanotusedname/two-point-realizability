import Pilot.Paper1Tail.QuartetSwitchProfile
import Pilot.Paper1Tail.QuartetSwitchDirections
import Pilot.Paper1Tail.QuartetSwitchVertices

/-! The input is a realization procedure for each individual local switch.
The output is an open subset of the entire simplex for every enlargement. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 2100000

def realizesSwitches (D : Finset (Grid d)) (i : Fin d) (C : Grid d → ℝ)
    (Realizes : (Grid d → ℝ) → Prop) : Prop :=
  ∀ (T : Finset (Grid d)) [Nonempty T] (m : ℕ) (t : T → ℝ),
    (∀ j : T, j.val ∈ box d m) → (∀ j : T, j.val ≠ 0) →
    (∀ j : T, j.val ≠ unitVec i) → (∀ j : T, j.val ≠ -unitVec i) →
    (∀ j k : T, sameDir j.val k.val → j = k) → (∀ j, t j ∈ Set.Ioo (0:ℝ) 1) →
    (Function.support (kernel D i m (fun j : T => j.val) t C)).Finite →
    Realizes (kernel D i m (fun j : T => j.val) t C)

def openKernels (i : Fin d) (S : Finset (Grid d)) (Realizes : (Grid d → ℝ) → Prop) : Prop :=
  ∃ T : Finset (Grid d), T.Nonempty ∧ T ⊆ S ∧
    (∀ u, u ∈ S ↔ ∃! j, sameDir u (disp i (fun j : T => j.val) j)) ∧
    ∃ U : Set (stdSimplex ℝ (Option ↥T)), IsOpen U ∧ U.Nonempty ∧
      ∀ q ∈ U, (∀ j, 0 < q.val j) ∧ ∃ K, Realizes K ∧ profile S K ∧
        ∀ j, q.val j = -8 * K (disp i (fun j : T => j.val) j)

theorem enlargement_open (hd : 3 ≤ d) (D : Finset (Grid d)) (i : Fin d) (C : Grid d → ℝ)
    (Realizes : (Grid d → ℝ) → Prop) (hc : C 0 = 1/4) (he : ∀ u, C (-u) = C u)
    (hsum : ∑' u, C u = 0) (hle : ∀ u, u ≠ 0 → C u ≤ 0) (hp : C (unitVec i) < 0)
    (hfamily : realizesSwitches D i C Realizes) (S : Finset (Grid d))
    (h₀ : (0 : Grid d) ∉ S) (hs : ∀ u ∈ S, -u ∈ S) (ha : ∀ a, unitVec a ∈ S)
    (hout : ∀ u, u ≠ 0 → u ∉ S → C u = 0) : openKernels i S Realizes := by
  obtain ⟨T,hT,ht,hn,hh,hdir,hlist⟩ := directions hd i S h₀ hs ha
  letI : Nonempty ↥T := hT.to_subtype
  let h : T → Grid d := fun j => j.val
  obtain ⟨m,hm⟩ := exists_scale h
  have hne : ∀ j, disp i h j ≠ 0 := by
    rintro (_|j)
    · exact unit_ne i
    · exact hn j
  have hu : ∀ j k, sameDir (disp i h j) (disp i h k) → j = k := by
    rintro (_|j) (_|k) h'
    · rfl
    · exact (hh k (dir_symm h')).elim
    · exact (hh j h').elim
    · exact congrArg some (hdir j k h')
  obtain ⟨U,hU,hU',hw⟩ := kernel_open D C S hm hn hh hdir hlist hc he hle hout hsum hp
  refine ⟨T,hT,ht,?_,U,hU,hU',?_⟩
  · intro u
    rw [hlist]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,hj,fun k hk => hu k j (dir_trans (dir_symm hk) hj)⟩
    · exact ExistsUnique.exists
  intro q hq
  obtain ⟨hq',t,ht',hqk,hout'⟩ := hw q hq
  have hk : profile S (kernel D i m h t C) :=
    profile_of_weights _ S _ hne hu hlist ha ((hout' _ h₀).trans hc) (kernel_even D i m h t C he)
      (fun u hn' h' => (hout' u h').trans (hout u hn' h')) q hq' hqk
  exact ⟨hq',_,hfamily T m t hm hn (fun j e => hh j (Or.inl e)) (fun j e => hh j (Or.inr e))
    hdir ht' hk.2.2.1,hk,hqk⟩

#print axioms realizesSwitches
#print axioms openKernels
#print axioms enlargement_open
end Paper1Tail.QuartetSwitch
end
