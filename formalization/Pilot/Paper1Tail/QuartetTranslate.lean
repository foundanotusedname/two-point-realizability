import Pilot.Paper1Tail.QuartetEligibility

/-! Translation equivariance of role and isolation tests on every input. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.Request
variable {d K : ℕ} {S T : Finset (Grid d)} {r r' : Grid d → Fin 5}

theorem all_translate {f g : Grid d → Prop} (b : Grid d)
    (ht : ∀ a, b+a ∈ T ↔ a ∈ S) (hg : ∀ a, g (b+a) ↔ f a) :
    (∀ a ∈ T, g a) ↔ ∀ a ∈ S, f a := by
  constructor
  · exact fun h a ha => (hg a).mp (h _ ((ht a).mpr ha))
  · intro h a ha
    have he : b+(a-b) = a := add_sub_cancel _ _
    have hu := (hg (a-b)).mpr (h _ ((ht (a-b)).mp (by rwa [he])))
    rwa [he] at hu

theorem isolated_shift (x b : Grid d) (c : Fin K) {s : ℝ} (hs : 0 ≤ s)
    (ht : ∀ a, b+a ∈ T ↔ a ∈ S) (hr : ∀ a, r' (b+a) = r a) (ω : Grid d → ℝ) :
    ω ∈ isolated (b+x) T r' c s ↔ shift b ω ∈ isolated x S r c s := by
  have hm (a : Grid d) : b+a ∈ mesh (b+x) (6*s) \ T ↔ a ∈ mesh x (6*s) \ S := by
    rw [mem_sdiff,mem_sdiff,in_mesh _ _ (by positivity),in_mesh _ _ (by positivity),
      add_sub_add_left_eq_sub,ht]
  simp only [isolated,Set.mem_inter_iff,prescribed,Set.mem_iInter,atSite,Set.mem_preimage,
    Set.mem_compl_iff,intruder,Set.mem_iUnion,not_exists]
  exact and_congr (all_translate b ht fun a => by rw [hr]; rfl) (all_translate b hm fun _ => Iff.rfl)

theorem eligible_shift (K : ℕ) (x b : Grid d) {s : ℝ} (hs : 0 ≤ s)
    (ht : ∀ a, b+a ∈ T ↔ a ∈ S) (hr : ∀ a, r' (b+a) = r a) (ω : Grid d → ℝ) :
    ω ∈ eligible K (b+x) T r' s ↔ shift b ω ∈ eligible K x S r s := by
  simp only [eligible,Set.mem_iUnion]
  exact exists_congr fun c => isolated_shift x b c hs ht hr ω

#print axioms all_translate
#print axioms isolated_shift
#print axioms eligible_shift
end Paper1Tail.Request
end
