import Pilot.Paper1Tail.QuartetIsolation
import Pilot.Paper1Tail.QuartetRates

/-! Summing disjoint coloured requests gives the full uncoloured rate. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.Request
variable {d K : ℕ} {s : ℝ}

def isolated (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (c : Fin K) (s : ℝ) :=
  prescribed S r c (width d s) ∩ (intruder (mesh x (6*s) \ S) c (width d s))ᶜ

def eligible (K : ℕ) (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (s : ℝ) :=
  ⋃ c : Fin K, isolated x S r c s

theorem eligible_meas (K : ℕ) (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (s : ℝ) :
    MeasurableSet (eligible K x S r s) :=
  MeasurableSet.iUnion fun c => (prescribed_meas S r c _).inter (intruder_meas _ c _).compl

theorem prescribed_at {I : Type} {S : Finset I} {r : I → Fin 5} {c : Fin K} {p : ℝ}
    {ω : I → ℝ} (h : ω ∈ prescribed S r c p) {y : I} (hy : y ∈ S) : ω y ∈ role c p (r y) :=
  Set.mem_iInter₂.mp h y hy

theorem eligible_prob (hd : 0 < d) (hs : 1 ≤ s) (hk : 2*(K:ℝ) ≤ s)
    (x : Grid d) {S : Finset (Grid d)} (hx : x ∈ S) (r : Grid d → Fin 5) :
    K * ((width d s)^S.card / 2) ≤ (iid uniformMark (Grid d)).real (eligible K x S r s) := by
  have hp := (width_pos d (show 0 < s by linarith)).le
  have hh : Pairwise fun i j : Fin K => Disjoint (isolated x S r i s) (isolated x S r j s) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω h1 h2 => hij (unique_colour hp
      (role_colour i (r x) hp (prescribed_at h1.1 hx)) (role_colour j (r x) hp (prescribed_at h2.1 hx)))
  rw [eligible,measureReal_iUnion_fintype hh (fun c =>
    (prescribed_meas S r c _).inter (intruder_meas _ c _).compl)]
  have hc := width_budget hd hs hk
  calc
    _ = ∑ _c : Fin K, (width d s)^S.card / 2 := by simp
    _ ≤ _ := sum_le_sum fun c _ => isolated_prob (disjoint_sdiff_self_right) r c hp
      (by linarith) (window_cost hs x S)

theorem no_extra {x y : Grid d} {S : Finset (Grid d)} {r : Grid d → Fin 5}
    {c : Fin K} {ω : Grid d → ℝ} (hw : ω ∈ isolated x S r c s)
    (hy : y ∈ mesh x (6*s)) (ht : ω y ∈ colour c (width d s)) : y ∈ S := by
  by_contra he
  exact hw.2 (Set.mem_iUnion₂.mpr ⟨y,mem_sdiff.mpr ⟨hy,he⟩,ht⟩)

#print axioms eligible_meas
#print axioms prescribed_at
#print axioms eligible_prob
#print axioms no_extra
end Paper1Tail.Request
end
