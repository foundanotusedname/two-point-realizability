import Pilot.Paper2Full.RadialView
import Pilot.Paper2Full.RadialLocalCount

/-! A deterministic covering estimate for local fourth moments. Repeated
points are counted with their full multiplicity. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1500000
variable {d : ℕ}

theorem view_count (y : Space d) (x : Box (Space d)) {K : Set (Space d)} (hK : MeasurableSet K) :
    fromOrigin y x K = (localN K (fun i => x.2 i - y) : ℝ≥0∞) := by
  rw [fromOrigin,fill,zero_add,Measure.finset_sum_apply,localN,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ hK]
  by_cases h : x.2 i - y ∈ K <;> simp [h]

theorem view_ball (y a : Space d) (r : ℝ) (x : Box (Space d)) :
    fromOrigin y x (ball a r) = (localN (ball (a+y) r) x.2 : ℝ≥0∞) := by
  rw [view_count y x measurableSet_ball]
  congr 1
  unfold localN
  apply Finset.sum_congr rfl
  intro i _
  have he : x.2 i - y - a = x.2 i - (a+y) := by abel
  simp only [mem_ball,dist_eq_norm,he]

theorem cover_localN {E : Type} {n : ℕ} (x : Fin n → E) (K : Set E)
    (s : Finset E) (B : E → Set E) (hc : ∀ z ∈ K, ∃ a ∈ s, z ∈ B a) :
    localN K x ≤ ∑ a ∈ s, localN (B a) x := by
  unfold localN
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x i ∈ K
  · obtain ⟨a,ha,hx⟩ := hc (x i) h
    refine le_trans ?_ (Finset.single_le_sum (f:=fun b => if x i ∈ B b then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) ha)
    simp [hx,h]
  · simp [h]

theorem fourth_of_finite_sum {E : Type} (s : Finset E) (hs : s.Nonempty) (f : E → ℕ) :
    (∑ a ∈ s, f a)^4 ≤ s.card^4 * ∑ a ∈ s, (f a)^4 := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s f hs
  have ht : (∑ b ∈ s, f b) ≤ s.card * f a := by
    simpa only [Finset.sum_const,smul_eq_mul] using (Finset.sum_le_sum hmax)
  refine (Nat.pow_le_pow_left ht 4).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f:=fun b => (f b)^4) (fun _ _ => Nat.zero_le _) ha)

theorem compact_view_bound {K : Set (Space d)} (hk : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (Space d), ∀ (y : Space d) (x : Box (Space d)),
    (fromOrigin y x K)^4 ≤ (s.card:ℝ≥0∞)^4 * ∑ a ∈ s, (fromOrigin y x (ball a r))^4 := by
  obtain ⟨u,_,huFin,hu⟩ := hk.finite_cover_balls hr
  let s := insert (0 : Space d) huFin.toFinset
  have hs : s.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have hc : ∀ z ∈ K, ∃ a ∈ s, z ∈ ball a r := by
    intro z hz
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hu hz)
    exact ⟨a,Finset.mem_insert_of_mem (huFin.mem_toFinset.mpr ha),h⟩
  refine ⟨s,fun y x => ?_⟩
  let w := fun i => x.2 i - y
  have hb := (Nat.pow_le_pow_left (cover_localN w K s (fun a => ball a r) hc) 4).trans
    (fourth_of_finite_sum s hs (fun a => localN (ball a r) w))
  have hcast := (Nat.cast_le (α:=ℝ≥0∞)).mpr hb
  push_cast at hcast
  rw [view_count y x hk.measurableSet]
  simp_rw [view_count y x measurableSet_ball]
  exact hcast

#print axioms view_count
#print axioms view_ball
#print axioms cover_localN
#print axioms fourth_of_finite_sum
#print axioms compact_view_bound
end Paper2.Selection
end
