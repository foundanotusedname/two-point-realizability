import Pilot.Paper1Closure.Interface

/-! Sum the normalized distinct-piece contribution over all lattice sites. -/
open Finset Paper1Full.Resampling Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {P : Grid d → Finset (Grid d)}

def outside (u v : Grid d) (P : Grid d → Finset (Grid d)) (x y : Grid d) : ℝ :=
  if P y = P x then 0 else -((between u v (P x) (P y)).card:ℝ)/(12*(P x).card*(P y).card)

theorem outside_nonpos (u v : Grid d) (P : Grid d → Finset (Grid d)) (x y : Grid d) :
    outside u v P x y ≤ 0 := by
  unfold outside
  split
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem remote_zero (hs : ∀ x y, y ∈ P x → P y = P x) {x y : Grid d}
    (h : P y ∉ neighbors u v P (P x)) : outside u v P x y = 0 := by
  unfold outside
  split
  · rfl
  next hne =>
    rw [← weight_cross_local u v (pieces_disjoint hs x y (Ne.symm hne))]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    apply sum_eq_zero
    intro e he
    have hout (z : Grid d) (hz : z ∈ touched u v (P x)) : z ∉ P y := by
      intro hy
      exact h (mem_image.mpr ⟨z,hz,hs y z hy⟩)
    have hl := hout e.1 (mem_biUnion.mpr ⟨e,he,by simp⟩)
    have hr := hout (target u v e) (mem_biUnion.mpr ⟨e,he,by simp⟩)
    simp only [sign_off u v (P y),sign,if_neg hl,if_neg hr,sub_self,mul_zero]

def interSites (u v : Grid d) (P : Grid d → Finset (Grid d)) (x : Grid d) :=
  ((neighbors u v P (P x)).erase (P x)).biUnion id

theorem outside_support (hP : ∀ x, x ∈ P x) (hs : ∀ x y, y ∈ P x → P y = P x)
    (x y : Grid d) (h : y ∉ interSites u v P x) : outside u v P x y = 0 := by
  by_cases he : P y = P x
  · simp [outside,he]
  exact remote_zero hs (fun hb => h (mem_biUnion.mpr ⟨P y,mem_erase.mpr ⟨he,hb⟩,hP y⟩))

theorem outside_total (u v : Grid d) (hP : ∀ x, x ∈ P x)
    (hs : ∀ x y, y ∈ P x → P y = P x) (x : Grid d) :
    (∑' y, outside u v P x y) = -(boundarySize u v (P x):ℝ)/(12*(P x).card) := by
  rw [tsum_eq_sum (outside_support hP hs x),interSites]
  let D := (neighbors u v P (P x)).erase (P x)
  have hd : Set.PairwiseDisjoint (↑D : Set (Finset (Grid d))) id := by
    intro A hA B hB hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_erase.mp hA).2
    obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_erase.mp hB).2
    exact pieces_disjoint hs a b hne
  rw [sum_biUnion hd,← interface_balance u v hP hs x,← sum_neg_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro B hb
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  obtain ⟨z,_,rfl⟩ := mem_image.mp hb'
  have hz : ((P z).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨z,hP z⟩).ne'
  change (∑ y ∈ P z, outside u v P x y) = _
  calc
    _ = ∑ _ ∈ P z, -((between u v (P x) (P z)).card:ℝ)/(12*(P x).card*(P z).card) := by
      apply sum_congr rfl
      intro y hy
      rw [outside,hs z y hy,if_neg hne]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,← div_div, mul_div_cancel₀ _ hz]

theorem outside_norm (u v : Grid d) (hP : ∀ x, x ∈ P x)
    (hs : ∀ x y, y ∈ P x → P y = P x) (x : Grid d) :
    (∑' y, |outside u v P x y|) = (boundarySize u v (P x):ℝ)/(12*(P x).card) := by
  simp_rw [abs_of_nonpos (outside_nonpos u v P x _)]
  rw [tsum_neg,outside_total u v hP hs x,neg_div,neg_neg]

#print axioms outside
#print axioms outside_nonpos
#print axioms remote_zero
#print axioms interSites
#print axioms outside_support
#print axioms outside_total
#print axioms outside_norm
end Paper1.Closure.Flow
end
