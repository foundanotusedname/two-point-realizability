import Pilot.Paper1Phase.RankPhaseKernel
import Pilot.Paper1Phase.RankPhaseSizes
import Pilot.Paper1Phase.RankPhaseSupport
import Pilot.Paper1Closure.Reverse

/-! An exact finitary realization at every positive parameter, and a
stationary hyperuniform realization even at the limiting parameter. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1700000
variable {d m n p q l k : ℕ} {t φ : ℝ}

theorem realize_line (hd : 2 ≤ d) (hq : 2 ≤ q) (hb : 2*diameter q+2*q ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (hp : p ≤ q)
    (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) {a : Finset (Site d n) → ℝ}
    (ha : Legal k ((k:ℝ)/(n:ℝ)^d) a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let ρ := (k:ℝ)/(n:ℝ)^d
    let C := boxKernel ρ (mix t a (uniform k))
    Hyperuniform ρ C ∧ (0 < t → FinitaryCovariance ρ C) := by
  intro ρ C
  have hf (h : 0 < t) : FinitaryCovariance ρ C :=
    interior_realization hd hq hb hk hs hp he _ (mix_interior hk hs ha h ht.2)
  refine ⟨?_,hf⟩
  rcases ht.1.eq_or_lt with ht0|ht0
  · have hc : C = boxKernel ρ a := by simp [C,mix,← ht0]
    rw [hc]
    exact reverse_inclusion (approximate_legal hd hq hb hk hs hp he ha)
  · exact finitary_hyperuniform (hf ht0)

theorem segment_realized (i : Fin d) (hd : 2 ≤ d) (hm : 2 ≤ m) (hp : 0 < p) (hpq : p < q)
    (hn : m ∣ n) (hn' : m < n) (hb : 2*diameter q+2*q ≤ n)
    (hK : m+2 ≤ Fintype.card (Label i m n)) (hl : l ≤ Fintype.card (Label i m n))
    (hk : 2 ≤ l*m) (hs : l*m+2 ≤ n^d) (he : (l:ℝ)/Fintype.card (Label i m n) = (p:ℝ)/q)
    (he' : ((l*m:ℕ):ℝ)/(n:ℝ)^d = (p:ℝ)/q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let K := (Fintype.card (Label i m n):ℝ)
    let ρ := (p:ℝ)/q
    let C := segment i m n K (ρ*(1-ρ)) t
    Hyperuniform ρ C ∧ (0 < t → FinitaryCovariance ρ C) := by
  intro K ρ C
  letI : NeZero n := ⟨by omega⟩
  let a := push (label i m) (uniform l : Finset (Label i m n) → ℝ)
  have hM : 0 < m := by omega
  have ha : Legal (l*m) (((l*m:ℕ):ℝ)/(n:ℝ)^d) a := by
    rw [he',← he]
    exact push_legal _ (fiber_count i hM hn) (uniform_legal hl (by omega))
  have hN : (m:ℝ)*K = (n:ℝ)^d := by
    rw [mul_comm]; unfold K
    exact_mod_cast split_card i hM hn
  have h0 := start_kernel i hM hn hl (by omega)
  have h1 := finish_kernel m hN hk hs
  dsimp only at h0 h1
  rw [he] at h0
  rw [he'] at h1
  have hc : boxKernel ρ (mix t a (uniform (l*m))) = C := by
    funext h
    rw [mixed_kernel]
    change (1-t) * boxKernel ((p:ℝ)/q) (push (label i m) (uniform l : Finset (Label i m n) → ℝ)) h +
      t * boxKernel ((p:ℝ)/q) (uniform (l*m) : Finset (Site d n) → ℝ) h = _
    rw [h0,h1]
    rfl
  have hx := realize_line hd (by omega) hb hk hs hpq.le he' ha ht
  dsimp only at hx
  rw [he'] at hx
  rw [← hc]
  exact hx

theorem rational_segment (i j : Fin d) (hji : j ≠ i) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hp : 0 < p) (hpq : p < q) :
    let ρ := (p:ℝ)/q
    let v := ρ*(1-ρ)
    ∃ n : ℕ, m ∣ n ∧ m < n ∧
      ∃ K : ℕ, K*m = n^d ∧ m+2 ≤ K ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, let C := segment i m n K v t
      Hyperuniform ρ C ∧ (Function.support C).Finite ∧ AddSubgroup.closure (steps C) = ⊤ ∧
      (0 < t → FinitaryCovariance ρ C) ∧
      (t ≤ 1/2 → ∀ h, (0 < C h ↔ 0 < block i m h) ∧
        (C h < 0 ↔ block i m h = 0 ∧ 0 < window n h) ∧
        (C h ≠ 0 ↔ 0 < window n h)) := by
  intro ρ v
  obtain ⟨n,l,hn,hn',hb,hK,hl,hk,hs,he,he'⟩ := choose_box i hd hm hp hpq
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hp) hq
  have hρ' : ρ < 1 := (div_lt_one hq).mpr (by exact_mod_cast hpq)
  have hv := mul_pos hρ (sub_pos.mpr hρ')
  have hK' : (m:ℝ)+2 ≤ Fintype.card (Label i m n) := by exact_mod_cast hK
  refine ⟨n,hn,hn',_,split_card i (by omega) hn,hK,?_⟩
  intro t ht C
  obtain ⟨hx,hf⟩ := segment_realized i hd hm hp hpq hn hn' hb hK hl hk hs he he' ht
  exact ⟨hx,support_finite hm hn'.le i _ _ _,segment_generates hji hm hn'.le hK' hv ht,hf,
    fun h => segment_pattern hm hn'.le hK' hv ⟨ht.1,h⟩ i⟩

#print axioms realize_line
#print axioms segment_realized
#print axioms rational_segment
end Paper1.RankPhase
end
