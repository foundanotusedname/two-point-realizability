import Pilot.Paper1Phase.RankPhaseRealize
import Pilot.Paper1Phase.RankPhaseHessian
import Pilot.Paper1Phase.RankPhaseEnergy
import Pilot.Paper1Phase.RankPhaseFactor
import Pilot.Paper1Phase.RankPhaseObstruction

/-! Paper 1, Theorem on inverse filtering and cyclic factors, rational
segment. In particular the mixing and finitary classifications are about
existence among all stationary realizations of the given moments. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups Paper1.Closure.Spectral
open Paper1Phase.Spectral (inverseEnergy)
open scoped ENNReal Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1500000
variable {d m n p q K : ℕ} {v : ℝ}

theorem axis_window (i : Fin d) (k n : ℕ) : window n (k • axis d i.val) = sideWeight n k := by
  unfold window
  rw [Finset.prod_eq_single i]
  · simp [axis_eval]
  · intro j _ hj; simp [axis_eval,hj,sideWeight]
  · simp

theorem axis_block (i : Fin d) (k m : ℕ) : block i m (k • axis d i.val) = sideWeight m k := by
  have ha : axial i (k • axis d i.val) := by intro j hj; simp [axis_eval,hj]
  rw [block,if_pos ha]
  simp [axis_eval]

theorem endpoint_spectral (i : Fin d) (hm : 2 ≤ m) (hn : m ∣ n) (hs : m < n)
    (hK : K*m = n^d) (hk : m+2 ≤ K) (hv : 0 < v) :
    LineMoments i (segment i m n K v 0) (lineDensity m n K v) ∧
    inverseEnergy m (lineDensity m n K v) = ENNReal.ofReal (v/m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hN : n ≤ K*m := by rw [hK]; exact Nat.le_self_pow hd.ne' _
  have hK' : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hM : 0 < m := by omega
  have hp : 0 < n := by omega
  obtain ⟨l,rfl⟩ := hn
  have hl : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hL : (l:ℝ) ≤ K := by
    rw [mul_comm K] at hN
    exact_mod_cast (Nat.le_of_mul_le_mul_left hN hM)
  obtain ⟨hpos,he⟩ := line_energy hM hl hK' hL hv
  refine ⟨⟨line_continuous _ _ _ _,hpos,?_⟩,he⟩
  intro k
  rw [line_coefficient hM hp]
  simp only [segment,start,axis_block,axis_window,sub_zero,one_mul,zero_mul,add_zero]

theorem rational_phase (i j : Fin d) (hji : j ≠ i) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hp : 0 < p) (hpq : p < q) :
    let ρ := (p:ℝ)/q
    let v := ρ*(1-ρ)
    ∃ n : ℕ, m ∣ n ∧ m < n ∧
      ∃ K : ℕ, K*m = n^d ∧ m+2 ≤ K ∧
      LineMoments i (segment i m n K v 0) (lineDensity m n K v) ∧
      inverseEnergy m (lineDensity m n K v) = ENNReal.ofReal (v/m) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, let C := segment i m n K v t
      Hyperuniform ρ C ∧ (Function.support C).Finite ∧ AddSubgroup.closure (steps C) = ⊤ ∧
      (∀ h, h ∉ offsets d n → C h = 0) ∧ (hessian C (offsets d n)).PosDef ∧
      (MixingCovariance ρ C ↔ 0 < t) ∧ (FinitaryCovariance ρ C ↔ 0 < t) ∧
      (t ≤ 1/2 → ∀ h, (0 < C h ↔ 0 < block i m h) ∧
        (C h < 0 ↔ block i m h = 0 ∧ 0 < window n h) ∧
        (C h ≠ 0 ↔ 0 < window n h)) := by
  intro ρ v
  obtain ⟨n,hn,hs,K,hK,hk,H⟩ := rational_segment i j hji hd hm hp hpq
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hp) hq
  have hρ' : ρ < 1 := (div_lt_one hq).mpr (by exact_mod_cast hpq)
  have hv : 0 < v := mul_pos hρ (sub_pos.mpr hρ')
  obtain ⟨hl,he⟩ := endpoint_spectral i hm hn hs hK hk hv
  have hbad := obstruction i hm hρ hρ' hl he
  refine ⟨n,hn,hs,K,hK,hk,hl,he,?_⟩
  intro t ht C
  obtain ⟨hx,hf,hgen,hfin,hpat⟩ := H t ht
  have hmix (h : MixingCovariance ρ C) : 0 < t := by
    rcases ht.1.eq_or_lt with h0|h0
    · unfold C at h
      rw [← h0] at h
      exact (hbad h).elim
    · exact h0
  have hc : K = Fintype.card (Label i m n) := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m)
    (hK.trans (split_card i (by omega) hn).symm)
  have hpos : (∀ h, h ∉ offsets d n → C h = 0) ∧ (hessian C (offsets d n)).PosDef := by
    unfold C
    rw [hc]
    exact segment_posDef i hm hn hs (hc ▸ hk) hv ht
  exact ⟨hx,hf,hgen,hpos.1,hpos.2,⟨hmix,fun h => finitary_mixing (hfin h)⟩,
    ⟨fun h => hmix (finitary_mixing h),hfin⟩,hpat⟩

#print axioms axis_window
#print axioms axis_block
#print axioms endpoint_spectral
#print axioms rational_phase
end Paper1.RankPhase
end
