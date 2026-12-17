import Pilot.Paper1Tail.QuartetObserve

/-! A single window at a queried vertex covers the marks of all four possible starts.
The estimate is uniform in the positions of these starts. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Request
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000
variable {d K : ℕ} {r : ℝ}

def scan (hd : 0 < d) (K : ℕ) (v : Bool × Bool → Grid d) (ω : Fields d) : ℕ :=
  2 * Finset.univ.sup (fun p => reach hd K (ω.1.2 (v p)))

theorem scan_covers (hd : 0 < d) (K : ℕ) (v : Bool × Bool → Grid d) (ω : Fields d) (p : Bool × Bool) :
    reach hd K (ω.1.2 (v p)) + 1 ≤ scan hd K v ω := by
  have h := Finset.le_sup (f:=fun q => reach hd K (ω.1.2 (v q))) (Finset.mem_univ p)
  dsimp only at h
  have hp : 0 < reach hd K (ω.1.2 (v p)) := by unfold reach; omega
  unfold scan
  omega

theorem scan_meas (hd : 0 < d) (K : ℕ) (v : Bool × Bool → Grid d) : Measurable (scan hd K v) := by
  have h : Measurable (fun ω : Fields d => fun p => reach hd K (ω.1.2 (v p))) :=
    measurable_pi_lambda _ fun p => (reach_meas hd K).comp (mark_law (v p)).measurable
  exact (measurable_of_countable (fun f : Bool × Bool → ℕ => 2 * univ.sup f)).comp h

theorem scan_tail (hd : 0 < d) (K : ℕ) (v : Bool × Bool → Grid d) (hr : 0 ≤ r) :
    (source d).real {ω | r < (scan hd K v ω : ℝ)} ≤ 4 * ((K:ℝ)+1)*40^d/(1+r)^d := by
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  haveI : IsProbabilityMeasure (source d) := by infer_instance
  let E := fun p : Bool × Bool => {ω : Fields d | r/2 < (reach hd K (ω.1.2 (v p)):ℝ)}
  have hi : {ω : Fields d | r < (scan hd K v ω:ℝ)} ⊆ ⋃ p ∈ (univ : Finset (Bool × Bool)), E p := by
    intro ω hω
    obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup (s:=univ) univ_nonempty
      (fun q => reach hd K (ω.1.2 (v q)))
    change r < (scan hd K v ω:ℝ) at hω
    rw [scan,he] at hω
    push_cast at hω
    exact Set.mem_iUnion₂.mpr ⟨p,hp,show r/2 < (reach hd K (ω.1.2 (v p)):ℝ) by linarith⟩
  refine (measureReal_mono hi).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum (fun p _ => reach_tail hd K (v p) (by positivity : 0 ≤ r/2))).trans ?_
  rw [sum_const,card_univ,show Fintype.card (Bool × Bool) = 4 by decide,nsmul_eq_mul]
  push_cast
  have he : (40:ℝ)^d = 20^d*2^d := by rw [← mul_pow]; norm_num
  rw [← mul_div_assoc,he,div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r) (show 1+r ≤ 2*(1+r/2) by linarith) d
  rw [mul_pow] at hp
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*(((K:ℝ)+1)*20^d))).trans_eq (by ring)

#print axioms scan_covers
#print axioms scan_meas
#print axioms scan_tail
end Paper1Tail.Request
end
