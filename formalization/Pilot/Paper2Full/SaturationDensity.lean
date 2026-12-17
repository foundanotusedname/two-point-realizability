import Pilot.Paper2Full.SaturationCells

/-! Deterministic part of saturation. Positive upper density in the
coordinate cubes implies abundance for Euclidean balls. For each such
configuration the geometric rigidity theorem supplies its own template copy. -/
open Set Matrix Metric Paper2.Period Filter
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1400000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} {X : Set (Fin d → ℝ)}

def radius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem radius_ge (n : ℕ) : 1 ≤ radius n := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem radius_pos (n : ℕ) : 0 < radius n := zero_lt_one.trans_le (radius_ge n)

theorem radius_top : Tendsto radius atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  exact le_add_of_nonneg_right zero_le_one

def cube (d n : ℕ) := closedBall (0 : Fin d → ℝ) (radius n)

def proportion (X : Set (Fin d → ℝ)) (n : ℕ) :=
  ((X ∩ cube d n).ncard : ℝ) / (2 * radius n)^d

theorem proportion_nonneg (X : Set (Fin d → ℝ)) (n : ℕ) : 0 ≤ proportion X n := by
  have := radius_pos n
  unfold proportion
  positivity

theorem abundant_of_cubes (hfin : ∀ n, (X ∩ cube d n).Finite) {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ n in atTop, c < proportion X n) : Abundant ((↑) : X → Fin d → ℝ) := by
  classical
  let D := (d : ℝ) + 1
  have hd : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd' : 0 < D := zero_lt_one.trans_le hd
  refine ⟨c * 2^d / D^d,by positivity,?_⟩
  intro N
  obtain ⟨n,hn,hN⟩ := (hfreq.and_eventually (radius_top.eventually (eventually_ge_atTop N))).exists
  let s := (hfin n).toFinset
  have hr := radius_pos n
  refine ⟨D * radius n,hN.trans (le_mul_of_one_le_left hr.le hd),s.subtype (· ∈ X),?_,?_⟩
  · have hs : s.filter (· ∈ X) = s := Finset.filter_true_of_mem fun x hx =>
      ((hfin n).mem_toFinset.mp hx).1
    rw [Finset.card_subtype,hs,mul_pow,← mul_assoc,div_mul_cancel₀ _ (ne_of_gt (pow_pos hd' d))]
    rw [proportion,Set.ncard_eq_toFinset_card _ (hfin n),lt_div_iff₀ (by positivity),
      mul_pow,← mul_assoc] at hn
    exact hn.le
  · intro x hx
    have hx' := ((hfin n).mem_toFinset.mp (Finset.mem_subtype.mp hx)).2
    have hr' : ‖x.val‖ ≤ radius n := by simpa only [cube,mem_closedBall,dist_zero_right] using hx'
    apply (size_le_norm _).trans
    rw [mul_pow]
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hr' 2) (sq_nonneg _) (sq_nonneg _)
    unfold D
    nlinarith [Nat.cast_nonneg (α:=ℝ) d]

theorem enlargement_limit (d : ℕ) (a C : ℝ) :
    Tendsto (fun n => a * (2 * (radius n + C))^d / (2 * radius n)^d) atTop (𝓝 a) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=C)).div_atTop radius_top)).pow d
  have h' : Tendsto (fun n => a * (1 + C / radius n)^d) atTop (𝓝 a) := by
    simpa only [add_zero,one_pow,mul_one] using h.const_mul a
  apply h'.congr'
  filter_upwards with n
  rw [mul_div_assoc,← div_pow]
  have hr := radius_pos n
  rw [show 2 * (radius n + C) / (2 * radius n) = 1 + C / radius n by field_simp; ring]

theorem contained_envelope (hv : generic V)
    (hfin : ∀ n, (X ∩ cube d n).Finite)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hq : Qᵀ * Q = 1) {b : Fin d → ℝ}
    (ht : X ⊆ (fun y => Q *ᵥ y + b) '' Template V) (n : ℕ) :
    proportion X n ≤ density V * (2 * (radius n + radiusLoss (Q * basis V)))^d /
      (2 * radius n)^d := by
  have := radius_pos n
  rw [proportion,Set.ncard_eq_toFinset_card _ (hfin n)]
  refine div_le_div_of_nonneg_right (template_count hv hq b _ this.le ?_ ?_) (by positivity)
  · intro x hx
    simpa only [cube,mem_closedBall,dist_zero_right] using ((hfin n).mem_toFinset.mp hx).2
  · intro x hx
    exact ht ((hfin n).mem_toFinset.mp hx).1

theorem sample_limsup [Nonempty (Fin d)] [Nonempty (Fin m)] (hv : generic V)
    (hfin : ∀ n, (X ∩ cube d n).Finite)
    (hD : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Real.sqrt (sizeSq (x-y)) ∈ DistSet V) :
    limsup (proportion X) atTop ≤ density V := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (proportion_nonneg X)) hc'
  have hd : 0 ≤ density V := by unfold density; positivity
  obtain ⟨Q,b,hq,ht⟩ := containment_from_distances V hv X
    (abundant_of_cubes hfin (hd.trans_lt hc) hf) hD
  have he := enlargement_limit d (density V) (radiusLoss (Q * basis V))
  obtain ⟨n,hn,hn'⟩ := (hf.and_eventually (he.eventually (gt_mem_nhds hc))).exists
  exact (not_le.mpr (hn.trans_le (contained_envelope hv hfin hq ht n))) hn'.le

#print axioms radius_ge
#print axioms radius_pos
#print axioms radius_top
#print axioms proportion_nonneg
#print axioms abundant_of_cubes
#print axioms enlargement_limit
#print axioms contained_envelope
#print axioms sample_limsup
end Paper2.Saturation
end
