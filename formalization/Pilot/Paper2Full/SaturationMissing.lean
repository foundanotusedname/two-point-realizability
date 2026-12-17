import Pilot.Paper2Full.SaturationStationary

/-! At the extremal intensity, every containing copy has a vanishing density
of holes along one deterministic sequence, even in windows enlarged by any
fixed radius. The proof does not select a random orientation or phase. -/
open Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1600000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ} {X : Set (Fin d → ℝ)}

def copySet (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) := (fun y => Q *ᵥ y + b) '' Template V

theorem copy_supported (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (hq : Qᵀ * Q = 1)
    (b : Fin d → ℝ) : supported V (copySet V Q b) := by
  rintro _ ⟨_,⟨t,i,hi,rfl⟩,rfl⟩ _ ⟨_,⟨s,j,hj,rfl⟩,rfl⟩ hne
  refine ⟨t-s,⟨i,j,?_⟩,?_,?_⟩
  · change tail t - tail s = _
    rw [hi,hj]
    rfl
  · intro h
    exact hne (by rw [sub_eq_zero.mp h])
  · rw [add_sub_add_right_eq_sub,← mulVec_sub,← pt_sub,sizeSq,dotProduct_mulVec,
      ← mulVec_transpose,mulVec_mulVec,hq,one_mulVec]
    rfl

theorem copy_finite [Nonempty (Fin d)] (hv : generic V) (hq : Qᵀ * Q = 1)
    (b : Fin d → ℝ) (R : ℝ) : (copySet V Q b ∩ closedBall 0 R).Finite := by
  obtain ⟨_,_,H⟩ := packing hv
  obtain ⟨n,hn⟩ := (radius_top.eventually (eventually_ge_atTop R)).exists
  exact (H _ (copy_supported _ hq b) n).1.subset
    (Set.inter_subset_inter_right _ (closedBall_subset_closedBall hn))

def missing (X Y : Set (Fin d → ℝ)) (n : ℕ) (r : ℝ) :=
  (Y \ X) ∩ closedBall 0 (radius n + r)

theorem missing_bound [Nonempty (Fin d)] (hv : generic V) (hq : Qᵀ * Q = 1)
    (ht : X ⊆ copySet V Q b) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((missing X (copySet V Q b) n r).ncard : ℝ) / (2 * radius n)^d ≤
      density V * (2 * (radius n + (r + radiusLoss (Q * basis V))))^d /
        (2 * radius n)^d - proportion X n := by
  let Y := copySet V Q b
  let W := Y ∩ closedBall 0 (radius n + r)
  have hf : W.Finite := copy_finite hv hq b _
  have hs : X ∩ cube d n ⊆ W := Set.inter_subset_inter ht
    (closedBall_subset_closedBall (le_add_of_nonneg_right hr))
  have ht' : missing X Y n r ⊆ W \ (X ∩ cube d n) :=
    fun _ hx => ⟨⟨hx.1.1,hx.2⟩,fun h => hx.1.2 h.1⟩
  have hle : ((missing X Y n r).ncard : ℝ) ≤ ((W \ (X ∩ cube d n)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard ht' hf.diff
  rw [Set.cast_ncard_sdiff hs hf] at hle
  have h0 := radius_pos n
  have hcard : (W.ncard : ℝ) ≤ density V * (2 * (radius n + r + radiusLoss (Q * basis V)))^d := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    refine template_count hv hq b _ (add_nonneg h0.le hr) ?_ ?_
    · intro x hx
      simpa only [mem_closedBall,dist_zero_right] using (hf.mem_toFinset.mp hx).2
    · intro x hx
      exact (hf.mem_toFinset.mp hx).1
  rw [proportion,← sub_div,← add_assoc (radius n)]
  exact div_le_div_of_nonneg_right (hle.trans (sub_le_sub_right hcard _)) (by positivity)

theorem missing_zero [Nonempty (Fin d)] (hv : generic V) (hq : Qᵀ * Q = 1)
    (ht : X ⊆ copySet V Q b) {k : ℕ → ℕ} (hk : StrictMono k)
    (hlim : Tendsto (fun i => proportion X (k i)) atTop (𝓝 (density V)))
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => ((missing X (copySet V Q b) (k i) r).ncard : ℝ) /
      (2 * radius (k i))^d) atTop (𝓝 0) := by
  have h := ((enlargement_limit d (density V) (r + radiusLoss (Q * basis V))).comp
    hk.tendsto_atTop).sub hlim
  rw [sub_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_
    (fun i => missing_bound hv hq ht (k i) hr)
  intro i
  have := radius_pos (k i)
  positivity

theorem saturation_copies [Nonempty (Fin d)] [Nonempty (Fin m)]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Measure (Fin d → ℝ)} (hv : generic V) (hZ : Measurable Z)
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Z ω).map (v + ·)) = P.map Z)
    (hsupp : ∀ᵐ ω ∂P, ∃ X, Z ω = Measure.count.restrict X ∧ supported V X)
    (he : intensity P Z = density V) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∃ X, Z ω = Measure.count.restrict X ∧
      (∃ Q b, Qᵀ * Q = 1 ∧ X ⊆ copySet V Q b) ∧
      ∀ Q b, Qᵀ * Q = 1 → X ⊆ copySet V Q b → ∀ r : ℝ, 0 ≤ r →
        Tendsto (fun i => ((missing X (copySet V Q b) (k i) r).ncard : ℝ) /
          (2 * radius (k i))^d) atTop (𝓝 0) := by
  obtain ⟨k,hk,hlim⟩ := ((saturation_intensity hv hZ hs hsupp).2 he).2
  obtain ⟨_,_,H⟩ := packing hv
  refine ⟨k,hk,?_⟩
  filter_upwards [hsupp,hlim] with ω hω hω'
  obtain ⟨X,hX,hD⟩ := hω
  have hf := fun n => (H _ hD n).1
  have ht : Tendsto (fun i => proportion X (k i)) atTop (𝓝 (density V)) := by
    refine hω'.congr' (Eventually.of_forall fun i => ?_)
    change empirical Z (k i) ω = proportion X (k i)
    rw [empirical,hX,counting_cube (hf _),ENNReal.toReal_natCast,proportion]
  have hp : 0 < density V := by
    have hm : 0 < m := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin m))
    exact div_pos (by exact_mod_cast hm) (abs_pos.mpr (prefix_invertible V hv).ne_zero)
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  have hfreq : ∃ᶠ n in atTop, c < proportion X n := by
    rw [frequently_atTop]
    intro N
    obtain ⟨i,hi,hi'⟩ := ((hk.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (ht.eventually (lt_mem_nhds hc'))).exists
    exact ⟨k i,hi,hi'⟩
  refine ⟨X,hX,containment_from_distances V hv X (abundant_of_cubes hf hc hfreq) hD,?_⟩
  intro Q b hq hsub r hr
  exact missing_zero hv hq hsub hk ht hr

#print axioms copy_supported
#print axioms copy_finite
#print axioms missing_bound
#print axioms missing_zero
#print axioms saturation_copies
end Paper2.Saturation
end
