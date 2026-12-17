import Pilot.Paper2Full.PeriodEnvelope

/-!
# Window counts recovered from first-order compact tests

Continuous cutoffs around a closed window give measurable counts even
when individual points can lie on its boundary with positive probability.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2300000
variable {d Ω : Type} [Fintype d]

theorem one_test_sum (X : Set (d → ℝ))
    {C : Set (d → ℝ)} (hx : (X ∩ C).Finite) (f : (d → ℝ) → ℝ)
    (hf : ∀ x, x ∉ C → f x = 0) :
    observable (fun y : Fin 1 → d → ℝ => f (y 0)) X = ∑ x ∈ hx.toFinset, f x := by
  classical
  let e : (d → ℝ) ≃ (Fin 1 → d → ℝ) := {
    toFun := fun x _ => x
    invFun := fun y => y 0
    left_inv := fun _ => rfl
    right_inv := fun y => funext fun i => congrArg y (Subsingleton.elim _ _) }
  let G := fun y : Fin 1 → d → ℝ => if Function.Injective y ∧ (∀ i, y i ∈ X) then f (y 0) else 0
  have hstart : observable (fun y : Fin 1 → d → ℝ => f (y 0)) X = ∑' y, G y := by
    unfold observable
    apply tsum_congr
    intro y
    by_cases hp : Function.Injective y ∧ (∀ i, y i ∈ X)
    · simp only [G,if_pos hp]
    · simp only [G,if_neg hp]
  rw [hstart,← e.tsum_eq G]
  have he (x : d → ℝ) : G (e x) = if x ∈ X then f x else 0 := by
    have hi : Function.Injective (e x) := fun _ _ _ => Subsingleton.elim _ _
    have hm : (∀ i, e x i ∈ X) ↔ x ∈ X := ⟨fun h => h 0,fun h _ => h⟩
    simp only [G,hi,hm,true_and]
    rfl
  have hsum : (∑' x, G (e x)) = ∑ x ∈ hx.toFinset, G (e x) := by
    apply tsum_eq_sum
    intro x hn
    rw [he]
    split_ifs with h
    · exact hf x (fun hc => hn (hx.mem_toFinset.mpr ⟨h,hc⟩))
    · rfl
  rw [hsum]
  exact Finset.sum_congr rfl fun x hx' => (he x).trans (if_pos (hx.mem_toFinset.mp hx').1)

omit [Fintype d] in
theorem closed_window_mono {r R : ℝ} (hr : r ≤ R) : window d r ⊆ window d R :=
  fun _ hx i => (hx i).trans hr

theorem cutoff_sequence (d : Type) [Fintype d] (r : ℝ) :
    ∃ f : ℕ → (d → ℝ) → ℝ,
      (∀ n, Continuous (f n) ∧ HasCompactSupport (f n) ∧
        ∀ x, x ∉ window d (r+1) → f n x = 0) ∧
      ∀ x, ∀ᶠ n in atTop, f n x = (window d r).indicator (fun _ => (1 : ℝ)) x := by
  classical
  let R (n : ℕ) := r + 1 / ((n : ℝ)+1)
  have hR (n : ℕ) : r < R n ∧ R n ≤ r+1 := by
    unfold R
    constructor
    · exact lt_add_of_pos_right _ (by positivity)
    · exact add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (by simp : (1 : ℝ) ≤ (n : ℝ) + 1) |>.trans (by norm_num : (1 : ℝ) / 1 ≤ 1))
  let U (n : ℕ) := {x : d → ℝ | ∀ i, |x i| < R n}
  have ho (n : ℕ) : IsOpen (U n) := by
    simp only [U,setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  have hc (n : ℕ) := exists_continuous_one_zero_of_isCompact (compact_window (d := d) r)
    (ho n).isClosed_compl (disjoint_compl_right.mono_left (show window d r ⊆ U n from
      fun x hx i => (hx i).trans_lt (hR n).1))
  choose F hF hz hs hval using hc
  refine ⟨fun n => F n,fun n => ⟨(F n).continuous,hs n,?_⟩,?_⟩
  · intro x hx
    exact hz n (fun h => hx (fun i => (h i).le.trans (hR n).2))
  intro x
  by_cases hx : x ∈ window d r
  · rw [indicator_of_mem hx]
    exact Eventually.of_forall fun n => hF n hx
  · rw [indicator_of_not_mem hx]
    change ¬ ∀ i, |x i| ≤ r at hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    have ht : Tendsto R atTop (𝓝 r) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := r)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds (lt_of_not_ge hi))] with n hn
    exact hz n (fun h => not_lt_of_ge (le_of_lt hn) (h i))

variable [MeasurableSpace Ω]

theorem count_from_tests (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hm : ∀ f : (d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable (fun y : Fin 1 → d → ℝ => f (y 0)) (X z)))
    (r : ℝ) : Measurable (massAt X hx r) := by
  classical
  obtain ⟨f,hf,hl⟩ := cutoff_sequence d r
  apply measurable_of_tendsto_metrizable (fun n => hm (f n) (hf n).1 (hf n).2.1)
  apply tendsto_pi_nhds.mpr
  intro z
  let S := (hx z _ (compact_window (r+1))).toFinset
  have he : ∀ᶠ n in atTop, ∀ x ∈ S, f n x = (window d r).indicator (fun _ => (1 : ℝ)) x :=
    (eventually_all_finset S).mpr fun x _ => hl x
  have hw : S.filter (fun x => x ∈ window d r) = (hx z _ (compact_window r)).toFinset := by
    ext x
    simp only [S,Finset.mem_filter,Set.Finite.mem_toFinset,mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,closed_window_mono (le_add_of_nonneg_right
      zero_le_one) h.2⟩,h.2⟩⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  symm
  rw [one_test_sum (X z) (hx z _ (compact_window (r+1))) (f n) (hf n).2.2]
  change (∑ x ∈ S, f n x) = _
  rw [Finset.sum_congr rfl hn]
  simp only [Set.indicator,← Finset.sum_filter,hw,Finset.sum_const,nsmul_eq_mul,mul_one,massAt]

#print axioms count_from_tests
#print axioms one_test_sum
#print axioms closed_window_mono
#print axioms cutoff_sequence

end Paper2.Period
