import Pilot.Paper2Full.IntervalLaw

/-! Hard exclusions at a fixed range disappear once every local pair has
positive probability. The one-site DLR equation forces each forbidden pair
to have zero mass even before the interaction weights are strictly positive. -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace Paper2.Lattice.Interval
variable {r : ℕ}

theorem forbidden_pair_null {μ : Measure Config} [IsProbabilityMeasure μ]
    {q : Weight r} (hd : DLR μ q) (i : Fin (r+1)) (a b : Bool)
    (hf : ∀ w : Word (r+1), w i = a → q w b = 0) :
    μ {ω | block r 0 ω i = a ∧ ω 1 = b} = 0 := by
  let S := {ω : Config | block r 0 ω i = a ∧ ω 1 = b}
  have hs : MeasurableSet S :=
    ((measurable_pi_apply (0-(r:ℤ)+i.val) : Measurable (fun ω : Config => ω _))
      (measurableSet_singleton a)).inter
    ((measurable_pi_apply 1 : Measurable (fun ω : Config => ω 1)) (measurableSet_singleton b))
  let f : Weight r := fun w t => if w i = a ∧ t = b then 1 else 0
  have hz (w : Word (r+1)) (t : Bool) : q w t * f w t = 0 := by
    unfold f
    split
    · next h => rw [h.2,hf w h.1,zero_mul]
    · exact mul_zero _
  have hpay : payoff [f] 0 = S.indicator (1 : Config → ℝ) := by
    funext ω
    simp [payoff,S,f,Set.indicator]
  have hpart (g : Word (r+1) → ℝ) (x : Word (r+1)) : part q [f] g x = 0 := by
    simp [part,step,binaryTransfer,hz]
  have hzero (x v : Word (r+1)) : μ (S ∩ boundary r 0 1 x v) = 0 := by
    have h := hd 0 [f] (by simp) Set.univ (outside_univ _ _) x v
    simp only [Set.univ_inter,List.length_cons,List.length_nil,hpart,zero_div,mul_zero,hpay,
      integral_indicator_one hs,Measure.real,Measure.restrict_apply hs] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top μ _)
  apply measure_mono_null (t := ⋃ x, ⋃ v, S ∩ boundary r 0 1 x v)
  · intro ω hω
    exact Set.mem_iUnion.mpr ⟨block r 0 ω,Set.mem_iUnion.mpr ⟨_,hω,rfl,rfl⟩⟩
  · exact measure_iUnion_null fun x => measure_iUnion_null (hzero x)

theorem hard_support {μ : Measure Config} [IsProbabilityMeasure μ]
    {u : Bool → ℝ} {J : Fin (r+1) → Bool → Bool → ℝ}
    (hu : ∀ b, 0 ≤ u b) (hJ : ∀ i a b, 0 ≤ J i a b)
    (hd : DLR μ (pairWeight u J))
    (hpos : ∀ i : Fin (r+1), ∀ a b : Bool, 0 < μ {ω | block r 0 ω i = a ∧ ω 1 = b}) :
    (∀ b, 0 < u b) ∧ (∀ i a b, 0 < J i a b) := by
  constructor
  · intro b
    refine (hu b).lt_of_ne fun h => (hpos 0 false b).ne' ?_
    exact forbidden_pair_null hd 0 false b fun w _ => by simp [pairWeight,← h]
  · intro i a b
    refine (hJ i a b).lt_of_ne fun h => (hpos i a b).ne' ?_
    apply forbidden_pair_null hd i a b
    intro w hw
    unfold pairWeight
    rw [prod_eq_zero (mem_univ i) (show J i (w i) b = 0 by rw [hw,← h]),mul_zero]

theorem eventually_supported_pairs (r : ℕ) {μ : ℕ → Measure Config}
    [∀ n, IsProbabilityMeasure (μ n)] (hs : ∀ n, stationary (μ n))
    {k : ℕ → ℝ} (hm : Tendsto (fun n => ∫ ω, spin (ω 0) ∂μ n) atTop (𝓝 0))
    (hc : ∀ j : ℕ, 0 < j → Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω j) ∂μ n)
      atTop (𝓝 (k j))) (hk : ∀ j, 0 < j → |k j| ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ i : Fin (r+1), ∀ a b : Bool,
      0 < μ n {ω | block r 0 ω i = a ∧ ω 1 = b} := by
  let d : Fin (r+1) → ℕ := fun i => r+1-i.val
  have hd (i) : 0 < d i := Nat.sub_pos_of_lt i.isLt
  have hmean (n : ℕ) (i : Fin (r+1)) :
      (∫ ω, spin (ω (d i)) ∂μ n) = ∫ ω, spin (ω 0) ∂μ n := by
    have ht := hs n (d i)
    have hm0 : Measurable (fun ω : Config => spin (ω 0)) :=
      (measurable_of_finite spin).comp (measurable_pi_apply _)
    have he := integral_map (μ := μ n) ht.measurable.aemeasurable hm0.aestronglyMeasurable
    rw [ht.map_eq] at he
    simpa [translate] using he.symm
  have he := all_pairs_eventually μ (fun ω => ω 0) (fun i ω => ω (d i))
    (measurable_pi_apply _) (fun _ => measurable_pi_apply _) (fun i => k (d i)) hm hmean
    (fun i => hc (d i) (hd i)) (fun i => hk (d i) (hd i))
  filter_upwards [he] with n hn
  intro i a b
  let t : ℤ := 0-r+i.val
  have ht : t+(d i:ℤ) = 1 := by unfold t d; omega
  have hs' : MeasurableSet {ω : Config | ω 0 = a ∧ ω (d i) = b} :=
    ((measurable_pi_apply 0 : Measurable (fun ω : Config => ω 0)) (measurableSet_singleton a)).inter
      ((measurable_pi_apply (d i : ℤ) : Measurable (fun ω : Config => ω (d i)))
        (measurableSet_singleton b))
  have hp := hn i a b
  rw [← (hs n t).map_eq,Measure.map_apply (hs n t).measurable hs'] at hp
  simpa only [Set.preimage_setOf_eq,translate,add_zero,ht] using hp

theorem eventually_positive_pairLaw {μ : ℕ → Measure Config}
    [∀ n, IsProbabilityMeasure (μ n)] (hlaw : ∀ n, pairLaw (μ n) r)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hm : Tendsto (fun n => ∫ ω, spin (ω 0) ∂μ n) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω 1) ∂μ n) atTop (𝓝 (-s/2)))
    (ht : ∀ j : ℕ, 2 ≤ j → Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω j) ∂μ n)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ (u : Bool → ℝ) (J : Fin (r+1) → Bool → Bool → ℝ),
      (∀ b, 0 < u b) ∧ (∀ i a b, 0 < J i a b) ∧ DLR (μ n) (pairWeight u J) := by
  let k : ℕ → ℝ := fun j => if j = 1 then -s/2 else 0
  have hc (j : ℕ) (hj : 0 < j) :
      Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω j) ∂μ n) atTop (𝓝 (k j)) := by
    by_cases h : j = 1
    · subst j
      simpa [k] using h1
    · simpa [k,h] using ht j (by omega)
  have hk (j : ℕ) (_ : 0 < j) : |k j| ≤ 1/2 := by
    unfold k
    split <;> rw [abs_le] <;> constructor <;> linarith
  filter_upwards [eventually_supported_pairs r (fun n => (hlaw n).1) hm hc hk] with n hn
  obtain ⟨u,J,hu,hJ,hd⟩ := (hlaw n).2
  obtain ⟨hu',hJ'⟩ := hard_support hu hJ hd hn
  exact ⟨u,J,hu',hJ',hd⟩

#print axioms eventually_positive_pairLaw
#print axioms forbidden_pair_null
#print axioms hard_support
#print axioms eventually_supported_pairs
end Paper2.Lattice.Interval
end
