import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Function
open scoped BigOperators

noncomputable section
namespace Paper1Phase.InverseFilter

def g (r : ℝ) := r * (1 - r)

theorem merge {a b : ℝ} (ha : 0 ≤ a) (hA : a < 1) (hb : 0 ≤ b) (hB : b < 1) :
    g (Int.fract (a + b)) ≤ g a + g b ∧
    (g (Int.fract (a + b)) = g a + g b ↔ a = 0 ∨ b = 0) := by
  by_cases h : a + b < 1
  · rw [Int.fract_eq_self.mpr ⟨add_nonneg ha hb,h⟩]
    unfold g
    constructor
    · nlinarith [mul_nonneg ha hb]
    · constructor
      · intro he
        exact mul_eq_zero.mp (show a * b = 0 by nlinarith)
      · rintro (rfl|rfl) <;> ring
  · rw [← Int.fract_sub_one (a + b), Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    unfold g
    have hs := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
    constructor
    · nlinarith
    · constructor
      · intro he
        exfalso
        nlinarith
      · rintro (rfl|rfl) <;> linarith

theorem merge_real (x y : ℝ) :
    g (Int.fract (x+y)) ≤ g (Int.fract x) + g (Int.fract y) ∧
    (g (Int.fract (x+y)) = g (Int.fract x) + g (Int.fract y) ↔
      Int.fract x = 0 ∨ Int.fract y = 0) := by
  have hm := merge (Int.fract_nonneg x) (Int.fract_lt_one x)
    (Int.fract_nonneg y) (Int.fract_lt_one y)
  have he : Int.fract (Int.fract x + Int.fract y) = Int.fract (x+y) := by
    rw [show Int.fract x + Int.fract y = (x+y) - ⌊x⌋ - ⌊y⌋ by
      unfold Int.fract
      ring, Int.fract_sub_intCast, Int.fract_sub_intCast]
  rwa [he] at hm

def slope (r : ℝ) := if r = 0 then 0 else 2*r - 1

def penalty (x : ℝ) := x^2 - slope (Int.fract x)*x

theorem lattice_estimate (x : ℝ) :
    g (Int.fract x) ≤ penalty x ∧ (penalty x = 0 → x = 0) := by
  by_cases h : Int.fract x = 0
  · simp [penalty,slope,h,g,sq_nonneg]
  · have hp : 0 ≤ ⌊x⌋ * (⌊x⌋ + 1) := by
      rcases le_or_gt 0 ⌊x⌋ with h' | h'
      · exact mul_nonneg h' (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos h'.le (by omega)
    have hR : 0 ≤ (⌊x⌋ : ℝ) * ((⌊x⌋ : ℝ) + 1) := by exact_mod_cast hp
    have hx : g (Int.fract x) ≤ penalty x := by
      rw [penalty, slope, if_neg h, g]
      unfold Int.fract
      nlinarith
    refine ⟨hx, fun he => ?_⟩
    exact False.elim (not_le_of_gt (mul_pos (lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h))
      (sub_pos.mpr (Int.fract_lt_one x))) (he ▸ hx : g (Int.fract x) ≤ 0))

theorem merge_many (s : Finset ℕ) (x : ℕ → ℝ) :
    g (Int.fract (∑ j ∈ s, x j)) ≤ ∑ j ∈ s, penalty (x j) := by
  induction s using Finset.induction_on with
  | empty => simp [g]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (merge_real _ _).1.trans (add_le_add (lattice_estimate _).1 ih)

theorem nonneg_penalty (x : ℝ) : 0 ≤ penalty x :=
  le_trans (mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le))
    (lattice_estimate x).1

theorem single_active {s : Finset ℕ} {x : ℕ → ℝ}
    (hne : Int.fract (∑ j ∈ s, x j) ≠ 0)
    (heq : g (Int.fract (∑ j ∈ s, x j)) = ∑ j ∈ s, penalty (x j)) :
    ∃! j, j ∈ s ∧ x j ≠ 0 := by
  have hs : ∃ j ∈ s, x j ≠ 0 := by
    by_contra! h
    simp [Finset.sum_eq_zero h] at hne
  obtain ⟨j,hj,hx⟩ := hs
  refine ⟨j, ⟨hj,hx⟩, ?_⟩
  rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add s (fun k => penalty (x k)) hj] at heq
  have h1 := merge_many (s.erase j) x
  have h2 := lattice_estimate (x j)
  have h3 := merge_real (∑ k ∈ s.erase j, x k) (x j)
  have h4 := h3.2.mp (by linarith [h2.1,h3.1])
  rcases h4 with h4|h4
  · have hz : ∑ k ∈ s.erase j, penalty (x k) = 0 := by
      have h5 := h3.1
      rw [h4, show g 0 = 0 by simp [g]] at h1 h5
      linarith [h2.1]
    rintro i ⟨hi,hi'⟩
    by_contra hij
    exact hi' ((lattice_estimate (x i)).2
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => nonneg_penalty _)).mp hz i
        (Finset.mem_erase.mpr ⟨hij,hi⟩)))
  · have h5 := h3.1
    rw [h4, show g 0 = 0 by simp [g]] at h5
    exact False.elim (hx (h2.2 (by linarith [nonneg_penalty (x j)])))

theorem fract_sum {φ : ℝ} (hp : 0 < φ) (hq : φ < 1) (n : ℤ) :
    Int.fract ((n : ℝ) - φ) = 1 - φ := by
  rw [show (n : ℝ) - φ = (1 - φ) - 1 + n by ring, Int.fract_add_intCast,
      Int.fract_sub_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} {G : Ω → ℝ} {X : Ω → ℤ} {m : ℕ} {φ : ℝ}

/-- A measurable representative of an invariant multiplier. -/
theorem slope_measurable : Measurable slope := by
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    ((measurable_const.mul measurable_id).sub measurable_const)

theorem slope_bound (x : ℝ) : ‖slope (Int.fract x)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, slope]
  split
  · simp
  · exact abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩

theorem lift_ae {P : Ω → Prop} (ht : MeasurePreserving T μ μ) (hp : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, P (T^[n] ω) := by
  exact ae_all_iff.mpr fun n => (ht.iterate n).quasiMeasurePreserving.ae hp

theorem invariant_fract (hint : ∀ᵐ ω ∂μ, ∃ k : ℤ, G (T^[m] ω) - G ω = k) :
    (fun ω => Int.fract (G ω)) ∘ T^[m] =ᵐ[μ] (fun ω => Int.fract (G ω)) := by
  filter_upwards [hint] with ω h
  obtain ⟨k,hk⟩ := h
  simp only [comp_apply, show G (T^[m] ω) = G ω + ↑k by linarith, Int.fract_add_intCast]

theorem ae_invariant_multiplier {f : Ω → ℝ} (ht : MeasurePreserving T μ μ)
    (hf : Measurable f) (hinv : f ∘ T =ᵐ[μ] f) :
    AEStronglyMeasurable[MeasurableSpace.invariants T] f μ := by
  let F := fun ω => limsup (fun n : ℕ => f (T^[n] ω)) atTop
  have hm : Measurable[MeasurableSpace.invariants T] F := by
    refine MeasurableSpace.measurable_invariants_dom.mpr ⟨?_, ?_⟩
    · exact Measurable.limsup (f := fun n ω => f (T^[n] ω))
        fun n => hf.comp (ht.iterate n).measurable
    · have hF : F ∘ T = F := by
        funext ω
        exact limsup_nat_add (fun n => f (T^[n] ω)) 1
      intro s _
      rw [hF]
  refine hm.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [lift_ae ht hinv] with ω hω
  have he : (fun n => f (T^[n] ω)) = (fun _ : ℕ => f ω) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => exact (show f (T^[n.succ] ω) = f (T^[n] ω) by
        rw [iterate_succ_apply']
        exact hω n).trans ih
  unfold F
  rw [he, limsup_const]

variable [IsProbabilityMeasure μ]

/-- The hypotheses on the inverse filter. Integer-valued data suffice, including binary data.
Only the zeroth conditional mean is used, since stationarity transports the integral. -/
structure Model (μ : Measure Ω) (T : Ω → Ω) (G : Ω → ℝ) (X : Ω → ℤ) (m : ℕ) (φ : ℝ) : Prop where
  mp : MeasurePreserving T μ μ
  pos : 0 < m
  low : 0 < φ
  high : φ < 1
  meas : Measurable G
  first : Integrable G μ
  second : Integrable (fun ω => G ω ^ 2) μ
  jump : ∀ᵐ ω ∂μ, ∃ k : ℤ, G (T^[m] ω) - G ω = k
  filter_eq : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range m, G (T^[j] ω) = (X ω : ℝ) - φ
  center : μ[G | MeasurableSpace.invariants (T^[m])] =ᵐ[μ] 0

variable (h : Model μ T G X m φ)
include h

theorem Model.penalty_integral :
    Integrable (fun ω => penalty (G ω)) μ ∧
    (∫ ω, penalty (G ω) ∂μ) = ∫ ω, G ω ^ 2 ∂μ := by
  let f := fun ω => slope (Int.fract (G ω))
  have hf : Measurable f := slope_measurable.comp h.meas.fract
  have hi : Integrable (f * G) μ := h.first.bdd_mul hf.aestronglyMeasurable ⟨1,fun ω => slope_bound _⟩
  have hinv : f ∘ T^[m] =ᵐ[μ] f := by
    filter_upwards [invariant_fract h.jump] with ω hω using congrArg slope hω
  have he := condExp_mul_of_aestronglyMeasurable_left
    (ae_invariant_multiplier (h.mp.iterate m) hf hinv) hi h.first
  have hz : (∫ ω, (f * G) ω ∂μ) = 0 := by
    rw [← integral_condExp (MeasurableSpace.invariants_le (T^[m])), integral_congr_ae he]
    have hz' : f * μ[G | MeasurableSpace.invariants (T^[m])] =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [h.center] with ω hω
      rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hz', integral_zero]
  refine ⟨h.second.sub hi, ?_⟩
  change (∫ ω, G ω ^ 2 - (f * G) ω ∂μ) = _
  rw [integral_sub h.second hi,hz,sub_zero]

def total (G : Ω → ℝ) (T : Ω → Ω) (m : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range m, penalty (G (T^[j] ω))

theorem Model.total_integral :
    Integrable (total G T m) μ ∧ (∫ ω, total G T m ω ∂μ) = m * (∫ ω, G ω ^ 2 ∂μ) := by
  have hi := h.penalty_integral
  have hj : ∀ j ∈ Finset.range m, Integrable (fun ω => penalty (G (T^[j] ω))) μ :=
    fun j _ => ((h.mp.iterate j).integrable_comp hi.1.aestronglyMeasurable).mpr hi.1
  refine ⟨integrable_finset_sum _ hj, ?_⟩
  unfold total
  rw [integral_finset_sum _ hj]
  have hz : ∀ j : ℕ, (∫ ω, penalty (G (T^[j] ω)) ∂μ) = ∫ ω, G ω ^ 2 ∂μ := by
    intro j
    have hmp := h.mp.iterate j
    have hme : AEStronglyMeasurable (fun ω => penalty (G ω)) (μ.map T^[j]) := by
      rw [hmp.map_eq]
      exact hi.1.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hme, hmp.map_eq, hi.2]
  simp [hz]

omit [IsProbabilityMeasure μ] in
theorem Model.total_bound : (fun _ => φ*(1-φ)) ≤ᵐ[μ] total G T m := by
  filter_upwards [h.filter_eq] with ω hω
  have hg := merge_many (Finset.range m) (fun j => G (T^[j] ω))
  rw [hω, fract_sum h.low h.high, show g (1-φ) = φ*(1-φ) by unfold g; ring] at hg
  exact hg

theorem Model.inverse_variance : φ*(1-φ)/m ≤ ∫ ω, G ω ^ 2 ∂μ := by
  have hi := integral_mono_ae (integrable_const _) h.total_integral.1 h.total_bound
  rw [h.total_integral.2] at hi
  rw [div_le_iff₀ (by exact_mod_cast h.pos : (0:ℝ) < m), mul_comm _ (m:ℝ)]
  simpa using hi

theorem Model.equality_phase (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) :
    ∀ᵐ ω ∂μ, ∃! j, j ∈ Finset.range m ∧ G (T^[j] ω) ≠ 0 := by
  have hp : (0:ℝ) < m := by exact_mod_cast h.pos
  have he' := (integral_eq_iff_of_ae_le (integrable_const _) h.total_integral.1 h.total_bound).mp
    (by rw [h.total_integral.2,he,mul_div_cancel₀ _ hp.ne']; simp)
  filter_upwards [he',h.filter_eq] with ω hω hf
  apply single_active (x := fun j => G (T^[j] ω))
  · rw [hf, fract_sum h.low h.high]
    exact (sub_pos.mpr h.high).ne'
  · rw [hf, fract_sum h.low h.high, show g (1-φ) = φ*(1-φ) by unfold g; ring]
    exact hω

theorem Model.ergodic_gap (herg : Ergodic (T^[m]) μ) :
    φ*(1-φ)/m + ((m:ℝ)-1)*(min φ (1-φ))^2/(m:ℝ)^2 ≤ ∫ ω, G ω ^ 2 ∂μ := by
  obtain ⟨r,hr⟩ := herg.ae_eq_const_of_ae_eq_comp₀ h.meas.fract.nullMeasurable
    (invariant_fract h.jump)
  obtain ⟨ω,hω,hF⟩ := ((lift_ae h.mp hr).and h.filter_eq).exists
  have h₀ : 0 ≤ r := by rw [← show Int.fract (G ω) = r from hω 0]; exact Int.fract_nonneg _
  have h₁ : r < 1 := by rw [← show Int.fract (G ω) = r from hω 0]; exact Int.fract_lt_one _
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  let n := X ω - ∑ j ∈ Finset.range m, ⌊G (T^[j] ω)⌋
  have hR : (m:ℝ)*r = n - φ := by
    calc
      _ = ∑ _j ∈ Finset.range m, r := by simp
      _ = ∑ j ∈ Finset.range m, Int.fract (G (T^[j] ω)) :=
        Finset.sum_congr rfl (fun j _ => (hω j).symm)
      _ = (n : ℝ) - φ := by
        simp only [Int.fract,Finset.sum_sub_distrib,hF,n,Int.cast_sub,Int.cast_sum]
        ring
  have hn : 0 < (n:ℝ) := by linarith [h.low,mul_nonneg hm.le h₀]
  have hn' : (n:ℝ) < (m:ℝ) + 1 := by nlinarith [h.high]
  have hnn : (0:ℤ) < n := by exact_mod_cast hn
  have hnm : n < (m:ℤ)+1 := by exact_mod_cast hn'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  have hn2 : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ (m:ℤ) by omega)
  let a := min φ (1-φ)
  have ha : a/m ≤ r :=
    (div_le_iff₀ hm).mpr (by linarith [show a ≤ 1-φ from min_le_right _ _])
  have hb : a/m ≤ 1-r :=
    (div_le_iff₀ hm).mpr (by linarith [show a ≤ φ from min_le_left _ _])
  have hv : φ*(1-φ) = a*(1-a) := by
    unfold a
    rcases le_total φ (1-φ) with hle|hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle]; ring
  have hg : g r ≤ ∫ ω, G ω ^ 2 ∂μ := by
    have hi : (fun _ => g r) ≤ᵐ[μ] (fun ω => penalty (G ω)) := by
      filter_upwards [hr] with x hx
      change Int.fract (G x) = r at hx
      rw [← hx]
      exact (lattice_estimate _).1
    have hj := integral_mono_ae (integrable_const _) h.penalty_integral.1 hi
    rw [h.penalty_integral.2] at hj
    simpa using hj
  change φ*(1-φ)/m + ((m:ℝ)-1)*a^2/(m:ℝ)^2 ≤ _
  rw [hv, show a*(1-a)/m + ((m:ℝ)-1)*a^2/(m:ℝ)^2 = g (a/m) by
    unfold g; field_simp; ring]
  exact (show g (a/m) ≤ g r by
    unfold g
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]).trans hg

omit h
def phase (T : Ω → Ω) (G : Ω → ℝ) (m : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range m, if G (T^[j] ω) = 0 then 0 else j

include h

omit [IsProbabilityMeasure μ] in
theorem Model.phase_meas : Measurable (phase T G m) := by
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_eq_fun (h.meas.comp (h.mp.iterate j).measurable)
    measurable_const) measurable_const measurable_const

theorem Model.phase_spec (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) :
    ∀ᵐ ω ∂μ, phase T G m ω < m ∧
      (∀ j < m, phase T G m ω = j ↔ G (T^[j] ω) ≠ 0) ∧
      Int.fract (G (T^[phase T G m ω] ω)) = 1 - φ := by
  filter_upwards [h.equality_phase he,h.filter_eq] with ω hω hf
  obtain ⟨j,⟨hj,hx⟩,hu⟩ := hω
  have hz : ∀ k ∈ Finset.range m, k ≠ j → G (T^[k] ω) = 0 := by
    intro k hk hne
    by_contra hn
    exact hne (hu k ⟨hk,hn⟩)
  have hJ : phase T G m ω = j := by
    unfold phase
    rw [Finset.sum_eq_single_of_mem j hj (fun k hk hne => if_pos (hz k hk hne)), if_neg hx]
  rw [hJ]
  refine ⟨Finset.mem_range.mp hj,fun k hk => ⟨?_,?_⟩,?_⟩
  · rintro rfl
    exact hx
  · exact fun hne => (hu k ⟨Finset.mem_range.mpr hk,hne⟩).symm
  · rw [Finset.sum_eq_single_of_mem j hj hz] at hf
    rw [hf,fract_sum h.low h.high]

theorem Model.phase_cycle (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) :
    ∀ᵐ ω ∂μ, phase T G m ω < m ∧
      (phase T G m (T ω) + 1) % m = phase T G m ω := by
  filter_upwards [h.phase_spec he,h.mp.quasiMeasurePreserving.ae (h.phase_spec he),
    invariant_fract h.jump] with ω hω ht hi
  refine ⟨hω.1,?_⟩
  have hk := ht.1
  have ha := (ht.2.1 _ hk).mp rfl
  by_cases hb : phase T G m (T ω) + 1 < m
  · rw [Nat.mod_eq_of_lt hb]
    exact ((hω.2.1 _ hb).mpr ha).symm
  · have heq : phase T G m (T ω) + 1 = m := by omega
    rw [heq,Nat.mod_self]
    apply ((hω.2.1 0 h.pos).mpr _).symm
    have hi' : Int.fract (G (T^[m] ω)) = Int.fract (G ω) := hi
    have hi'' := ht.2.2
    rw [← iterate_succ_apply, Nat.succ_eq_add_one, heq, hi'] at hi''
    intro hz
    change G ω = 0 at hz
    rw [hz,Int.fract_zero] at hi''
    linarith [h.high]

theorem Model.phase_uniform (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m)
    (j : ℕ) (hj : j < m) : μ.real {ω | phase T G m ω = j} = 1 / m := by
  let A := {ω | G ω ≠ 0}
  let B := fun k => {ω | phase T G m ω = k}
  have hA : MeasurableSet A := (measurableSet_eq_fun h.meas measurable_const).compl
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    h.phase_meas (measurableSet_singleton k)
  have hM : ∀ k < m, μ.real (B k) = μ.real A := by
    intro k hk
    have heq : B k =ᵐ[μ] T^[k] ⁻¹' A := by
      filter_upwards [h.phase_spec he] with ω hω
      exact propext (hω.2.1 k hk)
    unfold Measure.real
    rw [measure_congr heq, (h.mp.iterate k).measure_preimage hA.nullMeasurableSet]
  have hi : ∀ k ∈ Finset.range m, Integrable ((B k).indicator (1 : Ω → ℝ)) μ :=
    fun k _ => (integrable_const (1 : ℝ)).indicator (hB k)
  have hun : (fun ω => ∑ k ∈ Finset.range m, (B k).indicator (1 : Ω → ℝ) ω) =ᵐ[μ]
      (fun _ => 1) := by
    filter_upwards [h.phase_spec he] with ω hω
    rw [Finset.sum_eq_single_of_mem (phase T G m ω) (Finset.mem_range.mpr hω.1)]
    · exact Set.indicator_of_mem (show ω ∈ B (phase T G m ω) from rfl) _
    · exact fun k _ hk => Set.indicator_of_not_mem (show ω ∉ B k from Ne.symm hk) _
  have hh := integral_congr_ae hun
  rw [integral_finset_sum _ hi] at hh
  have hs : ∀ k ∈ Finset.range m, (∫ ω, (B k).indicator (1 : Ω → ℝ) ω ∂μ) = μ.real A :=
    fun k hk => (integral_indicator_one (hB k)).trans (hM k (Finset.mem_range.mp hk))
  rw [Finset.sum_congr rfl hs] at hh
  change μ.real (B j) = _
  rw [hM j hj, eq_div_iff (by exact_mod_cast h.pos.ne' : (m:ℝ) ≠ 0), mul_comm]
  simpa using hh

theorem Model.phase_iterates (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, phase T G m (T^[n] ω) < m ∧
      (phase T G m (T^[n] ω) + n) % m = phase T G m ω := by
  filter_upwards [lift_ae h.mp (h.phase_cycle he)] with ω hω
  intro n
  refine ⟨(hω n).1, ?_⟩
  induction n with
  | zero => exact Nat.mod_eq_of_lt (hω 0).1
  | succ n ih =>
    rw [iterate_succ_apply',add_comm n 1,← add_assoc,
      ← Nat.mod_add_mod,(hω n).2,ih]

theorem Model.not_mixing (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) (hm : 1 < m) :
    ∃ A : Set Ω, MeasurableSet A ∧
      ¬ Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n] ⁻¹' A))) atTop (nhds (μ.real A * μ.real A)) := by
  let A := {ω | phase T G m ω = 0}
  refine ⟨A,h.phase_meas (measurableSet_singleton 0),fun hmix => ?_⟩
  have heq (k : ℕ) : μ.real (A ∩ (T^[m*k] ⁻¹' A)) = μ.real A := by
    have hsets : (A ∩ (T^[m*k] ⁻¹' A) : Set Ω) =ᵐ[μ] A := by
      filter_upwards [h.phase_iterates he] with ω hω
      obtain ⟨hl,hs⟩ := hω (m*k)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl] at hs
      apply propext
      change (phase T G m ω = 0 ∧ phase T G m (T^[m*k] ω) = 0) ↔ phase T G m ω = 0
      rw [hs, and_self]
    exact congrArg ENNReal.toReal (measure_congr hsets)
  have hat : Tendsto (fun k : ℕ => m*k) atTop atTop := by
    simpa using (tendsto_id (α := ℕ) (x := atTop)).nsmul_atTop h.pos
  have hm' := hmix.comp hat
  simp only [comp_def,heq] at hm'
  have hx : μ.real A = μ.real A * μ.real A := tendsto_nhds_unique tendsto_const_nhds hm'
  have hz : μ.real A = 1/(m:ℝ) := h.phase_uniform he 0 h.pos
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  rw [hz] at hx
  field_simp at hx
  linarith

theorem Model.block_copy (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ j < m, G (T^[j] (T^[n] ω)) ≠ 0 →
      ∀ i ≤ j, X (T^[i] (T^[n] ω)) = X (T^[n] ω) := by
  filter_upwards [lift_ae h.mp (lift_ae h.mp ((h.equality_phase he).and h.filter_eq))] with ω hω
  intro n j hj hx i hi
  have hv (l : ℕ) (hl : l ≤ j) :
      (X (T^[l] (T^[n] ω)) : ℝ) - φ = G (T^[j] (T^[n] ω)) := by
    obtain ⟨hu,hf⟩ := hω n l
    have ht : j - l ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hll : T^[j-l] (T^[l] (T^[n] ω)) = T^[j] (T^[n] ω) := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hl]
    rw [← hf, Finset.sum_eq_single_of_mem (j-l) ht]
    · rw [hll]
    · intro k hk hne
      by_contra hne'
      exact hne (hu.unique ⟨hk,hne'⟩ ⟨ht,by rw [hll]; exact hx⟩)
  exact Int.cast_injective (α := ℝ) (sub_left_injective ((hv i hi).trans
    (hv 0 (Nat.zero_le _)).symm))

/-- Taking all translates at once gives the assertion for every parallel integer chain.
For a lattice action take ι to be the full countable translation group. -/
theorem Model.all_chains {ι : Type*} [Countable ι] (S : ι → Ω → Ω)
    (hS : ∀ a, MeasurePreserving (S a) μ μ)
    (he : (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) :
    ∀ᵐ ω ∂μ, ∀ a, ∀ n : ℕ, let x := T^[n] (S a ω)
      phase T G m x < m ∧
      (phase T G m (T x) + 1) % m = phase T G m x ∧
      (∀ j < m, Int.fract (G (T^[j] x)) ≠ 0 ↔ j = phase T G m x) ∧
      (phase T G m x = m-1 → ∀ i < m, X (T^[i] x) = X x) := by
  apply ae_all_iff.mpr
  intro a
  let P := fun x => phase T G m x < m ∧
      (phase T G m (T x) + 1) % m = phase T G m x ∧
      (∀ j < m, Int.fract (G (T^[j] x)) ≠ 0 ↔ j = phase T G m x) ∧
      (phase T G m x = m-1 → ∀ i < m, X (T^[i] x) = X x)
  exact (hS a).quasiMeasurePreserving.ae (p := fun y => ∀ n : ℕ, P (T^[n] y))
    (lift_ae (P := P) h.mp (by
      unfold P
      filter_upwards [h.phase_cycle he,h.phase_spec he,h.block_copy he] with x hc hs hb
      refine ⟨hc.1,hc.2,?_,?_⟩
      · intro j hj
        constructor
        · intro hr
          have hn : G (T^[j] x) ≠ 0 := by
            intro hz
            rw [hz,Int.fract_zero] at hr
            contradiction
          exact ((hs.2.1 j hj).mpr hn).symm
        · rintro rfl
          rw [hs.2.2]
          exact (sub_pos.mpr h.high).ne'
      · intro hz i hi
        have hp := h.pos
        have hx := (hs.2.1 (m-1) (by omega)).mp hz
        exact hb 0 (m-1) (by omega) hx i (by omega)))

#print axioms merge
#print axioms merge_real
#print axioms lattice_estimate
#print axioms merge_many
#print axioms nonneg_penalty
#print axioms single_active
#print axioms fract_sum
#print axioms slope_measurable
#print axioms slope_bound
#print axioms lift_ae
#print axioms invariant_fract
#print axioms ae_invariant_multiplier
#print axioms Model.penalty_integral
#print axioms Model.total_integral
#print axioms Model.total_bound
#print axioms Model.inverse_variance
#print axioms Model.equality_phase
#print axioms Model.ergodic_gap
#print axioms Model.phase_meas
#print axioms Model.phase_spec
#print axioms Model.phase_cycle
#print axioms Model.phase_uniform
#print axioms Model.phase_iterates
#print axioms Model.not_mixing
#print axioms Model.block_copy
#print axioms Model.all_chains

end Paper1Phase.InverseFilter
end

