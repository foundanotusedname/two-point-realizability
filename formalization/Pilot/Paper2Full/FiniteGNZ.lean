import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Paper 2, finite-volume insertion and canonical deletion.
The one-body factor includes the exterior. Each unordered pair contributes
once. The ordered-tuple formulas count occurrences even on the diagonal. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Paper2.FiniteGNZ
set_option maxHeartbeats 1200000
universe w
variable {E : Type w} {n : ℕ} {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

def rest (i : Fin (n+1)) (x : Fin (n+1) → E) : Fin n → E := fun j => x (i.succAbove j)

def pairs (K : E → E → ℝ≥0∞) (x : Fin n → E) : ℝ≥0∞ :=
  ∏ i, ∏ j, if i < j then K (x i) (x j) else 1

def weight (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (x : Fin n → E) : ℝ≥0∞ :=
  (∏ i, u (x i)) * pairs K x

def insertion (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (a : E) (y : Fin n → E) : ℝ≥0∞ :=
  u a * ∏ j, K a (y j)

theorem pairs_split (hs : ∀ a b, K a b = K b a) (i : Fin (n+1)) (x : Fin (n+1) → E) :
    pairs K x = (∏ j, K (x i) (rest i x j)) * pairs K (rest i x) := by
  let p := fun j k : Fin (n+1) => if j < k then K (x j) (x k) else 1
  have row (j : Fin n) : (∏ k, p (i.succAbove j) k) =
      p (i.succAbove j) i * ∏ k : Fin n, p (i.succAbove j) (i.succAbove k) :=
    Fin.prod_univ_succAbove (p (i.succAbove j)) i
  have cross (j : Fin n) : p i (i.succAbove j) * p (i.succAbove j) i = K (x i) (rest i x j) := by
    rcases lt_or_gt_of_ne (Fin.ne_succAbove i j) with h|h
    · simp [p,rest,h,not_lt.mpr h.le]
    · simp [p,rest,h,not_lt.mpr h.le,hs (x (i.succAbove j)) (x i)]
  change (∏ j, ∏ k, p j k) = _
  rw [Fin.prod_univ_succAbove (fun j => ∏ k, p j k) i,Fin.prod_univ_succAbove (p i) i,
    show p i i = 1 by simp [p],one_mul]
  simp_rw [row]
  rw [Finset.prod_mul_distrib,← mul_assoc,← Finset.prod_mul_distrib]
  simp_rw [cross]
  simp only [p,Fin.succAbove_lt_succAbove_iff,pairs,rest]

theorem weight_split (hs : ∀ a b, K a b = K b a) (i : Fin (n+1)) (x : Fin (n+1) → E) :
    weight u K x = weight u K (rest i x) * insertion u K (x i) (rest i x) := by
  unfold weight insertion
  rw [Fin.prod_univ_succAbove (fun j => u (x j)) i,pairs_split hs i x]
  unfold rest
  ac_rfl

/-- In particular the noninteracting specification has unit density. -/
theorem free_weight (x : Fin n → E) : weight (fun _ => 1) (fun _ _ => 1) x = 1 := by
  simp [weight,pairs]

variable [MeasurableSpace E]

theorem weight_meas (hu : Measurable u) (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun x : Fin n → E => weight u K x) := by
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun i _ => hu.comp (measurable_pi_apply i)
  unfold pairs
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h]
    have hm : Measurable (fun x : Fin n → E => (x i,x j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hK.comp hm
  · simp only [if_neg h]
    exact measurable_const

theorem insertion_meas (hu : Measurable u) (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun z : E × (Fin n → E) => insertion u K z.1 z.2) := by
  exact (hu.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ => hK.comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))

abbrev tuples (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)
variable (μ : Measure E) [SigmaFinite μ]

theorem remove_preserving (i : Fin (n+1)) :
    MeasurePreserving (fun x : Fin (n+1) → E => (x i,rest i x)) (tuples μ (n+1))
      (μ.prod (tuples μ n)) :=
  measurePreserving_piFinSuccAbove (α:=fun _ => E) (fun _ => μ) i

theorem fixed_count_prod (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) {F : E × (Fin n → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, weight u K x * ∑ i, F (x i,rest i x) ∂tuples μ (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ z, weight u K z.2 * (insertion u K z.1 z.2 * F z)
        ∂μ.prod (tuples μ n) := by
  let G (z : E × (Fin n → E)) := weight u K z.2 * (insertion u K z.1 z.2 * F z)
  have hg : Measurable G := ((weight_meas hu hK n).comp measurable_snd).mul
    ((insertion_meas hu hK n).mul hF)
  have he (x : Fin (n+1) → E) : weight u K x * ∑ i, F (x i,rest i x) =
      ∑ i, G (x i,rest i x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight_split hs i x,mul_assoc]
  have hi (i : Fin (n+1)) : (∫⁻ x, G (x i,rest i x) ∂tuples μ (n+1)) =
      ∫⁻ z, G z ∂μ.prod (tuples μ n) := (remove_preserving μ i).lintegral_comp hg
  simp_rw [he]
  have hm (i : Fin (n+1)) : Measurable (fun x => G (x i,rest i x)) :=
    hg.comp (remove_preserving μ i).measurable
  rw [lintegral_finset_sum _ (fun i _ => hm i)]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem fixed_count (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) {F : E × (Fin n → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, weight u K x * ∑ i, F (x i,rest i x) ∂tuples μ (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ a, ∫⁻ y, weight u K y * (insertion u K a y * F (a,y))
        ∂tuples μ n ∂μ := by
  rw [fixed_count_prod μ hu hK hs hF]
  exact congrArg (fun v : ℝ≥0∞ => (↑(n+1) : ℝ≥0∞) * v) (lintegral_prod _
    (((weight_meas hu hK n).comp measurable_snd).mul ((insertion_meas hu hK n).mul hF)).aemeasurable)

/-- Cancellation is only used in the canonical formula, on the full-measure
set where the deleted point has finite energy. -/
theorem canonical_delete (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) {F : E × (Fin n → E) → ℝ≥0∞} (hF : Measurable F)
    (hp : ∀ᵐ z ∂μ.prod (tuples μ n), insertion u K z.1 z.2 ≠ 0 ∧ insertion u K z.1 z.2 ≠ ∞) :
    (∫⁻ x, weight u K x * ∑ i, (insertion u K (x i) (rest i x))⁻¹ * F (x i,rest i x)
        ∂tuples μ (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ a, ∫⁻ y, weight u K y * F (a,y) ∂tuples μ n ∂μ := by
  have hg := (insertion_meas hu hK n).inv.mul hF
  refine (fixed_count_prod μ hu hK hs hg).trans ?_
  apply congrArg (fun v : ℝ≥0∞ => (↑(n+1) : ℝ≥0∞) * v)
  refine Eq.trans ?_ (lintegral_prod (fun z : E × (Fin n → E) => weight u K z.2 * F z)
    (((weight_meas hu hK n).comp measurable_snd).mul hF).aemeasurable)
  apply lintegral_congr_ae
  filter_upwards [hp] with z hz
  exact congrArg (fun v => weight u K z.2 * v) (ENNReal.mul_inv_cancel_left hz.1 hz.2)

def coeff (z : ℝ≥0∞) (n : ℕ) := z^n / (n.factorial : ℝ≥0∞)

theorem coeff_succ (z : ℝ≥0∞) (n : ℕ) :
    coeff z (n+1) * (↑(n+1) : ℝ≥0∞) = coeff z n * z := by
  have h0 : (↑(n+1) : ℝ≥0∞) ≠ 0 := by positivity
  have ht : (↑(n+1) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  unfold coeff
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,div_eq_mul_inv,div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  calc
    _ = (z^n * (n.factorial : ℝ≥0∞)⁻¹ * z) * ((↑(n+1) : ℝ≥0∞) * (↑(n+1) : ℝ≥0∞)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 ht,mul_one]

def deleted (F : ∀ n : ℕ, E × (Fin n → E) → ℝ≥0∞) : (n : ℕ) → (Fin n → E) → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => ∑ i, F n (x i,rest i x)

/-- The grand canonical GNZ identity before the common normalization.
No positivity, boundedness or integrability assumption is made on the test. -/
theorem grand_gnz (z : ℝ≥0∞) (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) {F : ∀ n : ℕ, E × (Fin n → E) → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) :
    (∑' n, coeff z n * ∫⁻ x, weight u K x * deleted F n x ∂tuples μ n) =
      ∫⁻ a, ∑' n, coeff z n * ∫⁻ y, weight u K y * (z * insertion u K a y * F n (a,y))
        ∂tuples μ n ∂μ := by
  let L (n : ℕ) := coeff z n * ∫⁻ x, weight u K x * deleted F n x ∂tuples μ n
  have shift : (∑' n, L n) = ∑' n, L (n+1) := by
    have he : (∑' n, L n) = L 0 + ∑' n, L (n+1) := tsum_eq_zero_add' ENNReal.summable
    simpa only [show L 0 = 0 by simp [L,deleted],zero_add] using he
  let G (n : ℕ) (v : E × (Fin n → E)) := weight u K v.2 * (insertion u K v.1 v.2 * F n v)
  have hg (n : ℕ) : Measurable (G n) := ((weight_meas hu hK n).comp measurable_snd).mul
    ((insertion_meas hu hK n).mul (hF n))
  have hm (n : ℕ) : Measurable (fun a => ∫⁻ y, G n (a,y) ∂tuples μ n) :=
    (hg n).lintegral_prod_right' (ν:=tuples μ n)
  have he (n : ℕ) (a : E) : (∫⁻ y, weight u K y * (z * insertion u K a y * F n (a,y))
      ∂tuples μ n) = z * ∫⁻ y, G n (a,y) ∂tuples μ n := by
    have hg' : Measurable (fun y => G n (a,y)) :=
      (hg n).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul z hg']
    apply lintegral_congr
    intro y
    dsimp only [G]
    ac_rfl
  refine shift.trans ?_
  simp_rw [he]
  rw [lintegral_tsum (fun n => (measurable_const.mul (measurable_const.mul (hm n))).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_const_mul _ (measurable_const.mul (hm n)),lintegral_const_mul _ (hm n)]
  unfold L
  simp only [deleted]
  rw [fixed_count μ hu hK hs (hF n),← mul_assoc,coeff_succ,mul_assoc]

/-- Select q distinct slots successively without replacement. At q = 0
there is one empty selection, including from the empty configuration. -/
def ordered : (q n : ℕ) → ((Fin q → E) → ℝ≥0∞) → (Fin n → E) → ℝ≥0∞
  | 0, _, F, _ => F Fin.elim0
  | _+1, 0, _, _ => 0
  | q+1, n+1, F, x => ∑ i, ordered q n (fun y => F (Fin.cons (x i) y)) (rest i x)

theorem cons_meas (q : ℕ) : Measurable (fun p : E × (Fin q → E) =>
    (Fin.cons p.1 p.2 : Fin (q+1) → E)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (@Prod.fst E (Fin q → E)))
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem ordered_meas {A : Type w} [MeasurableSpace A] (q n : ℕ)
    {F : A × (Fin q → E) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun p : A × (Fin n → E) => ordered q n (fun y => F (p.1,y)) p.2) := by
  induction q generalizing A n with
  | zero => exact hF.comp (measurable_fst.prodMk measurable_const)
  | succ q ih =>
    cases n with
    | zero => exact measurable_const
    | succ n =>
      simp only [ordered]
      refine Finset.measurable_sum _ fun i _ => ?_
      let f : (A × E) × (Fin q → E) → ℝ≥0∞ := fun p => F (p.1.1,Fin.cons p.1.2 p.2)
      have hf : Measurable f := hF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((cons_meas q).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      have hr : Measurable (rest (E:=E) i) := measurable_pi_lambda _ fun j =>
        measurable_pi_apply (i.succAbove j)
      have hm : Measurable (fun p : A × (Fin (n+1) → E) => ((p.1,p.2 i),rest i p.2)) :=
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).prodMk
          (hr.comp measurable_snd)
      exact (ih (A:=A × E) n hf).comp hm

omit [MeasurableSpace E] in
/-- Discard the factors belonging to slots not selected. -/
theorem ordered_drop (q n : ℕ) (f : E → ℝ≥0∞) (hf : ∀ a, f a ≤ 1)
    (F : (Fin q → E) → ℝ≥0∞) (x : Fin n → E) :
    (∏ i, f (x i)) * ordered q n F x ≤ ordered q n (fun y => (∏ j, f (y j))*F y) x := by
  induction q generalizing n with
  | zero =>
    simp only [ordered,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    exact mul_le_of_le_one_left' (Finset.prod_le_one' fun _ _ => hf _)
  | succ q ih =>
    cases n with
    | zero => simp [ordered]
    | succ n =>
      simp only [ordered,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fin.prod_univ_succAbove (fun j => f (x j)) i, mul_assoc]
      refine (mul_le_mul_left' (ih n (fun y => F (Fin.cons (x i) y)) (rest i x)) _).trans_eq ?_
      have hd : ∀ (k : ℕ) (g : (Fin k → E) → ℝ≥0∞) (m : ℕ) (v : Fin m → E) (c : ℝ≥0∞),
          c * ordered k m g v = ordered k m (fun y => c * g y) v := by
        intro k
        induction k with
        | zero => intros; rfl
        | succ k hk =>
          intro g m v c
          cases m with
          | zero => simp [ordered]
          | succ m => simp only [ordered,Finset.mul_sum,hk]
      rw [hd]
      refine congrArg (fun g => ordered q n g (rest i x)) (funext fun y => ?_)
      rw [Fin.prod_univ_succ (fun j => f ((Fin.cons (x i) y : Fin (q+1) → E) j))]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

/-- The common grand canonical normalizer and the ordered factorial statistic. -/
def partition (z : ℝ≥0∞) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) :=
  ∑' n, coeff z n * ∫⁻ x, weight u K x ∂tuples μ n

def moment (z : ℝ≥0∞) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (q : ℕ)
    (F : (Fin q → E) → ℝ≥0∞) :=
  ∑' n, coeff z n * ∫⁻ x, weight u K x * ordered q n F x ∂tuples μ n

theorem ordered_section_meas (q n : ℕ) {F : (Fin q → E) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x : Fin n → E => ordered q n F x) := by
  have ht : Measurable (fun p : (Fin n → E) × (Fin q → E) => F p.2) := hF.comp measurable_snd
  exact (ordered_meas q n ht).comp (measurable_id.prodMk measurable_id)

theorem pairs_meas (hK : Measurable (Function.uncurry K)) (q : ℕ) :
    Measurable (fun y : Fin q → E => pairs K y) := by
  simpa [weight] using weight_meas (u:=fun _ => 1) measurable_const hK q

omit [MeasurableSpace E] in
theorem pairs_cons (hs : ∀ a b, K a b = K b a) (a : E) (y : Fin n → E) :
    pairs K (Fin.cons a y : Fin (n+1) → E) = (∏ i, K a (y i)) * pairs K y := by
  have hr : rest 0 (Fin.cons a y : Fin (n+1) → E) = y := by
    funext i
    simp [rest]
  rw [pairs_split hs 0,hr,Fin.cons_zero]

theorem pair_integral (hK : Measurable (Function.uncurry K)) (hs : ∀ a b, K a b = K b a)
    {F : (Fin (n+1) → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ∫⁻ y, pairs K y * ((∏ j, K a (y j)) * F (Fin.cons a y)) ∂tuples μ n ∂μ) =
      ∫⁻ x, pairs K x * F x ∂tuples μ (n+1) := by
  let G (p : E × (Fin n → E)) := pairs K p.2 * ((∏ j, K p.1 (p.2 j)) * F (Fin.cons p.1 p.2))
  have hg : Measurable G := by
    have hp : Measurable (fun p : E × (Fin n → E) => ∏ j, K p.1 (p.2 j)) := by
      simpa [insertion] using insertion_meas (u:=fun _ => 1) measurable_const hK n
    exact ((pairs_meas hK n).comp measurable_snd).mul (hp.mul (hF.comp (cons_meas n)))
  refine (lintegral_prod G hg.aemeasurable).symm.trans (((remove_preserving μ 0).lintegral_comp hg).symm.trans ?_)
  apply lintegral_congr
  intro x
  have e : (Fin.cons (x 0) (rest 0 x) : Fin (n+1) → E) = x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [rest]
  dsimp only [G]
  rw [e,pairs_split hs 0 x]
  ac_rfl

/-- The q-point bound of eq:dom. The pair factor contains all interactions
between the selected particles, with no diagonal exclusion on the base measure. -/
theorem moment_bound (z : ℝ≥0∞) (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) (bu : ∀ a, u a ≤ 1) (bK : ∀ a b, K a b ≤ 1)
    (q : ℕ) {F : (Fin q → E) → ℝ≥0∞} (hF : Measurable F) :
    moment μ z u K q F ≤ partition μ z u K * z^q * ∫⁻ y, pairs K y * F y ∂tuples μ q := by
  induction q with
  | zero =>
    have he : (∫⁻ y, pairs K y * F y ∂tuples μ 0) = F Fin.elim0 := by
      have he' : (fun y : Fin 0 → E => pairs K y * F y) = fun _ => F Fin.elim0 := by
        funext y
        rw [Subsingleton.elim y Fin.elim0]
        simp [pairs]
      rw [he',lintegral_const]
      simp [tuples,Measure.pi_univ]
    rw [he,pow_zero,mul_one,moment,partition,← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro n
    simp only [ordered,lintegral_mul_const _ (weight_meas hu hK n),mul_assoc,le_refl]
  | succ q ih =>
    let R (n : ℕ) (p : E × (Fin n → E)) := ordered q n (fun y => F (Fin.cons p.1 y)) p.2
    have hr (n : ℕ) : Measurable (R n) := ordered_meas q n (hF.comp (cons_meas q))
    have hd (n : ℕ) (x : Fin n → E) : ordered (q+1) n F x = deleted R n x := by
      cases n <;> rfl
    let T (a : E) (y : Fin q → E) := (∏ j, K a (y j)) * F (Fin.cons a y)
    have ht (a : E) : Measurable (T a) := by
      have hk : Measurable (fun b => K a b) := hK.comp (measurable_const.prodMk measurable_id)
      have hcons : Measurable (fun y : Fin q → E => (Fin.cons a y : Fin (q+1) → E)) :=
        (cons_meas q).comp (measurable_const.prodMk measurable_id)
      exact (Finset.measurable_prod _ fun j _ => hk.comp (measurable_pi_apply j)).mul (hF.comp hcons)
    have hm : Measurable (fun a => ∫⁻ y, pairs K y * T a y ∂tuples μ q) := by
      have hp : Measurable (fun p : E × (Fin q → E) => ∏ j, K p.1 (p.2 j)) := by
        simpa [insertion] using insertion_meas (u:=fun _ => 1) measurable_const hK q
      have hg : Measurable (fun p : E × (Fin q → E) => pairs K p.2 * T p.1 p.2) :=
        ((pairs_meas hK q).comp measurable_snd).mul (hp.mul (hF.comp (cons_meas q)))
      exact hg.lintegral_prod_right'
    unfold moment
    simp_rw [hd]
    rw [grand_gnz μ z hu hK hs hr,← pair_integral μ hK hs hF]
    change _ ≤ _ * (∫⁻ a, ∫⁻ y, pairs K y * T a y ∂tuples μ q ∂μ)
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro a
    refine le_trans (b:=z * moment μ z u K q (T a)) ?_ ?_
    · rw [moment,← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      have hm' := (weight_meas hu hK n).mul (ordered_section_meas q n (ht a))
      rw [mul_left_comm z,← lintegral_const_mul _ hm']
      apply mul_le_mul_left'
      apply lintegral_mono
      intro x
      dsimp only
      rw [mul_left_comm z (weight u K x),mul_assoc z]
      apply mul_le_mul_left'
      apply mul_le_mul_left'
      unfold insertion
      rw [mul_assoc]
      exact (mul_le_of_le_one_left' (bu a)).trans
        (ordered_drop q n (K a) (bK a) (fun y => F (Fin.cons a y)) x)
    · exact (mul_le_mul_left' (ih (ht a)) z).trans_eq (by rw [pow_succ]; ac_rfl)

omit [SigmaFinite μ] in
/-- In finite volume the empty tuple contributes exactly one. -/
theorem partition_pos (z : ℝ≥0∞) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) :
    0 < partition μ z u K := by
  have he : coeff z 0 * (∫⁻ x, weight u K x ∂tuples μ 0) = 1 := by
    simp [coeff,weight,pairs,tuples,Measure.pi_univ]
  exact (show 0 < coeff z 0 * (∫⁻ x, weight u K x ∂tuples μ 0) by rw [he]; exact zero_lt_one).trans_le
    (ENNReal.le_tsum (f:=fun n => coeff z n * ∫⁻ x, weight u K x ∂tuples μ n) 0)

omit [MeasurableSpace E] in
theorem weight_le_one (bu : ∀ a, u a ≤ 1) (bK : ∀ a b, K a b ≤ 1) (x : Fin n → E) :
    weight u K x ≤ 1 := by
  unfold weight pairs
  apply (mul_le_of_le_one_left' (Finset.prod_le_one' fun _ _ => bu _)).trans
  refine Finset.prod_le_one' fun i _ => Finset.prod_le_one' fun j _ => ?_
  split_ifs
  · exact bK _ _
  · exact le_rfl

theorem partition_ne_top [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞)
    (bu : ∀ a, u a ≤ 1) (bK : ∀ a b, K a b ≤ 1) : partition μ z u K ≠ ∞ := by
  let r := z * μ Set.univ
  have hr : r ≠ ∞ := ENNReal.mul_ne_top hz (measure_ne_top _ _)
  have hs := Real.summable_pow_div_factorial r.toReal
  have hf : ENNReal.ofReal (∑' n : ℕ, r.toReal^n / n.factorial) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs] at hf
  refine ne_top_of_le_ne_top hf (ENNReal.tsum_le_tsum fun n => ?_)
  have h : (∫⁻ x, weight u K x ∂tuples μ n) ≤ (μ Set.univ)^n := by
    refine (lintegral_mono (g:=fun _ => 1) (fun x => weight_le_one bu bK x)).trans_eq ?_
    simp [tuples,Measure.pi_univ]
  apply (mul_le_mul_left' h (coeff z n)).trans_eq
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hr,ENNReal.ofReal_natCast,coeff]
  unfold r
  rw [mul_pow,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm]

def average (z : ℝ≥0∞) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (G : ∀ n : ℕ, (Fin n → E) → ℝ≥0∞) :=
  (partition μ z u K)⁻¹ * ∑' n, coeff z n * ∫⁻ x, weight u K x * G n x ∂tuples μ n

omit [SigmaFinite μ] in
theorem average_one {z : ℝ≥0∞} (hp : partition μ z u K ≠ ∞) :
    average μ z u K (fun _ _ => 1) = 1 := by
  simp only [average,mul_one]
  exact ENNReal.inv_mul_cancel (partition_pos μ z u K).ne' hp

/-- Normalized finite-box GNZ with a measurable nonnegative test on every
stratum. The finite normalizer is the only integrability hypothesis. -/
theorem gnz {z : ℝ≥0∞} (_hp : partition μ z u K ≠ ∞) (hu : Measurable u)
    (hK : Measurable (Function.uncurry K)) (hs : ∀ a b, K a b = K b a)
    {F : ∀ n : ℕ, E × (Fin n → E) → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) :
    average μ z u K (deleted F) =
      ∫⁻ a, average μ z u K (fun n y => z * insertion u K a y * F n (a,y)) ∂μ := by
  unfold average
  rw [grand_gnz μ z hu hK hs hF,lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (partition_pos μ z u K).ne')]

/-- Finite-box factorial moment domination at every order q, normalized. -/
theorem domination [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞)
    (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) (bu : ∀ a, u a ≤ 1) (bK : ∀ a b, K a b ≤ 1)
    (q : ℕ) {F : (Fin q → E) → ℝ≥0∞} (hF : Measurable F) :
    average μ z u K (fun n x => ordered q n F x) ≤ z^q * ∫⁻ y, pairs K y * F y ∂tuples μ q := by
  have hp := partition_ne_top μ hz bu bK
  refine (mul_le_mul_left' (moment_bound μ z hu hK hs bu bK q hF) (partition μ z u K)⁻¹).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel (partition_pos μ z u K).ne' hp,one_mul]

omit [MeasurableSpace E] in
/-- The number of ordered selections includes all labels with multiplicity. -/
theorem ordered_card (q n : ℕ) (x : Fin n → E) :
    ordered q n (fun _ => 1) x = (n.descFactorial q : ℝ≥0∞) := by
  induction q generalizing n with
  | zero => simp [ordered]
  | succ q ih =>
    cases n with
    | zero => simp [ordered,Nat.zero_descFactorial_succ]
    | succ n =>
      simp only [ordered,ih,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.succ_descFactorial_succ,Nat.cast_mul]

/-- The exterior Boltzmann factor can be taken outside the integral over
the remaining particles, even when it is zero or infinite. -/
theorem fixed_count_split (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) {F : E × (Fin n → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, weight u K x * ∑ i, F (x i,rest i x) ∂tuples μ (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ a, u a * ∫⁻ y, weight u K y * (∏ j, K a (y j)) * F (a,y)
        ∂tuples μ n ∂μ := by
  rw [fixed_count μ hu hK hs hF]
  apply congrArg (fun t : ℝ≥0∞ => (↑(n+1) : ℝ≥0∞) * t)
  apply lintegral_congr
  intro a
  have hk : Measurable (fun b => K a b) := hK.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun y : Fin n → E => weight u K y * (∏ j, K a (y j)) * F (a,y)) :=
    ((weight_meas hu hK n).mul (Finset.measurable_prod _ fun j _ =>
      hk.comp (measurable_pi_apply j))).mul (hF.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul _ hg]
  apply lintegral_congr
  intro y
  dsimp only [insertion]
  ac_rfl

/-- A.e. finiteness of the exterior and pair energies suffices for
cancellation of the insertion factor in the canonical deletion identity. -/
theorem insertion_ae (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (pu : ∀ᵐ a ∂μ, u a ≠ 0 ∧ u a ≠ ∞)
    (pK : ∀ᵐ v ∂μ.prod μ, K v.1 v.2 ≠ 0 ∧ K v.1 v.2 ≠ ∞) (n : ℕ) :
    ∀ᵐ z ∂μ.prod (tuples μ n), insertion u K z.1 z.2 ≠ 0 ∧ insertion u K z.1 z.2 ≠ ∞ := by
  have hm := insertion_meas hu hK n
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [pu,Measure.ae_ae_of_ae_prod pK] with a ha hk
    have he (i : Fin n) : ∀ᵐ y ∂tuples μ n, K a (y i) ≠ 0 ∧ K a (y i) ≠ ∞ :=
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ) (i:=i)).eventually hk
    filter_upwards [ae_all_iff.mpr he] with y hy
    exact ⟨mul_ne_zero ha.1 (Finset.prod_ne_zero_iff.mpr (fun i _ => (hy i).1)),
      ENNReal.mul_ne_top ha.2 (ENNReal.prod_ne_top (fun i _ => (hy i).2))⟩
  · exact (hm (measurableSet_singleton (0 : ℝ≥0∞)).compl).inter
      (hm (measurableSet_singleton (∞ : ℝ≥0∞)).compl)

/-- Nonempty normalized example on any finite box, with arbitrary finite activity. -/
theorem free_normalized [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞) :
    average μ z (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) = 1 :=
  average_one μ (partition_ne_top μ hz (fun _ => le_rfl) (fun _ _ => le_rfl))

/-- The disjoint union of the tuple spaces includes the empty tuple. -/
abbrev Box (E : Type w) := Σ n : ℕ, Fin n → E

theorem stratum_meas (n : ℕ) : Measurable (fun x : Fin n → E => (⟨n,x⟩ : Box E)) := by
  rw [measurable_iff_le_map]
  exact iInf_le (fun k : ℕ => MeasurableSpace.map (fun x : Fin k → E => (⟨k,x⟩ : Box E))
    inferInstance) n

theorem test_meas {G : ∀ n : ℕ, (Fin n → E) → ℝ≥0∞} (hg : ∀ n, Measurable (G n)) :
    Measurable (fun p : Box E => G p.1 p.2) := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro n
  rw [← measurable_iff_le_map,measurable_iff_comap_le,MeasurableSpace.comap_comp]
  exact (hg n).comap_le

/-- The finite Gibbs law as a countable sum of weighted measures. -/
def law (z : ℝ≥0∞) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) : Measure (Box E) :=
  (partition μ z u K)⁻¹ • Measure.sum (fun n : ℕ => coeff z n •
    ((tuples μ n).withDensity (weight u K)).map (Sigma.mk n))

omit [SigmaFinite μ] in
theorem law_integral (z : ℝ≥0∞) (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    {G : ∀ n : ℕ, (Fin n → E) → ℝ≥0∞} (hg : ∀ n, Measurable (G n)) :
    (∫⁻ p, G p.1 p.2 ∂law μ z u K) = average μ z u K G := by
  rw [law,lintegral_smul_measure,smul_eq_mul,lintegral_sum_measure,average]
  apply congrArg (fun t => (partition μ z u K)⁻¹ * t)
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_map (test_meas hg) (stratum_meas n)]
  change coeff z n * (∫⁻ x, G n x ∂(tuples μ n).withDensity (weight u K)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (weight_meas hu hK n) (hg n)]
  rfl

omit [SigmaFinite μ] in
theorem law_probability {z : ℝ≥0∞} (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hp : partition μ z u K ≠ ∞) : IsProbabilityMeasure (law μ z u K) := by
  constructor
  simpa using (law_integral μ z hu hK (G:=fun _ _ => 1) (fun _ => measurable_const)).trans
    (average_one μ hp)

theorem free_probability [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞) :
    IsProbabilityMeasure (law μ z (fun _ => 1) (fun _ _ => 1)) :=
  law_probability μ measurable_const measurable_const
    (partition_ne_top μ hz (fun _ => le_rfl) (fun _ _ => le_rfl))

/-- GNZ on the finite Gibbs probability space itself. -/
theorem law_gnz {z : ℝ≥0∞} (hp : partition μ z u K ≠ ∞) (hu : Measurable u)
    (hK : Measurable (Function.uncurry K)) (hs : ∀ a b, K a b = K b a)
    {F : ∀ n : ℕ, E × (Fin n → E) → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) :
    (∫⁻ x, deleted F x.1 x.2 ∂law μ z u K) =
      ∫⁻ a, ∫⁻ y, z * insertion u K a y.2 * F y.1 (a,y.2) ∂law μ z u K ∂μ := by
  have hd : ∀ n, Measurable (deleted F n) := by
    intro n
    cases n with
    | zero => exact measurable_const
    | succ n =>
      change Measurable (fun x : Fin (n+1) → E => ∑ i, F n (x i,rest i x))
      exact Finset.measurable_sum _ fun i _ => (hF n).comp (remove_preserving μ i).measurable
  rw [law_integral μ z hu hK hd,gnz μ hp hu hK hs hF]
  apply lintegral_congr
  intro a
  exact (law_integral μ z hu hK (G:=fun n y => z * insertion u K a y * F n (a,y))
    (fun n => (measurable_const.mul ((insertion_meas hu hK n).comp
      (measurable_const.prodMk measurable_id))).mul ((hF n).comp
        (measurable_const.prodMk measurable_id)))).symm

theorem law_domination [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞)
    (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a) (bu : ∀ a, u a ≤ 1) (bK : ∀ a b, K a b ≤ 1)
    (q : ℕ) {F : (Fin q → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ordered q x.1 F x.2 ∂law μ z u K) ≤ z^q * ∫⁻ y, pairs K y * F y ∂tuples μ q :=
  (law_integral μ z hu hK (G:=fun n x => ordered q n F x)
    (fun n => ordered_section_meas q n hF)).trans_le (domination μ hz hu hK hs bu bK q hF)
#print axioms rest
#print axioms pairs
#print axioms weight
#print axioms insertion
#print axioms pairs_split
#print axioms weight_split
#print axioms free_weight
#print axioms weight_meas
#print axioms insertion_meas
#print axioms tuples
#print axioms remove_preserving
#print axioms fixed_count_prod
#print axioms fixed_count
#print axioms canonical_delete
#print axioms coeff
#print axioms coeff_succ
#print axioms deleted
#print axioms grand_gnz
#print axioms ordered
#print axioms cons_meas
#print axioms ordered_meas
#print axioms ordered_drop
#print axioms partition
#print axioms moment
#print axioms ordered_section_meas
#print axioms pairs_meas
#print axioms pairs_cons
#print axioms pair_integral
#print axioms moment_bound
#print axioms partition_pos
#print axioms weight_le_one
#print axioms partition_ne_top
#print axioms average
#print axioms average_one
#print axioms gnz
#print axioms domination
#print axioms ordered_card
#print axioms fixed_count_split
#print axioms insertion_ae
#print axioms free_normalized
#print axioms Box
#print axioms stratum_meas
#print axioms test_meas
#print axioms law
#print axioms law_integral
#print axioms law_probability
#print axioms free_probability
#print axioms law_gnz
#print axioms law_domination
end Paper2.FiniteGNZ
end
