import Pilot.Paper1Full.Conservation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Paper 1, Section 2. Weighted prediction errors, summable correlations,
and conservation for a fresh set of labels.
-/
open MeasureTheory Finset ProbabilityTheory Filter
open Paper1Full.Resampling Paper1Full.Prediction Paper1Full.Conservation
noncomputable section
namespace Paper1Full.RiskSummability
set_option maxHeartbeats 800000
variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
variable {d r : ℕ}

theorem box_mono {a b : ℕ} (hab : a ≤ b) : box d a ⊆ box d b := by
  intro x hx
  rw [box_mem] at *
  intro i
  specialize hx i
  omega

theorem box_cover (s : Finset (Grid d)) : ∃ n : ℕ, s ⊆ box d n := by
  refine ⟨s.sup (fun x => univ.sup fun i => (x i).natAbs), ?_⟩
  intro x hx
  apply (box_mem _).mpr
  intro i
  have hl := (le_sup (f := fun i => (x i).natAbs) (mem_univ i)).trans
    (le_sup (f := fun y : Grid d => univ.sup fun j => (y j).natAbs) hx)
  omega

theorem box_card (d n : ℕ) : (box d n).card = (2*n+1)^d := by
  have he : ((n:ℤ) + 1 + n).toNat = 2*n+1 := by omega
  simp [box, Fintype.card_piFinset,Int.card_Icc,he]

theorem shell_card (d r t : ℕ) (ht : 1 ≤ t) :
    (((box d (r+t+1) \ box d (r+t)).card : ℕ) : ℝ) ≤
      2*d*(2*(r:ℝ)+5)^(d-1) * (t:ℝ)^(d-1) := by
  rw [card_sdiff (box_mono (Nat.le_succ _)),
    Nat.cast_sub (card_le_card (box_mono (Nat.le_succ _))),box_card,box_card]
  push_cast
  let a := 2*((r:ℝ)+t+1)+1
  let b := 2*((r:ℝ)+t)+1
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : b ≤ a := by unfold a b; linarith
  have he : a-b=2 := by unfold a b; ring
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hu : a ≤ (2*(r:ℝ)+5)*t := by
    unfold a
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  refine (le_abs_self (a^d-b^d)).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
  rw [he,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_of_nonneg (hb.trans hab),
    abs_of_nonneg hb,max_eq_left hab,mul_assoc (2*(d:ℝ)),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb.trans hab) hu _) (by positivity)

/-- A bound away from a fixed finite input window suffices, including in dimension one. -/
theorem summable_shells (r : ℕ) (τ : ℕ → ℝ) (ht : ∀ i, 0 ≤ τ i)
    (hs : Summable (massTerm d τ)) (g : Grid d → ℝ)
    (hg : ∀ (x : Grid d) (t : ℕ), x ∉ box d (r+t) → |g x| ≤ τ t) :
    Summable g := by
  let C : ℝ := 2*d*(2*(r:ℝ)+5)^(d-1)
  let B := ∑ x ∈ box d (r+1), |g x|
  have hc : 0 ≤ C := by unfold C; positivity
  have hp (i : ℕ) : 0 ≤ massTerm d τ i := mul_nonneg (by positivity) (ht i)
  have hbound (n : ℕ) : (∑ x ∈ box d (r+n), |g x|) ≤
      B + C * ∑ i ∈ range n, massTerm d τ i := by
    induction n with
    | zero =>
      simp only [Nat.add_zero, range_zero, sum_empty, mul_zero,add_zero]
      exact sum_le_sum_of_subset_of_nonneg (box_mono (Nat.le_succ r)) fun _ _ _ => abs_nonneg _
    | succ n ih =>
      rw [← Nat.add_assoc, sum_range_succ, mul_add,← add_assoc]
      by_cases hn : n = 0
      · subst n
        simp only [Nat.add_zero,range_zero,sum_empty,mul_zero,add_zero]
        exact le_add_of_nonneg_right (mul_nonneg hc (hp 0))
      have hdiff : (∑ x ∈ box d (r+n+1) \ box d (r+n), |g x|) ≤ C * massTerm d τ n := by
        calc
          _ ≤ ∑ _ ∈ box d (r+n+1) \ box d (r+n), τ n :=
            sum_le_sum fun x hx => hg x n (mem_sdiff.mp hx).2
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul,massTerm,← mul_assoc]
            exact mul_le_mul_of_nonneg_right (shell_card d r n (by omega)) (ht n)
      rw [← sum_sdiff (box_mono (Nat.le_succ (r+n))) (f := fun x : Grid d => |g x|),add_comm]
      exact add_le_add ih hdiff
  apply Summable.of_abs
  apply summable_of_sum_le (c := B + C * ∑' i, massTerm d τ i) (fun x => abs_nonneg _)
  intro s
  obtain ⟨n,hn⟩ := box_cover s
  refine (sum_le_sum_of_subset_of_nonneg (hn.trans (box_mono (Nat.le_add_left n r)))
    (fun _ _ _ => abs_nonneg _)).trans ((hbound n).trans ?_)
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun i _ => hp i) hc) _

def errorRate (X : (Grid d → A) → Bool) (t : ℕ) := risk (iid μ (Grid d)) X (localInput A d t)

theorem summable_corr (f : (box d r → A) → ℝ) (hf : Measurable f)
    (h0 : (∫ ω, f ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (ha : ∀ ω, |f ω| ≤ 1) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hs : Summable (massTerm d (errorRate μ X))) :
    Summable (corr μ (fun ω => f (fun j => ω j.val)) (centeredX μ (readBit X))) :=
  summable_shells r (errorRate μ X) (risk_nonneg _ X (localInput A d)) hs _
    (corr_risk μ f hf h0 ha X hX)

theorem conserved_risk (f : (box d r → A) → ℝ) (hf : Measurable f)
    (h0 : (∫ ω, f ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (ha : ∀ ω, |f ω| ≤ 1) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      variance (total (readBit X) n) (iid μ (Grid d)) / (n:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X))) :
    ∑' h, corr μ (fun ω => f (fun j => ω j.val)) (centeredX μ (readBit X)) h = 0 :=
  conserved_test μ f hf h0 _ (read_meas X hX) ha (read_abs X) hu
    (summable_corr μ f hf h0 ha X hX hs)

/-- The pointwise map from an iid field preserves the relevant product law. -/
theorem iid_action {B I : Type} [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]
    (u : I → A → B) (hu : ∀ i, MeasurePreserving (u i) μ ν) :
    MeasurePreserving (fun ω : I → A => fun i => u i (ω i)) (iid μ I) (iid ν I) := by
  have hm := measurable_pi_lambda (fun ω : I → A => fun i => u i (ω i))
    (fun i => (hu i).measurable.comp (measurable_pi_apply i))
  refine ⟨hm,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet (fun i hi => ht i hi))]
  have he : (fun ω : I → A => fun i => u i (ω i)) ⁻¹' Set.pi (s : Set I) t =
      Set.pi (s : Set I) (fun i => u i ⁻¹' t i) := by ext ω; simp [Set.mem_pi]
  rw [he,Measure.infinitePi_pi _ (fun i hi => (hu i).measurable (ht i hi))]
  exact prod_congr rfl fun i hi => by
    rw [← Measure.map_apply (hu i).measurable (ht i hi),(hu i).map_eq]

abbrev paired (d : ℕ) := iid (μ.prod μ) (Grid d)

def first (ω : Grid d → A × A) : Grid d → A := fun i => (ω i).1

def flipAt (s : Finset (Grid d)) (i : Grid d) (z : A × A) :=
  if i ∈ s then Prod.swap z else z

def refresh (s : Finset (Grid d)) (ω : Grid d → A × A) (i : Grid d) := flipAt s i (ω i)

theorem first_law (d : ℕ) : MeasurePreserving first (paired μ d) (iid μ (Grid d)) := by
  apply iid_action _ _ (fun _ => Prod.fst)
  exact fun _ => ⟨measurable_fst, by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem flip_meas (s : Finset (Grid d)) (i : Grid d) : Measurable (flipAt (A:=A) s i) := by
  by_cases h : i ∈ s
  · rw [show flipAt (A:=A) s i = Prod.swap by ext z <;> simp [flipAt,h]]; exact measurable_swap
  · rw [show flipAt (A:=A) s i = id by ext z <;> simp [flipAt,h]]; exact measurable_id

theorem refresh_law (s : Finset (Grid d)) : MeasurePreserving (refresh s) (paired μ d) (paired μ d) := by
  apply iid_action _ _ (flipAt s)
  intro i
  refine ⟨flip_meas _ _,?_⟩
  by_cases h : i ∈ s
  · rw [show flipAt (A:=A) s i = Prod.swap by ext z <;> simp [flipAt,h],Measure.prod_swap]
  · rw [show flipAt (A:=A) s i = id by ext z <;> simp [flipAt,h],Measure.map_id]

omit [MeasurableSpace A] in
theorem refresh_twice (s : Finset (Grid d)) (ω : Grid d → A × A) :
    refresh s (refresh s ω) = ω := by
  ext i <;> by_cases hi : i ∈ s <;> simp [refresh,flipAt,hi]

theorem preserve_int {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    {ν : Measure B} {η : Measure C} {u : B → C} (hu : MeasurePreserving u ν η)
    (f : C → ℝ) (hf : Measurable f) : (∫ ω, f (u ω) ∂ν) = ∫ ω, f ω ∂η := by
  have h := integral_map (μ := ν) hu.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hu.map_eq] at h
  exact h.symm

theorem read_int (X : (Grid d → A) → Bool) (hX : Measurable X) :
    Integrable (readBit X) (iid μ (Grid d)) := by
  refine (integrable_const (1:ℝ)).mono' (read_meas _ hX).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact read_abs _ _

theorem first_risk (X : (Grid d → A) → Bool) (hX : Measurable X) (t : ℕ) :
    errorRate (μ.prod μ) (X ∘ first) t ≤ errorRate μ X t := by
  refine le_csInf ⟨_,fun _ => false,measurable_const,rfl⟩ ?_
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨g,hg,he⟩ := decoder Y hY
  have hm : Measurable Y := by
    rw [show Y = fun ω => g (fun j => ω j.val) from funext he]
    exact hg.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  have hs : MeasurableSet {ω | X ω ≠ Y ω} := by
    have ht : MeasurableSet {w : Bool × Bool | w.1 ≠ w.2} := (Set.toFinite _).measurableSet
    exact (hX.prodMk hm) ht
  have hl : Measurable[localInput (A × A) d t] (Y ∘ first) := by
    let q := fun z : box d t → A × A => g (fun j => (z j).1)
    have hq : Measurable q := hg.comp (measurable_pi_lambda _ (fun j => (measurable_pi_apply j).fst))
    intro s hs'
    exact ⟨q ⁻¹' s, hq hs', by ext ω; simp [q,first,he]⟩
  refine (risk_le _ _ (localInput (A × A) d) t hl).trans ?_
  exact ((first_law μ d).measureReal_preimage hs.nullMeasurableSet).le

theorem paired_hypotheses (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      variance (total (readBit X) n) (iid μ (Grid d)) / (n:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X))) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      variance (total (readBit (X ∘ first)) n) (paired μ d) / (n:ℝ)^d < ε) ∧
      Summable (massTerm d (errorRate (μ.prod μ) (X ∘ first))) := by
  constructor
  · have hm (n : ℕ) : Measurable (total (readBit X) n) := by
      unfold total
      exact Finset.measurable_sum _ fun i _ => (read_meas X hX).comp (shift_meas i)
    have he (n : ℕ) : variance (total (readBit (X ∘ first)) n) (paired μ d) =
        variance (total (readBit X) n) (iid μ (Grid d)) := by
      let F := total (readBit X) n
      let c := ∫ ω, F ω ∂iid μ (Grid d)
      have hf : Measurable F := hm n
      change variance (F ∘ first) (paired μ d) = variance F _
      rw [variance_eq_integral (hf.comp (first_law μ d).measurable).aemeasurable,
        variance_eq_integral hf.aemeasurable, Function.comp_def, preserve_int (first_law μ d) F hf]
      exact preserve_int (first_law μ d) (fun ω => (F ω-c)^2) ((hf.sub measurable_const).pow_const 2)
    simp_rw [he]
    exact hu
  · refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (risk_nonneg _ _ (localInput (A × A) d) i)) (fun i => ?_) hs
    exact mul_le_mul_of_nonneg_left (first_risk μ X hX i) (by positivity)

def changeAt (s : Finset (Grid d)) (X : (Grid d → A) → Bool) (x : Grid d)
    (ω : Grid d → A × A) :=
  readBit X (shift x (first ω)) - readBit X (shift x (first (refresh s ω)))

theorem observation_law (x : Grid d) :
    MeasurePreserving (shift x ∘ first) (paired μ d) (iid μ (Grid d)) := by
  have hm : MeasurePreserving (shift x) (iid μ (Grid d)) (iid μ (Grid d)) :=
    ⟨shift_meas _, injective_law μ _ (fun _ _ h => add_left_cancel h)⟩
  exact hm.comp (first_law μ d)

theorem change_int (s : Finset (Grid d)) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (x : Grid d) : Integrable (changeAt s X x) (paired μ d) := by
  have hm := observation_law μ x
  have hn := hm.comp (refresh_law μ s)
  refine (integrable_const (1+1:ℝ)).mono' (((read_meas X hX).comp hm.measurable).sub
    ((read_meas X hX).comp hn.measurable)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (read_abs X _) (read_abs X _))

theorem change_risk (s : Finset (Grid d)) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (x : Grid d) (t : ℕ) (hx : ∀ j : box d t, x+j.val ∉ s) :
    (∫ ω, ‖changeAt s X x ω‖ ∂paired μ d) ≤ 2 * errorRate μ X t := by
  rw [← div_le_iff₀' (show (0:ℝ) < 2 by norm_num)]
  refine le_csInf ⟨_,fun _ => false,measurable_const,rfl⟩ ?_
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨g,hg,he⟩ := decoder Y hY
  have hm : Measurable Y := by
    rw [show Y = fun ω => g (fun j => ω j.val) from funext he]
    exact hg.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  let E := {ω | X ω ≠ Y ω}
  have hs : MeasurableSet E := by
    have ht : MeasurableSet {w : Bool × Bool | w.1 ≠ w.2} := (Set.toFinite _).measurableSet
    exact (hX.prodMk hm) ht
  let a := shift x ∘ (first (A:=A))
  let b := a ∘ refresh s
  have ha : MeasurePreserving a (paired μ d) (iid μ (Grid d)) := observation_law μ x
  have hb : MeasurePreserving b (paired μ d) (iid μ (Grid d)) := ha.comp (refresh_law μ s)
  let ind := E.indicator (fun _ => (1:ℝ))
  have hi : Measurable ind := measurable_const.indicator hs
  have hh (u : (Grid d → A × A) → Grid d → A) (hu : Measurable u) :
      Integrable (fun ω => ind (u ω)) (paired μ d) := by
    refine (integrable_const (1:ℝ)).mono' (hi.comp hu).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [ind, Set.indicator]
    split <;> simp
  have hd (ω : Grid d → A) : |readBit X ω - readBit Y ω| ≤ ind ω := by
    unfold ind E readBit bit
    cases hx : X ω <;> cases hy : Y ω <;> simp [hx,hy]
  rw [div_le_iff₀' (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ ∫ ω, ind (a ω) + ind (b ω) ∂paired μ d := by
      refine integral_mono (change_int μ s X hX x).norm ((hh a ha.measurable).add (hh b hb.measurable)) ?_
      intro ω
      have hy : Y (a ω) = Y (b ω) := by
        rw [he,he]
        congr 1
        funext j
        simp [a,b,shift,first,refresh,flipAt,hx j]
      have hr : readBit Y (a ω) = readBit Y (b ω) := by unfold readBit; rw [hy]
      change ‖readBit X (a ω) - readBit X (b ω)‖ ≤ ind (a ω) + ind (b ω)
      rw [Real.norm_eq_abs]
      refine (abs_sub_le _ (readBit Y (a ω)) _).trans (add_le_add (hd _) ?_)
      rw [hr,abs_sub_comm]
      exact hd _
    _ = _ := by
      rw [integral_add (hh a ha.measurable) (hh b hb.measurable),preserve_int ha ind hi,
        preserve_int hb ind hi,← two_mul]
      unfold ind
      rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]

theorem change_sum (s : Finset (Grid d)) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hs : Summable (massTerm d (errorRate μ X))) :
    Summable (fun x => ∫ ω, ‖changeAt s X x ω‖ ∂paired μ d) := by
  obtain ⟨r,hr⟩ := box_cover s
  have hp (t : ℕ) : 0 ≤ 2*errorRate μ X t :=
    mul_nonneg (by norm_num) (risk_nonneg _ X (localInput A d) t)
  have h2 : Summable (massTerm d (fun t => 2 * errorRate μ X t)) := by
    apply (hs.mul_left 2).congr
    intro t
    simp only [massTerm]
    ring
  apply summable_shells r _ hp h2
  intro x t hx
  rw [abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  apply change_risk μ s X hX x t
  intro j hj
  apply hx
  apply (box_mem _).mpr
  intro i
  have h := (box_mem _).mp (hr hj) i
  have h' := (box_mem _).mp j.property i
  rw [Pi.add_apply] at h
  omega

/-- Absolute summability in the first moment gives almost sure summability
and an integrable total. -/
theorem tsum_integrable {Ω I : Type} [MeasurableSpace Ω] {ν : Measure Ω} [Countable I]
    (F : I → Ω → ℝ) (hi : ∀ x, Integrable (F x) ν)
    (hs : Summable (fun x => ∫ ω, ‖F x ω‖ ∂ν)) :
    (∀ᵐ ω ∂ν, Summable (fun x => ‖F x ω‖)) ∧ Integrable (fun ω => ∑' x, F x ω) ν := by
  have hm (i : I) : AEMeasurable (‖F i ·‖ₑ) ν := (hi i).1.enorm
  have he (i : I) : ∫⁻ a, ‖F i a‖ₑ ∂ν = ‖∫ a, ‖F i a‖ ∂ν‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun a ↦ abs_nonneg (F i a)))]
    simp only [coe_nnnorm, Real.norm_eq_abs]
  have ht : (∫⁻ a, ∑' i, ‖F i a‖ₑ ∂ν) ≠ ⊤ := by
    rw [lintegral_tsum hm,funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hs.abs
  have ha : ∀ᵐ ω ∂ν, Summable (fun x => ‖F x ω‖) := by
    refine (ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht).mono ?_
    intro ω hω
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun x => ‖F x ω‖₊)).mp hω.ne
  have hb : Integrable (fun ω => ∑' x, ‖F x ω‖) ν := by
    refine ⟨?_,?_⟩
    · change AEStronglyMeasurable (fun ω => ∑' x, (‖F x ω‖₊ : ℝ)) ν
      simp_rw [← NNReal.coe_tsum]
      rw [aestronglyMeasurable_iff_aemeasurable]
      apply AEMeasurable.coe_nnreal_real
      apply AEMeasurable.nnreal_tsum
      exact fun i => (hi i).1.nnnorm.aemeasurable
    · change (∫⁻ ω, ‖∑' x, (‖F x ω‖₊ : ℝ)‖ₑ ∂ν) < ⊤
      convert lt_top_iff_ne_top.mpr ht using 1
      apply lintegral_congr_ae
      simp_rw [← NNReal.coe_tsum, enorm_eq_nnnorm, NNReal.nnnorm_eq]
      filter_upwards [ha] with a ha'
      exact ENNReal.coe_tsum (NNReal.summable_coe.mp ha')
  refine ⟨ha,hb.mono' ?_ ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (f := fun s : Finset I => fun ω => ∑ x ∈ s, F x ω)
      (u := atTop) (fun s => s.aestronglyMeasurable_sum (fun i _ => (hi i).1)) ?_
    filter_upwards [ha] with ω hω
    exact hω.of_norm.hasSum
  · filter_upwards [ha] with ω hω
    exact norm_tsum_le_tsum_norm hω

/-- For a cylinder event, subtracting its transform under the label swap
produces a centered test on a single finite window. -/
theorem cylinder_test (s : Finset (Grid d)) (E : Set (Grid d → A × A))
    (hE : E ∈ measurableCylinders (fun _ => A × A)) :
    ∃ (r : ℕ) (f : (box d r → A × A) → ℝ), Measurable f ∧
      (∫ z, f z ∂Measure.pi (fun _ : box d r => μ.prod μ)) = 0 ∧
      (∀ z, |f z| ≤ 1) ∧ ∀ ω : Grid d → A × A,
        f (fun j => ω j.val) = E.indicator (fun _ => (1:ℝ)) ω -
          E.indicator (fun _ => (1:ℝ)) (refresh s ω) := by
  obtain ⟨t,T,hT,rfl⟩ := (mem_measurableCylinders E).mp hE
  obtain ⟨r,hr⟩ := box_cover t
  let u : t → box d r := fun i => ⟨i.val,hr i.property⟩
  let v := fun z : box d r → A × A => fun i : t => z (u i)
  let w := fun z : box d r → A × A => fun i : t => flipAt s i.val (z (u i))
  let I := T.indicator (fun _ => (1:ℝ))
  let f := fun z => I (v z) - I (w z)
  have hI : Measurable I := measurable_const.indicator hT
  have hv : Measurable v := measurable_pi_lambda _ (fun i => measurable_pi_apply (u i))
  have hw : Measurable w := measurable_pi_lambda _ (fun i => (flip_meas s i.val).comp (measurable_pi_apply (u i)))
  have hf : Measurable f := (hI.comp hv).sub (hI.comp hw)
  have hb (z : box d r → A × A) : |f z| ≤ 1 := by
    simp only [f,I,Set.indicator]
    split <;> split <;> norm_num
  let C := cylinder (α := fun _ : Grid d => A × A) t T
  have hc : MeasurableSet C := hT.cylinder t
  let J := C.indicator (fun _ => (1:ℝ))
  have hj : Measurable J := measurable_const.indicator hc
  have he (ω : Grid d → A × A) : f (fun j => ω j.val) = J ω - J (refresh s ω) := by
    simp only [f,I,J,C,Set.indicator,mem_cylinder]
    rfl
  refine ⟨r,f,hf,?_,hb,he⟩
  rw [← transfer (μ.prod μ) (I := Grid d) _ Subtype.val_injective f hf]
  simp_rw [he]
  have hi : Integrable J (paired μ d) := (integrable_const _).indicator hc
  have hk : Integrable (fun ω => J (refresh s ω)) (paired μ d) := by
    refine (integrable_const (1:ℝ)).mono' (hj.comp (refresh_law μ s).measurable).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [J,Set.indicator]
    split <;> simp
  rw [integral_sub hi hk,preserve_int (refresh_law μ s) J hj,sub_self]

/-- The integral of the change over an event is a cross-correlation with
the corresponding centered test. -/
theorem integral_change (s : Finset (Grid d)) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (E : Set (Grid d → A × A)) (hE : MeasurableSet E) (x : Grid d) :
    (∫ ω in E, changeAt s X x ω ∂paired μ d) =
      corr (μ.prod μ) (fun ω => E.indicator (fun _ => (1:ℝ)) ω -
        E.indicator (fun _ => (1:ℝ)) (refresh s ω))
        (centeredX (μ.prod μ) (readBit (X ∘ first))) x := by
  let c := mean (μ.prod μ) (readBit (X ∘ first))
  let G := fun ω => readBit X (shift x (first ω)) - c
  let R := refresh (A:=A) s
  let J := E.indicator (fun _ => (1:ℝ))
  have hr : MeasurePreserving R (paired μ d) (paired μ d) := refresh_law μ s
  have hj : Measurable J := measurable_const.indicator hE
  have hg : Measurable G := ((read_meas X hX).comp (observation_law μ x).measurable).sub measurable_const
  have hg' (ω : Grid d → A × A) : |G ω| ≤ 1+|c| :=
    (abs_sub _ _).trans (add_le_add (read_abs _ _) le_rfl)
  have hj' (ω : Grid d → A × A) : |J ω| ≤ 1 := by
    simp only [J,Set.indicator]
    split <;> simp
  have hi {U V : (Grid d → A × A) → Grid d → A × A} (hu : Measurable U) (hv : Measurable V) :
      Integrable (fun ω => J (U ω) * G (V ω)) (paired μ d) := by
    refine (integrable_const (1+|c|)).mono' ((hj.comp hu).mul (hg.comp hv)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hj' _)).trans (hg' _)
  have he : E.indicator (changeAt s X x) = fun ω => J ω * G ω - J ω * G (R ω) := by
    ext ω
    simp only [J,G,R,changeAt,Set.indicator]
    split <;> ring
  have ht := preserve_int hr (fun ω => J (R ω) * G ω) ((hj.comp hr.measurable).mul hg)
  have hinv (ω : Grid d → A × A) : R (R ω) = ω := refresh_twice s ω
  simp_rw [hinv] at ht
  rw [← integral_indicator hE,he]
  change _ = ∫ ω, (J ω - J (R ω)) * G ω ∂paired μ d
  simp_rw [sub_mul]
  have h1 : Integrable (fun ω => J ω * G ω) (paired μ d) := hi measurable_id measurable_id
  have h2 : Integrable (fun ω => J ω * G (R ω)) (paired μ d) := hi measurable_id hr.measurable
  have h3 : Integrable (fun ω => J (R ω) * G ω) (paired μ d) := hi hr.measurable measurable_id
  rw [integral_sub h1 h2, integral_sub h1 h3,ht]

/-- It is enough to test an integrable random variable against measurable cylinders. -/
theorem cylinders_zero {I B : Type} [MeasurableSpace B] {ν : Measure (I → B)}
    {F : (I → B) → ℝ} (hf : Integrable F ν)
    (ht : ∀ E ∈ measurableCylinders (fun _ : I => B), (∫ ω in E, F ω ∂ν) = 0) :
    ∀ᵐ ω ∂ν, F ω = 0 := by
  have h0 : (∫ ω, F ω ∂ν) = 0 := by
    rw [← setIntegral_univ]
    apply ht
    exact (mem_measurableCylinders _).mpr ⟨∅,Set.univ,MeasurableSet.univ,by ext; simp [mem_cylinder]⟩
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero (fun E hE _ => ?_)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => (∫ ω in s, F ω ∂ν) = 0)
    (generateFrom_measurableCylinders (α := fun _ : I => B)).symm
    isPiSystem_measurableCylinders ?_ ht ?_ ?_ E hE
  · simp
  · intro s hs ih
    have h := integral_add_compl hs hf
    rwa [ih,zero_add,h0] at h
  · intro s hd hm ih
    rw [integral_iUnion hm hd hf.integrableOn]
    simp_rw [ih,tsum_zero]

/-- Paper 1, equation (conserve). Each site carries two independent labels.
The first field supplies the original labels, and the second field supplies
the fresh labels on any given finite input set. -/
theorem resampling_conservation (s : Finset (Grid d)) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      variance (total (readBit X) n) (iid μ (Grid d)) / (n:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X))) :
    Summable (fun x => ∫ ω, ‖changeAt s X x ω‖ ∂paired μ d) ∧
      ∀ᵐ ω ∂paired μ d, Summable (fun x => ‖changeAt s X x ω‖) ∧
        (∑' x, changeAt s X x ω) = 0 := by
  have ha := change_sum μ s X hX hs
  have hi := change_int μ s X hX
  obtain ⟨hb,hc⟩ := tsum_integrable _ hi ha
  refine ⟨ha,hb.and (cylinders_zero hc ?_)⟩
  intro E hE
  have hm : MeasurableSet E := by
    obtain ⟨t,T,hT,rfl⟩ := (mem_measurableCylinders E).mp hE
    exact hT.cylinder _
  have ha' : Summable (fun x => ∫ ω in E, ‖changeAt s X x ω‖ ∂paired μ d) := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg (fun _ => norm_nonneg _)) ?_ ha
    intro x
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) (hi x).norm
  rw [← integral_tsum_of_summable_integral_norm (fun x => (hi x).mono_measure Measure.restrict_le_self) ha']
  obtain ⟨r,f,hf,h0,h1,he⟩ := cylinder_test μ s E hE
  obtain ⟨hu',hs'⟩ := paired_hypotheses μ X hX hu hs
  have he' := funext he
  simp_rw [integral_change μ s X hX E hm, ← he']
  exact conserved_risk (μ.prod μ) f hf h0 h1 _ (hX.comp (first_law μ d).measurable) hu' hs'

#print axioms box_mono
#print axioms box_cover
#print axioms box_card
#print axioms shell_card
#print axioms summable_shells
#print axioms summable_corr
#print axioms conserved_risk
#print axioms iid_action
#print axioms first_law
#print axioms flip_meas
#print axioms refresh_law
#print axioms refresh_twice
#print axioms preserve_int
#print axioms read_int
#print axioms first_risk
#print axioms paired_hypotheses
#print axioms observation_law
#print axioms change_int
#print axioms change_risk
#print axioms change_sum
#print axioms tsum_integrable
#print axioms cylinder_test
#print axioms integral_change
#print axioms cylinders_zero
#print axioms resampling_conservation

end Paper1Full.RiskSummability
