import Pilot.Paper1Full.RiskSummability

/-!
Paper 1, Section 2. Periodization of the binary predictor.
We cover the torus by translated cubes, refreshing only the as yet
untouched sites of each cube. Each change has a genuine infinite iid lift.
-/
open MeasureTheory Finset ProbabilityTheory Filter
open Paper1Full.Resampling Paper1Full.Prediction Paper1Full.Conservation
open Paper1Full.RiskSummability
noncomputable section
namespace Paper1Full.TorusCoupling
set_option maxHeartbeats 800000
variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
variable {d r : ℕ}

def rad (r : ℕ) := (3*r+1)/2

theorem outer_shell (d r t : ℕ) (hr : 1 ≤ r) (ht : r ≤ t) :
    (((box d (rad r+t+1) \ box d (rad r+t)).card : ℕ) : ℝ) ≤
      2*d*12^(d-1) * (t:ℝ)^(d-1) := by
  rw [card_sdiff (box_mono (Nat.le_succ _)),
    Nat.cast_sub (card_le_card (box_mono (Nat.le_succ _))),box_card,box_card]
  push_cast
  let a := 2*((rad r:ℝ)+t+1)+1
  let b := 2*((rad r:ℝ)+t)+1
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : b ≤ a := by unfold a b; linarith
  have he : a-b=2 := by unfold a b; ring
  have hu : a ≤ 12*t := by
    unfold a
    exact_mod_cast (show 2*(rad r+t+1)+1 ≤ 12*t by unfold rad; omega)
  refine (le_abs_self (a^d-b^d)).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
  rw [he,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_of_nonneg (hb.trans hab),
    abs_of_nonneg hb,max_eq_left hab,mul_assoc (2*(d:ℝ)),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb.trans hab) hu _) (by positivity)

theorem tail_estimate (hr : 1 ≤ r) (τ : ℕ → ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (hs : Summable (massTerm d τ)) (f : Grid d → ℝ) (hf : Summable f)
    (hg : ∀ x t, x ∉ box d (rad r+t) → f x ≤ 2 * τ t) :
    (∑' x, f x) - ∑ x ∈ box d (rad r+r), f x ≤ 4*d*12^(d-1) * remainder d τ r := by
  let C : ℝ := 4*d*12^(d-1)
  have hstep (t : ℕ) (ht : r ≤ t) :
      (∑ x ∈ box d (rad r+t+1) \ box d (rad r+t), f x) ≤ C * massTerm d τ t := by
    calc
      _ ≤ ∑ _ ∈ box d (rad r+t+1) \ box d (rad r+t), 2*τ t :=
        sum_le_sum fun x hx => hg x t (mem_sdiff.mp hx).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (outer_shell d r t hr ht)
          (mul_nonneg (by norm_num) (hτ t))).trans ?_
        unfold C massTerm
        exact le_of_eq (by ring)
  have hb (t : ℕ) (ht : r ≤ t) :
      (∑ x ∈ box d (rad r+t), f x) - ∑ x ∈ box d (rad r+r), f x ≤
      C * ((∑ i ∈ range t, massTerm d τ i) - ∑ i ∈ range r, massTerm d τ i) := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [← Nat.add_assoc,← sum_sdiff (box_mono (Nat.le_succ (rad r+t))) (f := f),
        sum_range_succ]
      linarith [hstep t ht]
  have hp : Tendsto (fun t => box d (rad r+t)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    obtain ⟨n,hn⟩ := box_cover s
    filter_upwards [eventually_ge_atTop n] with t ht
    exact hn.trans (box_mono (by omega))
  exact le_of_tendsto_of_tendsto
    ((hf.hasSum.comp hp).sub_const _) ((hs.hasSum.tendsto_sum_nat.sub_const _).const_mul C)
    ((eventually_ge_atTop r).mono hb)

theorem conserved_integral {Ω I : Type} [MeasurableSpace Ω] {ν : Measure Ω} [Countable I]
    (F : I → Ω → ℝ) (hi : ∀ i, Integrable (F i) ν)
    (hs : Summable (fun i => ∫ ω, ‖F i ω‖ ∂ν))
    (hz : ∀ᵐ ω ∂ν, Summable (fun i => ‖F i ω‖) ∧ (∑' i, F i ω) = 0) (B : Finset I) :
    (∫ ω, ‖∑ i ∈ B, F i ω‖ ∂ν) ≤
      (∑' i, ∫ ω, ‖F i ω‖ ∂ν) - ∑ i ∈ B, ∫ ω, ‖F i ω‖ ∂ν := by
  have hn : Summable (fun i => ∫ ω, ‖‖F i ω‖‖ ∂ν) := by simpa using hs
  have hi' (i : I) := (hi i).norm
  have ht := (tsum_integrable (fun i ω => ‖F i ω‖) hi' hn).2
  rw [integral_tsum_of_summable_integral_norm hi' hn,
      ← integral_finset_sum B (fun i _ => hi' i),
      ← integral_sub ht (integrable_finset_sum B (fun i _ => hi' i))]
  apply integral_mono_ae (integrable_finset_sum B (fun i _ => hi i)).norm
    (ht.sub (integrable_finset_sum B (fun i _ => hi' i)))
  filter_upwards [hz] with ω hω
  obtain ⟨ha,hz'⟩ := hω
  simp only [Pi.sub_apply]
  have he := ha.of_norm.sum_add_tsum_compl (s:=B)
  rw [hz'] at he
  rw [← ha.sum_add_tsum_compl (s:=B), add_sub_cancel_left,
    eq_neg_of_add_eq_zero_left he, norm_neg]
  exact norm_tsum_le_tsum_norm (ha.subtype _)

theorem exterior (hr : 1 ≤ r) (s : Finset (Grid d)) (hsub : s ⊆ box d (rad r))
    (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      variance (total (readBit X) n) (iid μ (Grid d)) / (n:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X))) :
    (∫ ω, ‖∑ x ∈ box d (rad r+r), changeAt s X x ω‖ ∂paired μ d) ≤
      4*d*12^(d-1) * remainder d (errorRate μ X) r := by
  obtain ⟨ha,hz⟩ := resampling_conservation μ s X hX hu hs
  refine (conserved_integral _ (change_int μ s X hX) ha hz _).trans
    (tail_estimate hr _ (risk_nonneg _ X (localInput A d)) hs _ ha ?_)
  intro x t hx
  apply change_risk μ s X hX x t
  intro j hj
  apply hx
  apply (box_mem _).mpr
  intro i
  have h := (box_mem _).mp (hsub hj) i
  have h' := (box_mem _).mp j.property i
  rw [Pi.add_apply] at h
  omega

#print axioms outer_shell
#print axioms tail_estimate
#print axioms conserved_integral
#print axioms exterior

def predictor (g : (box d r → A) → Bool) (ω : Grid d → A) := g (fun j => ω j.val)

theorem pred_meas (g : (box d r → A) → Bool) (hg : Measurable g) : Measurable (predictor g) :=
  hg.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))

def err (X Y : (Grid d → A) → Bool) := (iid μ (Grid d)).real {ω | X ω ≠ Y ω}

theorem err_eq (X Y : (Grid d → A) → Bool) (hX : Measurable X) (hY : Measurable Y) :
    (∫ ω, ‖readBit X ω - readBit Y ω‖ ∂iid μ (Grid d)) = err μ X Y := by
  let E := {ω | X ω ≠ Y ω}
  have hm : MeasurableSet E := (hX.prodMk hY) (show MeasurableSet {w : Bool × Bool | w.1 ≠ w.2}
    from (Set.toFinite _).measurableSet)
  have he : (fun ω => ‖readBit X ω - readBit Y ω‖) = E.indicator (fun _ => (1:ℝ)) := by
    ext ω
    cases hx : X ω <;> cases hy : Y ω <;> simp [readBit,bit,E,hx,hy]
  rw [he,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem change_diff (s : Finset (Grid d)) (X Y : (Grid d → A) → Bool)
    (hX : Measurable X) (hY : Measurable Y) (x : Grid d) :
    (∫ ω, ‖changeAt s Y x ω - changeAt s X x ω‖ ∂paired μ d) ≤ 2 * err μ X Y := by
  let f := fun ω => ‖readBit X ω - readBit Y ω‖
  have hf : Measurable f := ((read_meas _ hX).sub (read_meas _ hY)).norm
  have hi : Integrable f (iid μ (Grid d)) := ((read_int μ X hX).sub (read_int μ Y hY)).norm
  have ha := observation_law μ x
  have hb := ha.comp (refresh_law μ s)
  let a := shift x ∘ first (A := A)
  let b := a ∘ refresh s
  have hia : Integrable (fun ω => f (a ω)) (paired μ d) := (ha.integrable_comp hf.aestronglyMeasurable).mpr hi
  have hib : Integrable (fun ω => f (b ω)) (paired μ d) := (hb.integrable_comp hf.aestronglyMeasurable).mpr hi
  have hea : (∫ ω, f (a ω) ∂paired μ d) = ∫ ω, f ω ∂iid μ (Grid d) := preserve_int ha f hf
  have heb : (∫ ω, f (b ω) ∂paired μ d) = ∫ ω, f ω ∂iid μ (Grid d) := preserve_int hb f hf
  calc
    _ ≤ ∫ ω, f (a ω) + f (b ω) ∂paired μ d := by
      refine integral_mono ((change_int μ s Y hY x).sub (change_int μ s X hX x)).norm
        (((ha.integrable_comp hf.aestronglyMeasurable).mpr hi).add ((hb.integrable_comp hf.aestronglyMeasurable).mpr hi)) ?_
      intro ω
      change ‖(readBit Y (a ω)-readBit Y (b ω)) - (readBit X (a ω)-readBit X (b ω))‖ ≤ _
      rw [show (readBit Y (a ω)-readBit Y (b ω)) - (readBit X (a ω)-readBit X (b ω)) =
        (readBit Y (a ω)-readBit X (a ω)) - (readBit Y (b ω)-readBit X (b ω)) by ring]
      refine (norm_sub_le _ _).trans ?_
      unfold f
      rw [norm_sub_rev (readBit Y (a ω)), norm_sub_rev (readBit Y (b ω))]
    _ = _ := by
      rw [integral_add hia hib,hea,heb,← two_mul]
      exact congrArg (fun z : ℝ => 2*z) (err_eq μ X Y hX hY)

theorem single_cost (hr : 1 ≤ r) (s : Finset (Grid d)) (hsub : s ⊆ box d (rad r))
    (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      variance (total (readBit X) n) (iid μ (Grid d)) / (n:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X)))
    (Y : (Grid d → A) → Bool) (hY : Measurable Y) :
    (∫ ω, ‖∑ x ∈ box d (rad r+r), changeAt s Y x ω‖ ∂paired μ d) ≤
      2*7^d * ((r:ℝ)^d * err μ X Y) + 4*d*12^(d-1) * remainder d (errorRate μ X) r := by
  let B := box d (rad r+r)
  have hi (x : Grid d) (_ : x ∈ B) : Integrable (fun ω => ‖changeAt s Y x ω - changeAt s X x ω‖) (paired μ d) := ((change_int μ s Y hY x).sub (change_int μ s X hX x)).norm
  have hj := (integrable_finset_sum B (fun x _ => change_int μ s X hX x)).norm
  calc
    _ ≤ ∫ ω, (∑ x ∈ B, ‖changeAt s Y x ω - changeAt s X x ω‖) +
        ‖∑ x ∈ B, changeAt s X x ω‖ ∂paired μ d := by
      refine integral_mono (integrable_finset_sum B (fun x _ => change_int μ s Y hY x)).norm
        ((integrable_finset_sum B hi).add hj) ?_
      intro ω
      have ht := norm_sub_le (∑ x ∈ B, changeAt s Y x ω - ∑ x ∈ B, changeAt s X x ω)
        (-(∑ x ∈ B, changeAt s X x ω))
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,← sum_sub_distrib] at ht
      exact ht.trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ _ := by
      rw [integral_add (integrable_finset_sum B hi) hj, integral_finset_sum B hi]
      refine add_le_add ?_ (exterior μ hr s hsub X hX hu hs)
      refine (sum_le_sum (s := B) (fun x _ => change_diff μ s X Y hX hY x)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      have hc : (B.card:ℝ) ≤ (7*(r:ℝ))^d := by
        unfold B
        rw [box_card]
        exact_mod_cast Nat.pow_le_pow_left (show 2*(rad r+r)+1 ≤ 7*r by unfold rad; omega) d
      refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num)
        (show 0 ≤ err μ X Y from measureReal_nonneg))).trans ?_
      rw [mul_pow]
      exact le_of_eq (by ring)

variable {n : ℕ → ℕ}

def liftMap (z : Torus d n) (x : Grid d) := z + modMap n x

def patch (z : Torus d n) (a : ℕ) := (box d a).image (liftMap z)

theorem injective_patch (hr : 1 ≤ r) (hn : ∀ i, n i = 12*r ∨ n i = 12*r+1)
    (z : Torus d n) : Set.InjOn (liftMap z) (box d (rad r+r+r) : Set (Grid d)) := by
  intro x hx y hy he
  have ha : box d (rad r+r+r) ⊆ box d (2*(2*r)) := box_mono (by unfold rad; omega)
  apply mod_inj n (r := 2*r) (fun i => by specialize hn i; omega) (ha hx) (ha hy)
  exact add_left_cancel he

def ctr (n : ℕ → ℕ) (r : ℕ) (j : Fin d → Fin 4) : Torus d n :=
  fun i => ((3*r*(j i).val+rad r:ℕ) : ZMod (n i))

theorem covered (hn : ∀ i, n i = 12*r ∨ n i = 12*r+1)
    [∀ i : Fin d, NeZero (n i)] (x : Torus d n) :
    ∃ j : Fin d → Fin 4, x ∈ patch (ctr n r j) (rad r) := by
  have h (i : Fin d) : ∃ k : Fin 4, 3*r*k.val ≤ (x i).val ∧ (x i).val ≤ 3*r*k.val + 2*rad r := by
    have hz := (x i).val_lt
    specialize hn i
    unfold rad
    by_cases h1 : (x i).val ≤ 3*r
    · exact ⟨0,by norm_num; omega⟩
    by_cases h2 : (x i).val ≤ 6*r
    · exact ⟨1,by norm_num; omega⟩
    by_cases h3 : (x i).val ≤ 9*r
    · exact ⟨2,by norm_num; omega⟩
    exact ⟨3,by omega⟩
  choose j hj using h
  refine ⟨j,mem_image.mpr ⟨fun i => ((x i).val:ℤ) - (↑(3*r*(j i).val+rad r):ℤ),?_,?_⟩⟩
  · apply (box_mem _).mpr
    intro i
    specialize hj i
    omega
  · funext i
    simp [liftMap,ctr,modMap,add_comm,sub_add_cancel]

#print axioms pred_meas
#print axioms err_eq
#print axioms change_diff
#print axioms single_cost
#print axioms injective_patch
#print axioms covered

theorem local_transfer {I K : Type} (S : Finset I) (e : I → K)
    (he : Set.InjOn e (S : Set I)) (f : (I → A) → ℝ) (hf : Measurable f)
    (hl : ∀ ω ω' : I → A, (∀ i ∈ S, ω i = ω' i) → f ω = f ω') :
    (∫ ω, f (ω ∘ e) ∂iid μ K) = ∫ ω, f ω ∂iid μ I := by
  classical
  let a : A := Classical.choose (show ∃ a : A, True from (ae_of_all μ (fun _ => trivial)).exists)
  let fill := fun (w : S → A) (i : I) => if h : i ∈ S then w ⟨i,h⟩ else a
  have hm : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ S
    · simpa only [fill,dif_pos h] using (measurable_pi_apply (X := fun _ : S => A) ⟨i,h⟩)
    · simp only [fill,dif_neg h]; exact measurable_const
  have h1 := transfer μ (fun i : S => e i.val) (fun i j hij => Subtype.ext (he i.2 j.2 hij)) _ (hf.comp hm)
  have h2 := transfer μ (fun i : S => i.val) Subtype.val_injective _ (hf.comp hm)
  have ho (ω : I → A) : f (fill (fun i => ω i.val)) = f ω :=
    hl _ _ (fun i hi => by simp [fill,hi])
  refine Eq.trans ?_ ((h1.trans h2.symm).trans ?_)
  · exact integral_congr_ae (ae_of_all _ (fun ω => (ho (ω ∘ e)).symm))
  · exact integral_congr_ae (ae_of_all _ ho)

theorem box_add {a b : ℕ} {x y : Grid d} (hx : x ∈ box d a) (hy : y ∈ box d b) :
    x + y ∈ box d (a+b) := by
  apply (box_mem _).mpr
  intro i
  have h := (box_mem _).mp hx i
  have h' := (box_mem _).mp hy i
  rw [Pi.add_apply]
  omega

theorem box_sub {a b : ℕ} {x y : Grid d} (hx : x ∈ box d a) (hy : y ∈ box d b) :
    x - y ∈ box d (a+b) := by
  apply (box_mem _).mpr
  intro i
  have h := (box_mem _).mp hx i
  have h' := (box_mem _).mp hy i
  rw [Pi.sub_apply]
  omega

omit [MeasurableSpace A] in
theorem pred_local (g : (box d r → A) → Bool) (s : Finset (Grid d)) (ω ω' : Grid d → A × A)
    (he : ∀ i ∈ box d (rad r+r+r), ω i = ω' i) :
    ‖∑ x ∈ box d (rad r+r), changeAt s (predictor g) x ω‖ =
    ‖∑ x ∈ box d (rad r+r), changeAt s (predictor g) x ω'‖ := by
  congr 1
  apply sum_congr rfl
  intro x hx
  have h (j : box d r) := he _ (box_add hx j.property)
  have ha : (fun j : box d r => (ω (x+j.val)).1) = fun j : box d r => (ω' (x+j.val)).1 := by
    funext j; rw [h j]
  have hb : (fun j : box d r => (flipAt s (x+j.val) (ω (x+j.val))).1) =
      fun j : box d r => (flipAt s (x+j.val) (ω' (x+j.val))).1 := by funext j; rw [h j]
  simp only [changeAt,readBit,predictor,shift,first,refresh,ha,hb]

section Torus
variable [∀ i : Fin d, NeZero (n i)]

def D (n : ℕ → ℕ) [∀ i : Fin d, NeZero (n i)] (g : (box d r → A) → Bool)
    (ω : Torus d n → A) : ℤ := ∑ x, bit (g (fun j => ω (torusWindow n x j)))

def pick {I : Type} [DecidableEq I] (S : Finset I) (ω : I → A × A) (i : I) :=
  if i ∈ S then (ω i).2 else (ω i).1

omit [MeasurableSpace A] in
theorem patch_identity (hr : 1 ≤ r) (hn : ∀ i, n i = 12*r ∨ n i = 12*r+1)
    (z : Torus d n) (R : Finset (Torus d n)) (hR : R ⊆ patch z (rad r))
    (g : (box d r → A) → Bool) (ω : Torus d n → A × A) :
    let s := (box d (rad r)).filter (fun i => liftMap z i ∈ R)
    (D n g (pick ∅ ω) : ℝ) - (D n g (pick R ω) : ℝ) =
      ∑ x ∈ box d (rad r+r), changeAt s (predictor g) x (ω ∘ liftMap z) := by
  intro s
  let F := fun x : Torus d n => raw g (fun j => pick ∅ ω (torusWindow n x j)) -
    raw g (fun j => pick R ω (torusWindow n x j))
  have hinj := injective_patch hr hn z
  have hm : box d (rad r+r) ⊆ box d (rad r+r+r) := box_mono (by omega)
  have h0 (x : Torus d n) (_ : x ∈ univ) (hx : x ∉ patch z (rad r+r)) : F x = 0 := by
    have hout (j : box d r) : torusWindow n x j ∉ R := by
      intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp (hR h)
      apply hx
      refine mem_image.mpr ⟨y-j.val,box_sub hy j.property,?_⟩
      unfold liftMap torusWindow at *
      rw [map_sub,← add_sub_assoc,he,add_sub_cancel_right]
    have eq : (fun j : box d r => pick ∅ ω (torusWindow n x j)) =
        fun j : box d r => pick R ω (torusWindow n x j) := by
      funext j; simp [pick,hout j]
    unfold F
    rw [eq,sub_self]
  have hmem (y : Grid d) (hy : y ∈ box d (rad r+r+r)) : y ∈ s ↔ liftMap z y ∈ R := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨u,hu,he⟩ := mem_image.mp (hR h)
    have he' := hinj (hm (box_mono (Nat.le_add_right _ _) hu)) hy he
    exact he' ▸ hu
  have hD : (D n g (pick ∅ ω) : ℝ) - (D n g (pick R ω) : ℝ) = ∑ x, F x := by
    simp only [D,Int.cast_sum,F,raw,sum_sub_distrib]
  rw [hD,← sum_subset (subset_univ _) h0]
  unfold patch
  rw [sum_image (show Set.InjOn (liftMap z) (box d (rad r+r) : Set (Grid d)) from
    fun _ hx _ hy he => hinj (hm hx) (hm hy) he)]
  apply sum_congr rfl
  intro x hx
  have hw (j : box d r) : torusWindow n (liftMap z x) j = liftMap z (x+j.val) := by
    simp only [torusWindow,liftMap,map_add,add_assoc]
  have h1 : (fun j : box d r => pick ∅ ω (torusWindow n (liftMap z x) j)) =
      fun j : box d r => shift x (first (ω ∘ liftMap z)) j.val := by
    funext j; simp [hw,pick,shift,first]
  have h2 : (fun j : box d r => pick R ω (torusWindow n (liftMap z x) j)) =
      fun j : box d r => shift x (first (refresh s (ω ∘ liftMap z))) j.val := by
    funext j
    simp only [hw,pick,shift,first,refresh,flipAt,Function.comp_apply,hmem _ (box_add hx j.property)]
    split <;> rfl
  unfold F
  rw [h1,h2]
  rfl

#print axioms local_transfer
#print axioms box_add
#print axioms box_sub
#print axioms pred_local
#print axioms patch_identity

theorem D_meas (g : (box d r → A) → Bool) (hg : Measurable g) :
    Measurable (fun ω => (D n g ω : ℝ)) := by
  simp only [D,Int.cast_sum]
  exact Finset.measurable_sum _ (fun x _ => (raw_meas g hg).comp
    (measurable_pi_lambda _ (fun j => measurable_pi_apply (torusWindow n x j))))

theorem pick_meas {I : Type} [DecidableEq I] (S : Finset I) : Measurable (pick (A:=A) S) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ S
  · simp only [pick,if_pos h]; exact (measurable_pi_apply i).snd
  · simp only [pick,if_neg h]; exact (measurable_pi_apply i).fst

theorem patch_cost (hr : 1 ≤ r) (hn : ∀ i, n i = 12*r ∨ n i = 12*r+1)
    (z : Torus d n) (R : Finset (Torus d n)) (hR : R ⊆ patch z (rad r))
    (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
      variance (total (readBit X) k) (iid μ (Grid d)) / (k:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X)))
    (g : (box d r → A) → Bool) (hg : Measurable g) :
    (∫ ω, ‖(D n g (pick ∅ ω) : ℝ) - (D n g (pick R ω) : ℝ)‖ ∂iid (μ.prod μ) (Torus d n)) ≤
      2*7^d * ((r:ℝ)^d * err μ X (predictor g)) + 4*d*12^(d-1) * remainder d (errorRate μ X) r := by
  let s := (box d (rad r)).filter (fun i => liftMap z i ∈ R)
  let f := fun ω => ‖∑ x ∈ box d (rad r+r), changeAt s (predictor g) x ω‖
  have hf : Measurable f := by
    apply Measurable.norm
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have hm := read_meas _ (pred_meas g hg)
    have ha := observation_law μ i
    exact (hm.comp ha.measurable).sub (hm.comp (ha.comp (refresh_law μ s)).measurable)
  refine le_trans (le_of_eq ?_) (single_cost μ hr s (filter_subset _ _) X hX hu hs _ (pred_meas g hg))
  refine Eq.trans ?_ (local_transfer (μ.prod μ) _ _ (injective_patch hr hn z) f hf (pred_local g s))
  exact integral_congr_ae (ae_of_all _ (fun ω => congrArg norm (patch_identity hr hn z R hR g ω)))

end Torus

section Replacement
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

def exchange (s : Finset I) (ω : I → A × A) (i : I) := if i ∈ s then (ω i).swap else ω i

omit [Fintype I] in
theorem exchange_law (s : Finset I) :
    MeasurePreserving (exchange s) (iid (μ.prod μ) I) (iid (μ.prod μ) I) := by
  apply iid_action _ _ (fun i (z : A × A) => if i ∈ s then z.swap else z)
  intro i
  by_cases h : i ∈ s
  · simp only [if_pos h]; exact ⟨measurable_swap, Measure.prod_swap⟩
  · simp only [if_neg h]; exact ⟨measurable_id,Measure.map_id⟩

omit [Fintype I] in
theorem successive (F : (I → A) → ℝ) (hF : Measurable F)
    (hi : Integrable F (iid μ I)) (U : J → Finset I) (C : ℝ)
    (hc : ∀ j, ∀ R ⊆ U j,
      (∫ ω, ‖F (pick ∅ ω) - F (pick R ω)‖ ∂iid (μ.prod μ) I) ≤ C) (s : Finset J) :
    (∫ ω, ‖F (pick ∅ ω) - F (pick (s.biUnion U) ω)‖ ∂iid (μ.prod μ) I) ≤ s.card * C := by
  have hl (B : Finset I) : MeasurePreserving (pick B) (iid (μ.prod μ) I) (iid μ I) := by
    apply iid_action _ _ (fun i (z : A × A) => if i ∈ B then z.2 else z.1)
    intro i
    by_cases h : i ∈ B
    · simp only [if_pos h]; exact ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
    · simp only [if_neg h]; exact ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have ih' (B E : Finset I) : Integrable (fun ω => ‖F (pick B ω) - F (pick E ω)‖) (iid (μ.prod μ) I) :=
    ((((hl B).integrable_comp hF.aestronglyMeasurable).mpr hi).sub
      (((hl E).integrable_comp hF.aestronglyMeasurable).mpr hi)).norm
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    let B := t.biUnion U
    let E := U j ∪ B
    let R := U j \ B
    rw [biUnion_insert,card_insert_of_not_mem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    calc
      _ ≤ ∫ ω, ‖F (pick ∅ ω) - F (pick B ω)‖ + ‖F (pick B ω) - F (pick E ω)‖ ∂iid (μ.prod μ) I := by
        exact integral_mono (ih' ∅ E) ((ih' ∅ B).add (ih' B E)) (fun ω => by rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]; exact abs_sub_le _ _ _)
      _ ≤ _ := by
        rw [integral_add (ih' ∅ B) (ih' B E)]
        refine add_le_add ih (le_trans (le_of_eq ?_) (hc j R (sdiff_subset)))
        let G := fun ω => ‖F (pick ∅ ω) - F (pick R ω)‖
        have hG : Measurable G := ((hF.comp (pick_meas _)).sub (hF.comp (pick_meas _))).norm
        refine Eq.trans ?_ (preserve_int (exchange_law μ B) G hG)
        apply integral_congr_ae
        filter_upwards with ω
        have h0 : pick ∅ (exchange B ω) = pick B ω := by
          funext i; by_cases h : i ∈ B <;> simp [pick,exchange,h]
        have h1 : pick R (exchange B ω) = pick E ω := by
          funext i; by_cases h : i ∈ B <;> simp [pick,exchange,h,R,E]
        simp [G,h0,h1]

theorem iid_pi (I : Type) [Fintype I] : iid μ I = Measure.pi (fun _ : I => μ) :=
  (injective_law μ (id : I → I) Function.injective_id).symm.trans
    (finite_law μ (id : I → I) Function.injective_id)

theorem copy_distance (F : (I → A) → ℝ) (hF : Measurable F) (hi : Integrable F (iid μ I)) :
    Integrable (fun ω => ∫ w, |F w - F ω| ∂iid μ I) (iid μ I) ∧
    (∫ ω, ∫ w, |F w - F ω| ∂iid μ I ∂iid μ I) =
      ∫ ω, ‖F (pick ∅ ω) - F (pick univ ω)‖ ∂iid (μ.prod μ) I := by
  let G := fun w : (I → A) × (I → A) => |F w.2 - F w.1|
  have hG : Measurable G := by unfold G; fun_prop
  have h1 : MeasurePreserving Prod.fst ((iid μ I).prod (iid μ I)) (iid μ I) :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have h2 : MeasurePreserving Prod.snd ((iid μ I).prod (iid μ I)) (iid μ I) :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have hI : Integrable G ((iid μ I).prod (iid μ I)) :=
    (((h2.integrable_comp hF.aestronglyMeasurable).mpr hi).sub
      ((h1.integrable_comp hF.aestronglyMeasurable).mpr hi)).abs
  refine ⟨hI.integral_prod_left,?_⟩
  have he : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow A A I)
      (iid (μ.prod μ) I) ((iid μ I).prod (iid μ I)) := by
    rw [iid_pi,iid_pi]
    exact measurePreserving_arrowProdEquivProdArrow A A I (fun _ => μ) (fun _ => μ)
  refine (integral_prod G hI).symm.trans ((preserve_int he G hG).symm.trans ?_)
  apply integral_congr_ae
  filter_upwards with ω
  have h0 : pick ∅ ω = fun i => (ω i).1 := by funext i; simp [pick]
  have h1 : pick univ ω = fun i => (ω i).2 := by funext i; simp [pick]
  rw [Real.norm_eq_abs,h0,h1,abs_sub_comm (F (fun i => (ω i).1))]
  rfl

end Replacement

#print axioms D_meas
#print axioms pick_meas
#print axioms patch_cost
#print axioms exchange_law
#print axioms successive
#print axioms iid_pi
#print axioms copy_distance

/-- Error in the mean of a local rule is bounded by its probability of disagreement. -/
theorem bias (X : (Grid d → A) → Bool) (hX : Measurable X)
    (g : (box d r → A) → Bool) (hg : Measurable g) :
    |mean μ (readBit X) - density μ g| ≤ err μ X (predictor g) := by
  have hp := pred_meas g hg
  have ht : (∫ ω, readBit (predictor g) ω ∂iid μ (Grid d)) = density μ g :=
    transfer μ (fun j : box d r => j.val) Subtype.val_injective _ (raw_meas g hg)
  unfold mean
  rw [← ht,← err_eq μ X _ hX hp,← integral_sub (read_int μ X hX) (read_int μ _ hp),← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

/-- The same bound holds for every measurable local predictor, with no need to attain the infimum. -/
theorem torus_gap (hr : 1 ≤ r) (hn : ∀ i, n i = 12*r ∨ n i = 12*r+1)
    (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
      variance (total (readBit X) k) (iid μ (Grid d)) / (k:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X)))
    (g : (box d r → A) → Bool) (hg : Measurable g) (δ : ℝ)
    (hd : ∀ k : ℤ, δ ≤ |mean μ (readBit X) * (∏ i ∈ range d, (n i:ℝ)) - k|) :
    δ ≤ (13^d + 4^d * (2*7^d)) * ((r:ℝ)^d * err μ X (predictor g)) +
      (4^d * (4*d*12^(d-1))) * remainder d (errorRate μ X) r := by
  classical
  letI : ∀ i : Fin d, NeZero (n i) := fun i => ⟨by have h := hn i; omega⟩
  let F := fun ω => (D n g ω : ℝ)
  let U := fun j : Fin d → Fin 4 => patch (ctr n r j) (rad r)
  let C := 2*7^d * ((r:ℝ)^d * err μ X (predictor g)) + 4*d*12^(d-1) * remainder d (errorRate μ X) r
  let V := ∏ i ∈ range d, (n i:ℝ)
  have hV : V ≤ (13*(r:ℝ))^d := by
    calc
      _ ≤ ∏ _ ∈ range d, (13*(r:ℝ)) := by
        apply prod_le_prod (fun i _ => Nat.cast_nonneg _)
        intro i _
        exact_mod_cast (show n i ≤ 13*r by have h := hn i; omega)
      _ = _ := by rw [prod_const,card_range]
  have hm := torus_moments μ g hg n (fun i => by specialize hn i; omega)
  have hF : Measurable F := D_meas g hg
  have hi : Integrable F (iid μ (Torus d n)) := hm.1
  have hc := successive μ F hF hi U C (fun j R hR =>
    patch_cost μ hr hn (ctr n r j) R hR X hX hu hs g hg) univ
  have hcover : univ.biUnion U = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j,hj⟩ := covered hn x
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  rw [hcover,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hc
  obtain ⟨hint,he⟩ := copy_distance μ F hF hi
  have hmean : (∫ ω, F ω ∂iid μ (Torus d n)) = density μ g * V := hm.2.2.1
  have hb : |mean μ (readBit X) * V - ∫ ω, F ω ∂iid μ (Torus d n)| ≤
      13^d * ((r:ℝ)^d * err μ X (predictor g)) := by
    rw [hmean,← sub_mul, abs_mul,abs_of_nonneg (show 0 ≤ V from prod_nonneg (fun _ _ => by positivity))]
    refine (mul_le_mul (bias μ X hX g hg) hV (prod_nonneg fun _ _ => by positivity) measureReal_nonneg).trans ?_
    rw [mul_pow]; exact le_of_eq (by ring)
  refine (independent_copy_gap _ _ δ hd (D n g) hi hint).trans ?_
  refine (add_le_add hb (he.le.trans hc)).trans ?_
  unfold C
  exact le_of_eq (by ring)

#print axioms bias
#print axioms torus_gap

theorem local_mono (A : Type) [MeasurableSpace A] (d : ℕ) : Monotone (localInput A d) := by
  intro r t h s hs
  obtain ⟨u,hu,he⟩ := hs
  let p := fun j : box d r => (⟨j.val, box_mono h j.property⟩ : box d t)
  let f := fun ω : box d t → A => fun j : box d r => ω (p j)
  have hf : Measurable f := measurable_pi_lambda _ (fun i => measurable_pi_apply (p i))
  exact ⟨f ⁻¹' u,hf hu,he⟩

theorem periodize (hr : 1 ≤ r) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
      variance (total (readBit X) k) (iid μ (Grid d)) / (k:ℝ)^d < ε)
    (hs : Summable (massTerm d (errorRate μ X))) :
    alpha (mean μ (readBit X)) / 2^d ≤
      (13^d + 4^d * (2*7^d)) * ((r:ℝ)^d * errorRate μ X r) +
        (4^d * (4*d*12^(d-1))) * remainder d (errorRate μ X) r := by
  obtain ⟨n,hn,hd⟩ := adjacent_volumes (mean μ (readBit X)) d (fun _ => 12*r)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [← mul_assoc, ← sub_le_iff_le_add, ← div_le_iff₀' (by positivity)]
  refine le_csInf ⟨_,fun _ => false,measurable_const,rfl⟩ ?_
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨g,hg,he⟩ := decoder Y hY
  rw [div_le_iff₀' (by positivity), sub_le_iff_le_add,mul_assoc,show Y = predictor g from funext he]
  exact torus_gap μ hr hn X hX hu hs g hg _ hd

/-- Paper 1, prediction obstruction for arbitrary measurable iid factors. -/
theorem prediction_diverges (hd : 1 ≤ d) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hφ : 0 < mean μ (readBit X)) (hφ' : mean μ (readBit X) < 1)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
      variance (total (readBit X) k) (iid μ (Grid d)) / (k:ℝ)^d < ε) :
    ¬ Summable (massTerm d (errorRate μ X)) := by
  intro hs
  let τ := errorRate μ X
  have hn : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have h0 : Tendsto (fun n : ℕ => ((↑(n+n):ℝ)^d * τ (n+n))) atTop (nhds 0) := by
    have ht := (doubled_decay (risk_antitone _ X _ (local_mono A d))
      (risk_nonneg _ X _) hd hs).const_mul ((2:ℝ)^d)
    rw [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => by
      change 2^d * ((n:ℝ)^d * τ (n+n)) = ((↑(n+n):ℝ)^d * τ (n+n))
      rw [Nat.cast_add, ← two_mul (n:ℝ), mul_pow, mul_assoc])
  have h1 : Tendsto (fun n : ℕ => remainder d τ (n+n)) atTop (nhds 0) := by
    have hp : Tendsto (fun _ : ℕ => ∑' r, massTerm d τ r) atTop (nhds (∑' r, massTerm d τ r)) := tendsto_const_nhds
    have ht := hp.sub (hs.hasSum.tendsto_sum_nat.comp hn)
    change Tendsto _ _ (nhds ((∑' r, massTerm d τ r) - ∑' r, massTerm d τ r)) at ht
    rw [sub_self] at ht
    exact ht
  have hx := (h0.const_mul (13^d + 4^d * (2*7^d):ℝ)).add
    (h1.const_mul (4^d * (4*d*12^(d-1)):ℝ))
  simp only [mul_zero,add_zero] at hx
  have hpos : 0 < alpha (mean μ (readBit X)) / 2^d := div_pos (lt_min hφ (sub_pos.mpr hφ')) (by positivity)
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop 1).and (hx.eventually (gt_mem_nhds hpos))).exists
  exact (not_le.mpr hj') (periodize μ (r:=j+j) (by omega) X hX hu hs)

/-- The radius need only be measurable and have local value certificates. -/
theorem coding_moment (hd : 1 ≤ d) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (hφ : 0 < mean μ (readBit X)) (hφ' : mean μ (readBit X) < 1)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
      variance (total (readBit X) k) (iid μ (Grid d)) / (k:ℝ)^d < ε)
    (R : (Grid d → A) → ℕ) (hR : Measurable R)
    (cert : ∀ r, ∃ Y : (Grid d → A) → Bool, Measurable[localInput A d r] Y ∧
      ∀ᵐ ω ∂iid μ (Grid d), R ω ≤ r → X ω = Y ω) :
    (∫⁻ ω, ENNReal.ofReal ((R ω:ℝ)^d) ∂iid μ (Grid d)) = ⊤ :=
  infinite_coding_moment _ d hd X R hR _ cert (prediction_diverges μ hd X hX hφ hφ' hu)

#print axioms local_mono
#print axioms periodize
#print axioms prediction_diverges
#print axioms coding_moment

end Paper1Full.TorusCoupling
end
