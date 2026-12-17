import Pilot.Paper1Full.Resampling
import Mathlib.Analysis.Normed.Group.Tannery

/-!
Paper 1, Section 2. Conservation against local observables.
A shift-covariant bilinear form gives the conservation law by testing
nonnegative squares in cubes, without choosing conditional expectations.
-/
open MeasureTheory Finset ProbabilityTheory Filter
open Paper1Full.Resampling Paper1Full.Prediction
noncomputable section
namespace Paper1Full.Conservation
set_option maxHeartbeats 650000
variable {A I J : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
variable {d r : ℕ}

theorem injective_law (g : J → I) (hg : Function.Injective g) :
    (iid μ I).map (fun ω j => ω (g j)) = iid μ J := by
  have h := (independent_labels μ I).precomp hg
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  rw [Measure.map_apply (measurable_pi_lambda _ (fun j => measurable_pi_apply (g j)))
      (show MeasurableSet (Set.pi (s : Set J) t) from .pi s.countable_toSet (fun i hi => ht i hi))]
  have he : (fun ω : I → A => fun j => ω (g j)) ⁻¹' Set.pi (s : Set J) t =
      ⋂ j ∈ s, (fun ω : I → A => ω (g j)) ⁻¹' t j := by ext ω; simp [Set.mem_pi]
  rw [he, h s ht]
  exact prod_congr rfl (fun j hj => by
    rw [← Measure.map_apply (measurable_pi_apply (g j)) (ht j hj),eval_law])

def shift (x : Grid d) (ω : Grid d → A) (i : Grid d) := ω (x+i)

theorem shift_meas (x : Grid d) : Measurable (shift (A:=A) x) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (x+i))

theorem shift_law (x : Grid d) (F : (Grid d → A) → ℝ) (hF : Measurable F) :
    (∫ ω, F (shift x ω) ∂iid μ (Grid d)) = ∫ ω, F ω ∂iid μ (Grid d) := by
  have h := integral_map (μ := iid μ (Grid d)) (shift_meas x).aemeasurable hF.aestronglyMeasurable
  have he : (iid μ (Grid d)).map (shift x) = iid μ (Grid d) :=
    injective_law μ _ (fun _ _ h => add_left_cancel h)
  rw [he] at h
  exact h.symm

def corr (F G : (Grid d → A) → ℝ) (x : Grid d) :=
  ∫ ω, F ω * G (shift x ω) ∂iid μ (Grid d)

theorem corr_shift (F G : (Grid d → A) → ℝ) (hF : Measurable F) (hG : Measurable G)
    (x y : Grid d) :
    (∫ ω, F (shift x ω) * G (shift y ω) ∂iid μ (Grid d)) = corr μ F G (y-x) := by
  have h := shift_law μ x (fun ω => F ω * G (shift (y-x) ω)) (hF.mul (hG.comp (shift_meas _)))
  have he (ω : Grid d → A) : shift (y-x) (shift x ω) = shift y ω := by
    ext i
    simp only [shift,← add_assoc,add_sub_cancel]

  simp_rw [he] at h
  exact h

def total (F : (Grid d → A) → ℝ) (n : ℕ) (ω : Grid d → A) :=
  ∑ x ∈ cube d n, F (shift x ω)

theorem int_prod (F G : (Grid d → A) → ℝ) (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hf : ∀ ω, |F ω| ≤ a) (hg : ∀ ω, |G ω| ≤ b) (x y : Grid d) :
    Integrable (fun ω => F (shift x ω) * G (shift y ω)) (iid μ (Grid d)) := by
  refine (integrable_const (a*b)).mono'
    (((hF.comp (shift_meas x)).mul (hG.comp (shift_meas y))).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf ω))

theorem cube_cross (F G : (Grid d → A) → ℝ) (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hf : ∀ ω, |F ω| ≤ a) (hg : ∀ ω, |G ω| ≤ b) (n : ℕ) :
    Integrable (fun ω => total F n ω * total G n ω) (iid μ (Grid d)) ∧
    (∫ ω, total F n ω * total G n ω ∂iid μ (Grid d)) =
      ∑ x ∈ cube d n, ∑ y ∈ cube d n, corr μ F G (y-x) := by
  have he : (fun ω => total F n ω * total G n ω) = fun ω =>
      ∑ x ∈ cube d n, ∑ y ∈ cube d n, F (shift x ω) * G (shift y ω) := by
    funext ω
    exact sum_mul_sum _ _ _ _
  have hi := int_prod μ F G hF hG hf hg
  have hj (x : Grid d) (_ : x ∈ cube d n) :=
    integrable_finset_sum (cube d n) (fun y _ => hi x y)
  rw [he]
  refine ⟨integrable_finset_sum _ hj,?_⟩
  rw [integral_finset_sum _ hj]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finset_sum _ (fun y _ => hi x y)]
  exact sum_congr rfl (fun y _ => corr_shift μ F G hF hG x y)

def weight (n : ℕ) (h : Grid d) : ℝ := ∏ i, (((n-(h i).natAbs:ℕ):ℝ)/n)

theorem cube_pairing (C : Grid d → ℝ) (n : ℕ) :
    (∑ x ∈ cube d n, ∑ y ∈ cube d n, C (y-x))/(n:ℝ)^d = ∑' h, weight n h * C h := by
  let s := (cube d n).biUnion fun x => (cube d n).image (fun y => y-x)
  have hs (x : Grid d) (hx : x ∈ cube d n) (y : Grid d) (hy : y ∈ cube d n) : y-x ∈ s :=
    mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩
  have hrow (x : Grid d) (hx : x ∈ cube d n) :
      ∑ y ∈ cube d n, C (y-x) = ∑ h ∈ s, if x+h ∈ cube d n then C h else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun y _ => y-x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      exact mem_filter.mpr ⟨hs x hx y hy,by simpa [add_comm] using hy⟩
    · exact fun _ _ _ _ h => sub_left_injective h
    · intro h hh
      exact ⟨x+h,(mem_filter.mp hh).2,by simp [add_comm]⟩
  have hzero (h : Grid d) (hh : h ∉ s) : weight n h * C h = 0 := by
    have he : (cube d n).filter (fun x => x+h ∈ cube d n) = ∅ := by
      ext x
      constructor
      swap
      · simp
      intro hx
      exact False.elim (hh (by simpa [add_comm] using hs x (mem_filter.mp hx).1 (x+h) (mem_filter.mp hx).2))
    have hc := overlap_card n h
    rw [he,card_empty] at hc
    simp only [weight,prod_div_distrib,← Nat.cast_prod,hc.symm,Nat.cast_zero,zero_div,zero_mul]
  rw [tsum_eq_sum hzero,sum_congr rfl hrow,sum_comm,Finset.sum_div]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_filter,sum_const,overlap_card,nsmul_eq_mul,Nat.cast_prod]
  simp only [weight,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

theorem weight_limit (h : Grid d) : Tendsto (fun n => weight n h) atTop (nhds 1) := by
  have ht := tendsto_finset_prod (univ : Finset (Fin d)) (fun i _ => coordinate_ratio (h i).natAbs)
  simpa only [prod_const_one] using ht

theorem weight_le (n : ℕ) (h : Grid d) : |weight n h| ≤ 1 := by
  unfold weight
  rw [abs_of_nonneg (prod_nonneg fun i _ => by positivity)]
  apply prod_le_one (fun i _ => by positivity)
  intro i _
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  exact_mod_cast Nat.sub_le _ _

def form (F G : (Grid d → A) → ℝ) (n : ℕ) : ℝ :=
  (∫ ω, total F n ω * total G n ω ∂iid μ (Grid d)) / (n:ℝ)^d

theorem form_limit (F G : (Grid d → A) → ℝ) (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hf : ∀ ω, |F ω| ≤ a) (hg : ∀ ω, |G ω| ≤ b) (hs : Summable (corr μ F G)) :
    Tendsto (form μ F G) atTop (nhds (∑' h, corr μ F G h)) := by
  have ht : Tendsto (fun n => ∑' h, weight n h * corr μ F G h) atTop
      (nhds (∑' h, corr μ F G h)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm (fun h => ?_) (Eventually.of_forall ?_)
    · simpa using (weight_limit h).mul_const (corr μ F G h)
    · intro n h
      rw [norm_mul,Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right (weight_le n h) (norm_nonneg (corr μ F G h))
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [form,(cube_cross μ F G hF hG hf hg n).2,cube_pairing]

theorem quadratic (F G : (Grid d → A) → ℝ) (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hf : ∀ ω, |F ω| ≤ a) (hg : ∀ ω, |G ω| ≤ b) (n : ℕ) (t : ℝ) :
    2*t*form μ F G n - t^2*form μ F F n ≤ form μ G G n := by
  have h₁ := (cube_cross μ F G hF hG hf hg n).1
  have h₂ := (cube_cross μ F F hF hF hf hf n).1
  have h₃ := (cube_cross μ G G hG hG hg hg n).1
  have ht := integral_mono (((h₁.const_mul (2*t)).sub (h₂.const_mul (t^2)))) h₃
    (fun ω => by
      change 2*t*(total F n ω * total G n ω) - t^2*(total F n ω * total F n ω) ≤
        total G n ω * total G n ω
      nlinarith only [sq_nonneg (t * total F n ω - total G n ω)])
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (h₁.const_mul (2*t)) (h₂.const_mul (t^2)),integral_const_mul,
    integral_const_mul] at ht
  unfold form
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right ht (by positivity)

/-- Hyperuniformity along a subsequence forces vanishing of the total cross
correlation with any observable of summable auto- and cross correlation. -/
theorem cross_zero (F G : (Grid d → A) → ℝ) (hF : Measurable F) (hG : Measurable G)
    {a b : ℝ} (hf : ∀ ω, |F ω| ≤ a) (hg : ∀ ω, |G ω| ≤ b)
    (hs : Summable (corr μ F G)) (hh : Summable (corr μ F F))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, form μ G G n < ε) :
    ∑' h, corr μ F G h = 0 := by
  let c := ∑' h, corr μ F G h
  let b₀ := ∑' h, corr μ F F h
  have hq (t : ℝ) : 2*t*c - t^2*b₀ ≤ 0 := by
    by_contra! h
    have ht := ((form_limit μ F G hF hG hf hg hs).const_mul (2*t)).sub
      ((form_limit μ F F hF hF hf hf hh).const_mul (t^2))
    obtain ⟨n,hn,hn'⟩ := ((hu ((2*t*c - t^2*b₀)/2) (by linarith)).and_eventually
      (ht.eventually (lt_mem_nhds (show (2*t*c - t^2*b₀)/2 < 2*t*c - t^2*b₀ by linarith)))).exists
    exact (not_lt.mpr (quadratic μ F G hF hG hf hg n t)) (hn.trans hn')
  have hpos : 0 < |b₀| + 1 := by positivity
  have hn := hq (c / (|b₀|+1))
  field_simp at hn
  rw [div_le_iff₀ (by positivity),zero_mul] at hn
  by_contra hne
  have hcs : 0 < c^2 := sq_pos_of_ne_zero hne
  have hp : 0 < 2*(|b₀|+1)-b₀ := by linarith [le_abs_self b₀,abs_nonneg b₀]
  nlinarith only [hn,mul_pos (mul_pos hcs hp) hpos]


def mean (X : (Grid d → A) → ℝ) : ℝ := ∫ ω, X ω ∂iid μ (Grid d)

def centeredX (X : (Grid d → A) → ℝ) : (Grid d → A) → ℝ := fun ω => X ω - mean μ X

theorem count_form (X : (Grid d → A) → ℝ) (hX : Measurable X) {b : ℝ}
    (hb : ∀ ω, |X ω| ≤ b) (n : ℕ) :
    variance (total X n) (iid μ (Grid d)) / (n:ℝ)^d = form μ (centeredX μ X) (centeredX μ X) n := by
  have hi (x : Grid d) (_ : x ∈ cube d n) : Integrable (fun ω => X (shift x ω)) (iid μ (Grid d)) := by
    apply (integrable_const b).mono' (hX.comp (shift_meas _)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact hb _
  have htot : Integrable (total X n) (iid μ (Grid d)) := integrable_finset_sum _ hi
  have he : (∫ ω, total X n ω ∂iid μ (Grid d)) = ∑ _ ∈ cube d n, mean μ X := by
    unfold total
    rw [integral_finset_sum _ hi]
    exact sum_congr rfl (fun x _ => shift_law μ x X hX)
  rw [variance_eq_integral htot.aemeasurable,he,form]
  simp only [total,centeredX,sum_sub_distrib,sq]

/-- A centered finite-range observable has summable autocorrelations. -/
theorem local_sum (f : (box d r → A) → ℝ) (hf : Measurable f)
    (h0 : (∫ ω, f ω ∂Measure.pi (fun _ : box d r => μ)) = 0) :
    let F := fun ω : Grid d → A => f (fun j => ω j.val)
    Summable (corr μ F F) := by
  intro F
  refine summable_of_ne_finset_zero (s := box d (2*r)) ?_
  intro x hx
  have hd (a b : box d r) : a.val ≠ x + b.val := by
    intro he
    exact hx ((sub_eq_iff_eq_add.mpr he : a.val-b.val=x) ▸ sub_box a b)
  unfold corr F shift
  rw [disjoint_integral μ _ _ hd f hf,transfer μ _ Subtype.val_injective f hf,h0,zero_mul]

/-- The lower limit in the paper is used via arbitrary occurrence of
normalized count variances below every positive threshold. -/
theorem conserved_test (f : (box d r → A) → ℝ) (hf : Measurable f)
    (h0 : (∫ ω, f ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (X : (Grid d → A) → ℝ) (hX : Measurable X) {a b : ℝ}
    (ha : ∀ ω, |f ω| ≤ a) (hb : ∀ ω, |X ω| ≤ b)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, variance (total X n) (iid μ (Grid d)) / (n:ℝ)^d < ε)
    (hs : Summable (corr μ (fun ω => f (fun j => ω j.val)) (centeredX μ X))) :
    ∑' h, corr μ (fun ω => f (fun j => ω j.val)) (centeredX μ X) h = 0 := by
  simp_rw [count_form μ X hX hb] at hu
  have hF : Measurable (fun ω : Grid d → A => f (fun j => ω j.val)) :=
    hf.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  have hG : Measurable (centeredX μ X) := hX.sub measurable_const
  exact cross_zero μ _ _ hF hG (fun ω => ha _) (fun ω =>
    (abs_sub _ _).trans (add_le_add (hb ω) (le_refl |mean μ X|))) hs (local_sum μ f hf h0) hu


/-- The input sigma field on the radius-t cube. -/
def localInput (A : Type) [MeasurableSpace A] (d t : ℕ) : MeasurableSpace (Grid d → A) :=
  MeasurableSpace.comap (fun ω : Grid d → A => fun j : box d t => ω j.val) inferInstance

def readBit (X : (Grid d → A) → Bool) (ω : Grid d → A) : ℝ := bit (X ω)

theorem read_meas (X : (Grid d → A) → Bool) (hX : Measurable X) : Measurable (readBit X) :=
  (measurable_of_finite (fun b => (bit b : ℝ))).comp hX

omit [MeasurableSpace A] in
theorem read_abs (X : (Grid d → A) → Bool) (ω : Grid d → A) : |readBit X ω| ≤ 1 := by
  unfold readBit bit
  split <;> simp

theorem decoder {t : ℕ} (Y : (Grid d → A) → Bool) (hY : Measurable[localInput A d t] Y) :
    ∃ g : (box d t → A) → Bool, Measurable g ∧ ∀ ω, Y ω = g (fun j => ω j.val) := by
  classical
  obtain ⟨s,hs,he⟩ := hY (measurableSet_singleton true)
  let g := fun y : box d t → A => if y ∈ s then true else false
  refine ⟨g,Measurable.ite hs measurable_const measurable_const,?_⟩
  intro ω
  have hh : (fun j : box d t => ω j.val) ∈ s ↔ Y ω = true := Set.ext_iff.mp he ω
  simp [g,hh]

theorem independent_zero {t : ℕ} (f : (box d r → A) → ℝ) (hf : Measurable f)
    (h0 : (∫ ω, f ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (g : (box d t → A) → ℝ) (hg : Measurable g)
    (x : Grid d) (hx : x ∉ box d (r+t)) :
    (∫ ω, f (fun i => ω i.val) * g (fun j => ω (x+j.val)) ∂iid μ (Grid d)) = 0 := by
  let S := box d r
  let T := (box d t).image (fun k => x+k)
  have hdis : Disjoint S T := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    apply hx
    apply (box_mem _).mpr
    intro i
    have h := (box_mem _).mp ha i
    have h' := (box_mem _).mp hb0 i
    rw [Pi.add_apply] at h
    omega
  let q : box d t → T := fun i => ⟨x+i.val,mem_image_of_mem _ i.property⟩
  let F := fun ω : Grid d → A => f (fun i => ω i.val)
  let G := fun ω : Grid d → A => g (fun i => ω (x+i.val))
  have hF : Measurable F := hf.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  have hG : Measurable G := hg.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (x+i.val)))
  have hq : Measurable (fun z : T → A => g (fun i => z (q i))) :=
    hg.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (q i)))
  have hi : IndepFun F G (iid μ (Grid d)) :=
    ((independent_labels μ (Grid d)).indepFun_finset S T hdis (fun i => measurable_pi_apply i)).comp hf hq
  have he := (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp hi
  have hp : Measurable (fun x : ℝ × ℝ => x.1*x.2) := by fun_prop
  have eq := integral_map (μ := iid μ (Grid d)) (hF.prodMk hG).aemeasurable hp.aestronglyMeasurable
  rw [he,integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),
    integral_map hF.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at eq
  have hF0 : (∫ ω, F ω ∂iid μ (Grid d)) = 0 :=
    (transfer μ _ Subtype.val_injective f hf).trans h0
  rw [hF0,zero_mul] at eq
  exact eq.symm

theorem corr_risk (f : (box d r → A) → ℝ) (hf : Measurable f)
    (h0 : (∫ ω, f ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (ha : ∀ ω, |f ω| ≤ 1) (X : (Grid d → A) → Bool) (hX : Measurable X)
    (x : Grid d) (t : ℕ) (hx : x ∉ box d (r+t)) :
    |corr μ (fun ω => f (fun j => ω j.val)) (centeredX μ (readBit X)) x| ≤
      risk (iid μ (Grid d)) X (localInput A d t) := by
  refine le_csInf ⟨_,fun _ => false,measurable_const,rfl⟩ ?_
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨g,hg,he⟩ := decoder Y hY
  have hm : Measurable Y := by
    rw [show Y = fun ω => g (fun j => ω j.val) from funext he]
    exact hg.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  let F := fun ω : Grid d → A => f (fun i => ω i.val)
  let c := mean μ (readBit X)
  let ν := iid μ (Grid d)
  have hF : Measurable F := hf.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  have hi (Z : (Grid d → A) → Bool) (hZ : Measurable Z) :
      Integrable (fun ω => F ω * (readBit Z (shift x ω) - c)) ν := by
    apply (integrable_const (1+|c|)).mono'
      (hF.mul (((read_meas Z hZ).comp (shift_meas x)).sub measurable_const)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans
      ((abs_sub _ _).trans (add_le_add (read_abs _ _) le_rfl))
  have hY0 : (∫ ω, F ω * (readBit Y (shift x ω)-c) ∂ν) = 0 := by
    simp only [readBit,he,shift]
    exact independent_zero μ f hf h0 (fun y => raw g y - c) ((raw_meas g hg).sub measurable_const) x hx
  let S := {ω | X ω ≠ Y ω}
  have hS : MeasurableSet S := by
    have ht : MeasurableSet {w : Bool × Bool | w.1 ≠ w.2} := (Set.toFinite _).measurableSet
    exact (hX.prodMk hm) ht
  have hI : Integrable (S.indicator (fun _ => (1:ℝ))) ν := (integrable_const _).indicator hS
  have hM : Measurable (S.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hS
  have hJ : Integrable (fun ω => S.indicator (fun _ => (1:ℝ)) (shift x ω)) ν := by
    refine (integrable_const (1:ℝ)).mono' (hM.comp (shift_meas x)).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Set.indicator]
    split <;> simp
  change |∫ ω, F ω * (readBit X (shift x ω)-c) ∂ν| ≤ ν.real S
  calc
    _ = |∫ ω, F ω * (readBit X (shift x ω)-c) - F ω * (readBit Y (shift x ω)-c) ∂ν| := by
      rw [integral_sub (hi X hX) (hi Y hm),hY0,sub_zero]
    _ ≤ ∫ ω, |F ω * (readBit X (shift x ω)-c) - F ω * (readBit Y (shift x ω)-c)| ∂ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, S.indicator (fun _ => (1:ℝ)) (shift x ω) ∂ν := by
      refine integral_mono ((hi X hX).sub (hi Y hm)).abs hJ ?_
      intro ω
      simp only [Pi.sub_apply,← mul_sub,sub_sub_sub_cancel_right,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans
      unfold readBit bit S
      cases hx : X (shift x ω) <;> cases hy : Y (shift x ω) <;> simp [hx,hy]
    _ = ν.real S := by
      rw [shift_law μ x _ hM,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
#print axioms injective_law
#print axioms shift_meas
#print axioms shift_law
#print axioms corr_shift
#print axioms int_prod
#print axioms cube_cross
#print axioms cube_pairing
#print axioms weight_limit
#print axioms weight_le
#print axioms form_limit
#print axioms quadratic
#print axioms cross_zero
#print axioms count_form
#print axioms local_sum
#print axioms conserved_test
#print axioms read_meas
#print axioms read_abs
#print axioms decoder
#print axioms independent_zero
#print axioms corr_risk
end Paper1Full.Conservation
