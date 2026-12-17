import Mathlib

/-!
# Label rigidity for generic periodic templates
Real squared distances, integer labels and rational polynomials for C2_DISTANCE §1.
-/
open Matrix Filter Topology
noncomputable section
namespace Paper2
set_option maxHeartbeats 1000000

variable {d p ι k : Type} [Fintype d] [Fintype p]

/-- Coordinate vector represented by an integer label. -/
def pt (W : Matrix d p ℝ) (t : p → ℤ) := W *ᵥ (fun j => (t j : ℝ))

def sqLen (W : Matrix d p ℝ) (t : p → ℤ) : ℝ := pt W t ⬝ᵥ pt W t

def generic (V : Matrix d p ℝ) : Prop :=
  AlgebraicIndependent ℚ (fun x : d × p => V x.1 x.2)

def sqPoly (d : Type) [Fintype d] (t : p → ℤ) : MvPolynomial (d × p) ℚ :=
  ∑ i : d, (∑ j : p, MvPolynomial.X (i,j) * (t j : MvPolynomial (d × p) ℚ)) ^ 2

def spec (W : Matrix d p ℝ) := MvPolynomial.aeval (R := ℚ) (fun x : d × p => W x.1 x.2)

@[simp] theorem spec_sqPoly (W : Matrix d p ℝ) (t : p → ℤ) :
    spec W (sqPoly d t) = sqLen W t := by
  simp [spec, sqPoly, sqLen, pt, mulVec, dotProduct, sq]

theorem same_square_all (V : Matrix d p ℝ) (hV : generic V)
    (t s : p → ℤ) (h : sqLen V t = sqLen V s) (W : Matrix d p ℝ) :
    sqLen W t = sqLen W s := by
  have he : sqPoly d t = sqPoly d s := hV (by
    change spec V _ = spec V _
    simpa using h)
  simpa using congrArg (spec W) he

/-- One nonzero row suffices for separating any two labels modulo sign. -/
theorem length_unique [Nonempty d] (V : Matrix d p ℝ) (hV : generic V)
    (t s : p → ℤ) (h : sqLen V t = sqLen V s) : t = s ∨ t = -s := by
  classical
  let a := Classical.arbitrary d
  have row (v : p → ℝ) (u : p → ℤ) :
      sqLen (Matrix.of (fun i : d => if i = a then v else 0)) u =
        (v ⬝ᵥ (fun j => (u j : ℝ)))^2 := by
    unfold sqLen pt dotProduct
    rw [Finset.sum_eq_single a]
    · simp [mulVec, dotProduct, sq]
    · intro b _ hb
      simp [mulVec, hb]
    · simp
  have test (v : p → ℝ) :
      (v ⬝ᵥ (fun j => (t j : ℝ)))^2 = (v ⬝ᵥ (fun j => (s j : ℝ)))^2 := by
    rw [← row, ← row]
    exact same_square_all V hV _ _ h _
  have diag (i : p) : (t i : ℝ)^2 = (s i : ℝ)^2 := by
    simpa using test (Pi.single i 1)
  have mixed (i j : p) : (t i : ℝ) * t j = (s i : ℝ) * s j := by
    have hm := test (Pi.single i 1 + Pi.single j 1)
    simp [add_dotProduct] at hm
    nlinarith [diag i, diag j]
  by_cases eq : t = s
  · exact .inl eq
  right
  obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
  have hd : (t i : ℝ) ≠ (s i : ℝ) := by exact_mod_cast hi
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (diag i)).resolve_left hd
  have hn : (s i : ℝ) ≠ 0 := by intro hz; apply hd; linarith
  funext j
  have hj : (t j : ℝ) = -(s j : ℝ) := by
    apply mul_left_cancel₀ hn
    have h' := mixed i j
    rw [he] at h'
    linarith
  change t j = -s j
  exact_mod_cast hj

omit [Fintype p] in
theorem prefix_invertible [DecidableEq d] (V : Matrix d (d ⊕ p) ℝ) (hV : generic V) :
    IsUnit (V.submatrix id Sum.inl).det := by
  let P : Matrix d d (MvPolynomial (d × (d ⊕ p)) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (i, Sum.inl j)
  have hs (W : Matrix d (d ⊕ p) ℝ) : spec W P.det = (W.submatrix id Sum.inl).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [P, spec, AlgHom.mapMatrix]
  rw [isUnit_iff_ne_zero, ← hs]
  intro h
  have hp := AlgebraicIndependent.eq_zero_of_aeval_eq_zero hV P.det h
  let W : Matrix d (d ⊕ p) ℝ := Matrix.of fun i => Sum.elim ((1 : Matrix d d ℝ) i) (fun _ => 0)
  have hW : W.submatrix id Sum.inl = 1 := by ext; rfl
  have h' := hs W
  rw [hp, map_zero, hW, det_one] at h'
  exact zero_ne_one h'

def gram (W : Matrix d p ℝ) (t : ι → p → ℤ) (s : ι → ι → p → ℤ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => (sqLen W (t i) + sqLen W (t j) - sqLen W (s i j)) / 2

def gramPoly (d : Type) [Fintype d] (t : ι → p → ℤ) (s : ι → ι → p → ℤ) :
    Matrix ι ι (MvPolynomial (d × p) ℚ) :=
  Matrix.of fun i j => MvPolynomial.C (1/2 : ℚ) *
    (sqPoly d (t i) + sqPoly d (t j) - sqPoly d (s i j))

theorem spec_minor [Fintype k] [DecidableEq k] (W : Matrix d p ℝ)
    (t : ι → p → ℤ) (s : ι → ι → p → ℤ) (r c : k → ι) :
    spec W ((gramPoly d t s).submatrix r c).det =
      ((gram W t s).submatrix r c).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change spec W ((gramPoly d t s) (r i) (c j)) = gram W t s (r i) (c j)
  have hf : spec W (MvPolynomial.C (1/2 : ℚ)) = 1/2 := by
    simp [spec]
  simp only [gramPoly, gram, of_apply, map_mul, hf, map_add, map_sub, spec_sqPoly]
  ring

def Realizes (V : Matrix d p ℝ) (t : ι → p → ℤ) (s : ι → ι → p → ℤ)
    (x : ι → d → ℝ) : Prop :=
  (∀ i, sqLen V (t i) = x i ⬝ᵥ x i) ∧
  (∀ i j, sqLen V (s i j) = (x i - x j) ⬝ᵥ (x i - x j))

theorem gram_at_template {V : Matrix d p ℝ} {t : ι → p → ℤ}
    {s : ι → ι → p → ℤ} {x : ι → d → ℝ} (hx : Realizes V t s x) (i j : ι) :
    gram V t s i j = x i ⬝ᵥ x j := by
  simp only [gram, of_apply, hx.1, hx.2, sub_dotProduct, dotProduct_sub, dotProduct_comm (x j) (x i)]
  ring

/-- The polynomial itself vanishes, for arbitrary row and column selections. -/
theorem augmented_minor [Fintype k] [DecidableEq k] {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (r c : k → ι) (hk : Fintype.card d < Fintype.card k) :
    ((gramPoly d t s).submatrix r c).det = 0 := by
  apply AlgebraicIndependent.eq_zero_of_aeval_eq_zero hV
  change spec V _ = 0
  rw [spec_minor]
  let A : Matrix k d ℝ := Matrix.of (x ∘ r)
  let B : Matrix k d ℝ := Matrix.of (x ∘ c)
  have h : (gram V t s).submatrix r c = A * Bᵀ := by
    ext i j
    exact gram_at_template hx _ _
  rw [h]
  by_contra hne
  have he := rank_of_isUnit (A * Bᵀ) ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  apply not_le.mpr hk
  rw [← he]
  exact (rank_mul_le_left A Bᵀ).trans (rank_le_card_width A)

theorem deformed_minor [Fintype k] [DecidableEq k] {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (W : Matrix d p ℝ) (r c : k → ι) (hk : Fintype.card d < Fintype.card k) :
    ((gram W t s).submatrix r c).det = 0 := by
  rw [← spec_minor, augmented_minor hV hx r c hk, map_zero]



/-- All symmetry constraints are polynomial identities as well. -/
theorem gram_symmetric {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (W : Matrix d p ℝ) (i j : ι) : gram W t s i j = gram W t s j i := by
  have h : sqLen V (s i j) = sqLen V (s j i) := by
    rw [hx.2, hx.2, ← neg_sub, neg_dotProduct, dotProduct_neg, neg_neg]
  simp only [gram, of_apply, same_square_all V hV _ _ h W, add_comm (sqLen W (t i))]

theorem gram_diag {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (W : Matrix d p ℝ) (i : ι) : gram W t s i i = sqLen W (t i) := by
  have hz (A : Matrix d p ℝ) : sqLen A 0 = 0 := by simp [sqLen, pt, mulVec, dotProduct]
  have h : sqLen V (s i i) = sqLen V 0 := by simp [hx.2, hz]
  simp only [gram, of_apply, same_square_all V hV _ _ h W, hz]
  ring

/-- A continuous real symmetric family stays positive definite near a positive member. -/
theorem positive_near {Y : Type} [TopologicalSpace Y] (A : Y → Matrix d d ℝ)
    (ha : Continuous A) (hs : ∀ y, (A y).IsHermitian) (y : Y) (hp : (A y).PosDef) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, (A z).PosDef := by
  let S : Set (Y × (d → ℝ)) := {w | 0 < w.2 ⬝ᵥ (A w.1) *ᵥ w.2}
  have hS : IsOpen S := by
    refine isOpen_lt continuous_const ?_
    have hc : Continuous (fun w : Y × (d → ℝ) => (A w.1) *ᵥ w.2) :=
      (ha.comp continuous_fst).matrix_mulVec continuous_snd
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp hc)
  have hin : ({y} : Set Y) ×ˢ Metric.sphere (0 : d → ℝ) 1 ⊆ S := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = y at hu
    subst u
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    change 0 < v ⬝ᵥ (A y) *ᵥ v
    simpa using hp.2 v hv0
  obtain ⟨U,T,hU,_,hy,hT,h⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hS hin
  refine ⟨U,hU,hy rfl,fun z hz => ⟨hs z,fun v hv => ?_⟩⟩
  have hv' : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : d → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have ht : 0 < (‖v‖⁻¹ • v) ⬝ᵥ (A z) *ᵥ (‖v‖⁻¹ • v) := h (a := (z,_)) ⟨hz,hT hv'⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at ht
  have ha' : 0 ≤ ‖v‖⁻¹ := by positivity
  simpa using pos_of_mul_pos_right (pos_of_mul_pos_right ht ha') ha'

theorem sqLen_continuous (t : p → ℤ) :
    Continuous (fun W : Matrix d p ℝ => sqLen W t) := by
  let f := fun W : Matrix d p ℝ => pt W t
  have hf : Continuous f := continuous_id.matrix_mulVec continuous_const
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hf)

def anchor (x : ι → d → ℝ) (a : d → ι) : Matrix d d ℝ := Matrix.of (x ∘ a)

theorem gram_positive [DecidableEq d] {V : Matrix d p ℝ} {t : ι → p → ℤ}
    {s : ι → ι → p → ℤ} {x : ι → d → ℝ} (hx : Realizes V t s x)
    (a : d → ι) (ha : IsUnit (anchor x a).det) : ((gram V t s).submatrix a a).PosDef := by
  let B := anchor x a
  have h : (gram V t s).submatrix a a = B * Bᵀ := by
    ext i j
    exact gram_at_template hx _ _
  rw [h]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose], ?_⟩
  intro v hv
  have hB : IsUnit Bᵀ := (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact ha)
  have hs : Bᵀ *ᵥ v ≠ 0 := fun h' => hv (mulVec_injective_of_isUnit hB (h'.trans (mulVec_zero _).symm))
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hs))
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The same open set works for arbitrary augmentation, since it tests only the base block. -/
theorem anchor_neighborhood [DecidableEq d] {V : Matrix d (d ⊕ p) ℝ}
    (hV : generic V) {t : ι → (d ⊕ p) → ℤ} {s : ι → ι → (d ⊕ p) → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x) (a : d → ι) (ha : IsUnit (anchor x a).det) :
    ∃ U : Set (Matrix d (d ⊕ p) ℝ), IsOpen U ∧ V ∈ U ∧ ∀ W ∈ U,
      ((gram W t s).submatrix a a).PosDef ∧ IsUnit (W.submatrix id Sum.inl).det := by
  let A := fun W : Matrix d (d ⊕ p) ℝ => (gram W t s).submatrix a a
  have hc : Continuous A := by
    exact continuous_matrix fun i j =>
      (((sqLen_continuous _).add (sqLen_continuous _)).sub (sqLen_continuous _)).div_const 2
  have hs (W) : (A W).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact gram_symmetric hV hx W _ _
  obtain ⟨U,hU,hv,h⟩ := positive_near A hc hs V (gram_positive hx a ha)
  have hm : Continuous (fun W : Matrix d (d ⊕ p) ℝ => W.submatrix id Sum.inl) :=
    continuous_matrix fun i j => (continuous_apply (Sum.inl j)).comp (continuous_apply i)
  refine ⟨_,hU.inter (isOpen_ne_fun hm.matrix_det continuous_const),⟨hv,?_⟩,
    fun W hw => ⟨h W hw.1,isUnit_iff_ne_zero.mpr hw.2⟩⟩
  exact (prefix_invertible V hV).ne_zero

/-- Each entry of the Schur complement is zero by a bordered minor, without
assuming the rank or positive semidefiniteness of the deformed augmentation. -/
theorem schur_vanish [DecidableEq d] {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (W : Matrix d p ℝ) (a : d → ι) (ha : ((gram W t s).submatrix a a).PosDef)
    (i j : ι) :
    gram W t s i j = (fun l => gram W t s (a l) i) ⬝ᵥ
      ((gram W t s).submatrix a a)⁻¹ *ᵥ (fun l => gram W t s (a l) j) := by
  let G := gram W t s
  let A := G.submatrix a a
  let B : Matrix d Unit ℝ := Matrix.of fun l _ => G (a l) j
  let C : Matrix Unit d ℝ := Matrix.of fun _ l => G i (a l)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => G i j
  let r := fun z : ι => Sum.elim a (fun _ : Unit => z)
  have h : (fromBlocks A B C D).det = 0 := by
    have he : fromBlocks A B C D = G.submatrix (r i) (r j) := by
      ext i j; cases i <;> cases j <;> rfl
    rw [he]
    exact deformed_minor hV hx W _ _ (by simp)
  letI : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (D - C * A⁻¹ * B)] at h
  rw [Matrix.sub_apply] at h
  have he := sub_eq_zero.mp (mul_eq_zero.mp h |>.resolve_left ha.det_pos.ne')
  rw [Matrix.mul_assoc] at he
  have e : (fun l => gram W t s (a l) i) = fun l => G i (a l) :=
    funext fun l => gram_symmetric hV hx W _ _
  rw [e]
  exact he

/-- Realization of the entire deformed configuration in the original dimension,
including arbitrarily many extra anchors. -/
theorem deformed_realization [DecidableEq d] {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (W : Matrix d p ℝ) (a : d → ι) (ha : ((gram W t s).submatrix a a).PosDef) :
    ∃ y : ι → d → ℝ, Realizes W t s y ∧ ∀ i j, gram W t s i j = y i ⬝ᵥ y j := by
  obtain ⟨B,hB⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha.inv.posSemidef
  rw [conjTranspose_eq_transpose_of_trivial] at hB
  let y := fun i => B *ᵥ (fun l => gram W t s (a l) i)
  have he (i j) : gram W t s i j = y i ⬝ᵥ y j := by
    rw [schur_vanish hV hx W a ha, hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hd (i) : sqLen W (t i) = y i ⬝ᵥ y i := (gram_diag hV hx W i).symm.trans (he i i)
  refine ⟨y,⟨hd,?_⟩,he⟩
  intro i j
  have h := he i j
  simp only [gram, of_apply] at h
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (y j) (y i)]
  linarith [hd i, hd j]

theorem deformed_psd [DecidableEq d] [Fintype ι] {V : Matrix d p ℝ}
    (hV : generic V) {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x)
    (W : Matrix d p ℝ) (a : d → ι) (ha : ((gram W t s).submatrix a a).PosDef) :
    (gram W t s).PosSemidef := by
  obtain ⟨y,_,he⟩ := deformed_realization hV hx W a ha
  let B : Matrix ι d ℝ := Matrix.of y
  have h : gram W t s = B * Bᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact he i j
  rw [h]
  exact posSemidef_self_mul_conjTranspose B


section Density
open MvPolynomial

/-- Positive upper density on arbitrarily large grids forces a vanishing polynomial to be zero.
The grid may in particular be an integer box embedded into the reals. -/
theorem grid_zariski {n : ℕ} (Y : Set (Fin n → ℝ))
    (hy : ∃ c : ℚ≥0, 0 < c ∧ ∀ N : ℕ, ∃ S : Finset ℝ, N < S.card ∧
      ∃ T : Finset (Fin n → ℝ), (T : Set _) ⊆ Y ∧
        T ⊆ Fintype.piFinset (fun _ => S) ∧ c ≤ (T.card : ℚ≥0) / (S.card : ℚ≥0)^n)
    (P : MvPolynomial (Fin n) ℝ) (hP : ∀ t ∈ Y, eval t P = 0) : P = 0 := by
  classical
  by_contra hp
  obtain ⟨c,hc,H⟩ := hy
  obtain ⟨N,hN⟩ := exists_nat_gt ((P.totalDegree : ℚ≥0) / c)
  obtain ⟨S,hS,T,hs,ht,hc'⟩ := H N
  have hs' : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hS
  have hl : (P.totalDegree : ℚ≥0) / S.card < c := by
    rw [div_lt_iff₀ hs', mul_comm]
    exact (div_lt_iff₀ hc).mp (lt_trans hN (by exact_mod_cast hS))
  apply (not_le.mpr hl)
  refine hc'.trans (le_trans ?_ (schwartz_zippel_totalDegree hp S))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (show T ⊆ _ from fun t h =>
    Finset.mem_filter.mpr ⟨ht h,hP t (hs h)⟩)

/-- The product trick selects one color that works for all polynomials simultaneously. -/
theorem dense_color {n : ℕ} {I : Type} [Fintype I]
    (color : ι → I) (proj : ι → Fin n → ℝ)
    (h : ∀ P : MvPolynomial (Fin n) ℝ, (∀ i, eval (proj i) P = 0) → P = 0) :
    ∃ a : I, ∀ P : MvPolynomial (Fin n) ℝ, (∀ i, color i = a → eval (proj i) P = 0) → P = 0 := by
  classical
  by_contra! he
  choose P hP hne using he
  have hprod : ∏ i, P i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  apply hprod
  apply h
  intro i
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (color i)) (hP _ i rfl)

end Density

/-- Tychonoff compactness replaces diagonal extraction and also covers uncountable index sets. -/
theorem stable_signs (R : ι → ι → Bool → Bool → Prop)
    (h : ∀ S : Finset ι, ∃ f : ι → Bool, ∀ i ∈ S, ∀ j ∈ S, R i j (f i) (f j)) :
    ∃ f : ι → Bool, ∀ i j, R i j (f i) (f j) := by
  classical
  let C := fun z : ι × ι => {f : ι → Bool | R z.1 z.2 (f z.1) (f z.2)}
  have hc (z) : IsClosed (C z) := by
    let D := {p : Bool × Bool | R z.1 z.2 p.1 p.2}
    have herr : Continuous (fun f : ι → Bool => (f z.1, f z.2)) :=
      (continuous_apply z.1).prodMk (continuous_apply z.2)
    exact (Set.toFinite D).isClosed.preimage herr
  have hf (T : Finset (ι × ι)) : (Set.univ ∩ ⋂ z ∈ T, C z).Nonempty := by
    obtain ⟨f,hf⟩ := h ((T.image Prod.fst) ∪ (T.image Prod.snd))
    refine ⟨f,Set.mem_univ _,Set.mem_iInter.mpr fun z => Set.mem_iInter.mpr fun hz => ?_⟩
    exact hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
      _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
  obtain ⟨f,_,hf⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  exact ⟨f,fun i j => Set.mem_iInter.mp hf (i,j)⟩

namespace Roots


variable {I X : Type} [DecidableEq I]

def unit (a z : I) : Int := if z = a then 1 else 0
def root (a b z : I) := unit a z - unit b z

theorem bounds (a b z : I) : -1 ≤ root a b z ∧ root a b z ≤ 1 := by
  unfold root unit
  split <;> split <;> omega

theorem cross {a b c d p q : I} (ha : a ≠ b) (hc : c ≠ d)
    (e : ∀ z, root a b z - root c d z = root p q z) : a = c ∨ b = d := by
  by_cases h : a = c
  · exact Or.inl h
  by_cases k : b = d
  · exact Or.inr k
  have ta := e a
  have td := e d
  by_cases u : a = d
  · have t := bounds p q a
    rw [← ta] at t
    subst d
    simp [root,unit,ha,h] at t
  have ap : a = p := by
    simp [root,unit,ha,h,u] at ta
    by_cases ep : a = p
    · exact ep
    simp [ep] at ta
    split at ta <;> omega
  have dp : d = p := by
    simp [root,unit,Ne.symm hc,Ne.symm k,Ne.symm u] at td
    by_cases ep : d = p
    · exact ep
    simp [ep] at td
    split at td <;> omega
  exact False.elim (u (ap.trans dp.symm))

omit [DecidableEq I] in
theorem alternative (f g : X → I) (h : ∀ x y, f x = f y ∨ g x = g y) :
    (∀ x y, f x = f y) ∨ (∀ x y, g x = g y) := by
  by_cases a : ∀ x y, f x = f y
  · exact Or.inl a
  apply Or.inr
  apply Classical.byContradiction
  intro b
  apply a
  intro x y
  apply Classical.byContradiction
  intro e
  apply b
  have gxy := (h x y).resolve_left e
  have c (z : X) : g x = g z := by
    rcases h x z with u|v
    · exact gxy.trans ((h y z).resolve_left (fun t => e (u.trans t.symm)))
    · exact v
  exact fun i j => (c i).symm.trans (c j)

theorem pure {f g : X → I} (hne : ∀ x, f x ≠ g x)
    (hd : ∀ x y, ∃ a b, ∀ z, root (f x) (g x) z - root (f y) (g y) z = root a b z) :
    (∀ x y, f x = f y) ∨ (∀ x y, g x = g y) := by
  apply alternative
  intro x y
  obtain ⟨p,q,h⟩ := hd x y
  exact cross (hne x) (hne y) h

/-- Zero labels are allowed. A global sign and one fixed shift
put the entire set of tails among the coordinate vectors. -/
theorem embed (f g : X → I) (defaultIndex : I)
    (hd : ∀ x y, ∃ a b, ∀ z, root (f x) (g x) z - root (f y) (g y) z = root a b z) :
    ∃ (s : Int) (j : I) (i : X → I), (s = 1 ∨ s = -1) ∧
      ∀ x z, s * root (f x) (g x) z + unit j z = unit (i x) z := by
  by_cases e : ∃ x, f x ≠ g x
  · obtain ⟨x,hx⟩ := e
    let U := {x : X // f x ≠ g x}
    let u : U := ⟨x,hx⟩
    have k := pure (f := fun v : U => f v.val) (g := fun v : U => g v.val)
      (fun v => v.property) (fun v w => hd v.val w.val)
    rcases k with h|h
    · refine ⟨-1,f x,fun y => if f y = g y then f x else g y,Or.inr rfl,?_⟩
      intro y z
      by_cases t : f y = g y
      · simp [root,t]
      · have v : f y = f x := h ⟨y,t⟩ u
        simp only [if_neg t]
        rw [root,v]
        omega
    · refine ⟨1,g x,fun y => if f y = g y then g x else f y,Or.inl rfl,?_⟩
      intro y z
      by_cases t : f y = g y
      · simp [root,t]
      · have v : g y = g x := h ⟨y,t⟩ u
        simp only [if_neg t]
        rw [root,v]
        omega
  · refine ⟨1,defaultIndex,fun _ => defaultIndex,Or.inl rfl,?_⟩
    intro x z
    have t : f x = g x := Classical.byContradiction (fun n => e ⟨x,n⟩)
    simp [root,t]


end Roots

/-- Exact orthogonal map from a Gram equality and one invertible base. -/
theorem orthogonal_map [DecidableEq d] (x y : ι → d → ℝ)
    (a : d → ι) (ha : IsUnit (anchor x a).det)
    (h : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) :
    ∃ Q : Matrix d d ℝ, Qᵀ * Q = 1 ∧ ∀ i, Q *ᵥ y i = x i := by
  let A := anchor x a
  let B := anchor y a
  have hG : A * Aᵀ = B * Bᵀ := by ext i j; exact h _ _
  let Q := A⁻¹ * B
  have hQQ : Q * Qᵀ = 1 := by
    have hat : IsUnit Aᵀ.det := by rw [det_transpose]; exact ha
    unfold Q
    rw [transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc, ← Matrix.mul_assoc B,
        ← hG, Matrix.mul_assoc A, mul_nonsing_inv _ hat, Matrix.mul_one, nonsing_inv_mul _ ha]
  refine ⟨Q,mul_eq_one_comm.mp hQQ,?_⟩
  intro i
  have h' : B *ᵥ y i = A *ᵥ x i := funext (fun j => (h (a j) i).symm)
  unfold Q
  rw [← mulVec_mulVec, h', mulVec_mulVec, nonsing_inv_mul _ ha, one_mulVec]

theorem outer_product_frobenius_id {p : Type} [Fintype p] (t s : p → ℝ) :
    ∑ i : p, ∑ j : p, (t i * t j - s i * s j) ^ 2 =
      ((∑ i : p, (t i - s i) ^ 2) * (∑ j : p, (t j + s j) ^ 2) +
       (∑ i : p, (t i - s i) * (t i + s i)) ^ 2) / 2 := by
  have hpt : ∀ i j : p,
      t i * t j - s i * s j =
        ((t i - s i) * (t j + s j) + (t i + s i) * (t j - s j)) / 2 := by
    intro i j; ring
  simp_rw [hpt]
  have hsq : ∀ a b : ℝ, ((a + b) / 2) ^ 2 = (a ^ 2 + b ^ 2 + 2 * a * b) / 4 := by
    intro a b; ring
  simp_rw [hsq]
  -- Expand each double sum cleanly
  have h1 : ∑ i : p, ∑ j : p, ((t i - s i) * (t j + s j)) ^ 2 =
      (∑ i : p, (t i - s i) ^ 2) * (∑ j : p, (t j + s j) ^ 2) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : p, ∑ j : p, ((t i + s i) * (t j - s j)) ^ 2 =
      (∑ i : p, (t i - s i) ^ 2) * (∑ j : p, (t j + s j) ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i : p, ∑ j : p,
      ((t i - s i) * (t j + s j)) * ((t i + s i) * (t j - s j)) =
      (∑ i : p, (t i - s i) * (t i + s i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    ∑ i : p, ∑ j : p,
        (((t i - s i) * (t j + s j)) ^ 2 + ((t i + s i) * (t j - s j)) ^ 2 +
          2 * ((t i - s i) * (t j + s j)) * ((t i + s i) * (t j - s j))) / 4
      = ((∑ i : p, ∑ j : p, ((t i - s i) * (t j + s j)) ^ 2) +
         (∑ i : p, ∑ j : p, ((t i + s i) * (t j - s j)) ^ 2) +
         2 * (∑ i : p, ∑ j : p,
           ((t i - s i) * (t j + s j)) * ((t i + s i) * (t j - s j)))) / 4 := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    _ = ((∑ i : p, (t i - s i) ^ 2) * (∑ j : p, (t j + s j) ^ 2) +
         (∑ i : p, (t i - s i) * (t i + s i)) ^ 2) / 2 := by
          rw [h1, h2, h3]; ring

theorem outer_product_diff_bound {p : Type} [Fintype p] (t s : p → ℝ)
    (hdot : 0 ≤ ∑ i : p, t i * s i) :
    (∑ i : p, (t i - s i) ^ 2) * (∑ i : p, (t i) ^ 2) ≤
      2 * ∑ i : p, ∑ j : p, (t i * t j - s i * s j) ^ 2 := by
  rw [outer_product_frobenius_id]
  have hv : ∑ i : p, (t i) ^ 2 ≤ ∑ i : p, (t i + s i) ^ 2 := by
    have hdiff : ∑ i : p, (t i + s i) ^ 2 - ∑ i : p, (t i) ^ 2 =
        2 * (∑ i : p, t i * s i) + ∑ i : p, (s i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hs2 : 0 ≤ ∑ i : p, (s i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hu : 0 ≤ ∑ i : p, (t i - s i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : 0 ≤ (∑ i : p, (t i - s i) * (t i + s i)) ^ 2 := sq_nonneg _
  nlinarith

/-- Core Gram recovery identity of C2_DISTANCE:
    If L is invertible, H is invertible, and Lᵀ L = Lᵀ X H⁻¹ Xᵀ L, then
    X is invertible and H = Xᵀ X. -/
theorem gram_recovery {d : Type} [Fintype d] [DecidableEq d] (L X H : Matrix d d ℝ)
    (hL : IsUnit L.det) (hH : IsUnit H.det)
    (heq : Lᵀ * L = Lᵀ * X * H⁻¹ * Xᵀ * L) :
    IsUnit X.det ∧ H = Xᵀ * X := by
  -- Cancel Lᵀ on the left and L on the right
  have hLT : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hL
  have hstep1 : (1 : Matrix d d ℝ) = X * H⁻¹ * Xᵀ := by
    have h1 := congrArg (fun M => Lᵀ⁻¹ * M * L⁻¹) heq
    simp only [Matrix.mul_assoc] at h1
    have hLmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
    have hLTmul : Lᵀ⁻¹ * Lᵀ = 1 := Matrix.nonsing_inv_mul Lᵀ hLT
    calc
      (1 : Matrix d d ℝ)
          = (Lᵀ⁻¹ * Lᵀ) * (L * L⁻¹) := by rw [hLTmul, hLmul, Matrix.mul_one]
      _ = Lᵀ⁻¹ * (Lᵀ * L) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Lᵀ⁻¹ * (Lᵀ * X * H⁻¹ * Xᵀ * L) * L⁻¹ := by rw [heq]
      _ = (Lᵀ⁻¹ * Lᵀ) * (X * (H⁻¹ * (Xᵀ * (L * L⁻¹)))) := by simp only [Matrix.mul_assoc]
      _ = X * H⁻¹ * Xᵀ := by rw [hLTmul, hLmul]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  -- Deduce det X is a unit
  have hX : IsUnit X.det := by
    have hdet := congrArg Matrix.det hstep1
    simp only [Matrix.det_one, Matrix.det_mul, Matrix.det_transpose] at hdet
    exact isUnit_of_mul_eq_one X.det (H⁻¹.det * X.det) (by linarith [hdet])
  have hXT : IsUnit Xᵀ.det := by simpa [Matrix.det_transpose] using hX
  -- Recover H = Xᵀ * X
  have hH_eq : H = Xᵀ * X := by
    have hinv : H⁻¹ = X⁻¹ * Xᵀ⁻¹ := by
      have h1 := congrArg (fun M => X⁻¹ * M * Xᵀ⁻¹) hstep1
      have hXmul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX
      have hXTmul : Xᵀ * Xᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Xᵀ hXT
      calc
        H⁻¹ = (X⁻¹ * X) * H⁻¹ * (Xᵀ * Xᵀ⁻¹) := by rw [hXmul, hXTmul, Matrix.one_mul, Matrix.mul_one]
        _ = X⁻¹ * (X * H⁻¹ * Xᵀ) * Xᵀ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = X⁻¹ * 1 * Xᵀ⁻¹ := by rw [← hstep1]
        _ = X⁻¹ * Xᵀ⁻¹ := by rw [Matrix.mul_one]
    have hprod : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH
    have hXTX_inv : (Xᵀ * X) * (X⁻¹ * Xᵀ⁻¹) = 1 := by
      have hXmul : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX
      have hXTmul : Xᵀ * Xᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Xᵀ hXT
      calc
        (Xᵀ * X) * (X⁻¹ * Xᵀ⁻¹) = Xᵀ * ((X * X⁻¹) * Xᵀ⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * Xᵀ⁻¹ := by rw [hXmul, Matrix.one_mul]
        _ = 1 := hXTmul
    calc
      H = H * 1 := (Matrix.mul_one H).symm
      _ = H * ((X⁻¹ * Xᵀ⁻¹) * (Xᵀ * X)) := by
            have h1 : (X⁻¹ * Xᵀ⁻¹) * (Xᵀ * X) = 1 := by
              have hXTmul : Xᵀ⁻¹ * Xᵀ = 1 := Matrix.nonsing_inv_mul Xᵀ hXT
              have hXmul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX
              calc
                (X⁻¹ * Xᵀ⁻¹) * (Xᵀ * X) = X⁻¹ * ((Xᵀ⁻¹ * Xᵀ) * X) := by simp only [Matrix.mul_assoc]
                _ = X⁻¹ * X := by rw [hXTmul, Matrix.one_mul]
                _ = 1 := hXmul
            rw [h1]
      _ = (H * H⁻¹) * (Xᵀ * X) := by rw [← hinv]; simp only [Matrix.mul_assoc]
      _ = Xᵀ * X := by rw [hprod, Matrix.one_mul]
  exact ⟨hX, hH_eq⟩



/-- Real symmetric matrices, as a linear subspace. -/
def Sym (p : Type) : Submodule ℝ (Matrix p p ℝ) where
  carrier := {M | M.IsSymm}
  zero_mem' := IsSymm.ext fun _ _ => rfl
  add_mem' := fun {_ _} hA hB => IsSymm.ext fun i j =>
    congrArg₂ (· + ·) (IsSymm.apply hA i j) (IsSymm.apply hB i j)
  smul_mem' := fun c _ hM => IsSymm.ext fun i j =>
    congrArg (c * ·) (IsSymm.apply hM i j)

def obs (W : Matrix d p ℝ) : Module.Dual ℝ (Sym p) where
  toFun M := (W * M.val * Wᵀ).trace
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem trace_separates [Nonempty d] (U : Set (Matrix d p ℝ)) (hu : IsOpen U)
    (V : Matrix d p ℝ) (hv : V ∈ U) (M : Sym p) (hz : ∀ W ∈ U, obs W M = 0) :
    M = 0 := by
  classical
  have hall (W : Matrix d p ℝ) : (W * M.val * Wᵀ).trace = 0 := by
    have hne (A : Matrix d p ℝ) : ∀ᶠ r : ℝ in 𝓝[>] 0, V + r • A ∈ U := by
      have hc : Continuous (fun r : ℝ => V + r • A) := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds ((hu.preimage hc).mem_nhds (by simp [hv]))
    obtain ⟨r,hr,h₁,h₂⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((hne W).and (hne (-W)))).exists
    have a : ((V + r • W) * M.val * (V + r • W)ᵀ).trace = 0 := hz _ h₁
    have b : ((V + r • -W) * M.val * (V + r • -W)ᵀ).trace = 0 := hz _ h₂
    have c : (V * M.val * Vᵀ).trace = 0 := hz V hv
    simp only [transpose_add, transpose_smul, transpose_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, trace_add, trace_neg,
      trace_smul, smul_eq_mul] at a b
    apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
    linarith
  let l := Classical.arbitrary d
  have hq (v : p → ℝ) : (v ᵥ* M.val) ⬝ᵥ v = 0 := by
    let W : Matrix d p ℝ := Matrix.of fun i => if i = l then v else 0
    have h := hall W
    rw [trace, Finset.sum_eq_single l] at h
    · simpa [W, diag_apply, mul_apply, vecMul, dotProduct] using h
    · intro i _ hi; simp [W, diag_apply, mul_apply, hi]
    · simp
  apply Subtype.ext
  ext i j
  have h := hq (Pi.single i 1 + Pi.single j 1)
  rw [add_vecMul, add_dotProduct, dotProduct_add, dotProduct_add] at h
  have hi := hq (Pi.single i 1)
  have hj := hq (Pi.single j 1)
  simp only [single_vecMul, one_smul, dotProduct_single, mul_one] at h hi hj
  change M.val i j = 0
  have hs : M.val.IsSymm := M.property
  linarith [hs.apply i j]

theorem trace_span [Nonempty d] (U : Set (Matrix d p ℝ)) (hu : IsOpen U)
    (V : Matrix d p ℝ) (hv : V ∈ U) :
    Submodule.span ℝ (obs '' U) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  refine eq_bot_iff.mpr ?_
  intro f hf
  obtain ⟨M,rfl⟩ := (Module.evalEquiv ℝ (Sym p)).surjective f
  have hm : M = 0 := by
    apply trace_separates U hu V hv
    intro W hw
    exact (Submodule.mem_dualAnnihilator _).mp hf (obs W) (Submodule.subset_span ⟨W,hw,rfl⟩)
  simp [hm]

def outerVec (u : p → ℝ) : Sym p :=
  ⟨vecMulVec u u, IsSymm.ext (fun i j => mul_comm (u j) (u i))⟩

theorem obs_outer (W : Matrix d p ℝ) (u : p → ℝ) :
    obs W (outerVec u) = (W *ᵥ u) ⬝ᵥ (W *ᵥ u) := by
  change (W * vecMulVec u u * Wᵀ).trace = _
  refine Finset.sum_congr rfl ?_
  intro i _
  change (W * vecMulVec u u * Wᵀ) i i = (W i ⬝ᵥ u) * (W i ⬝ᵥ u)
  rw [mul_apply, dotProduct, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [vecMulVec]
  ring

def sizeSq (x : p → ℝ) := x ⬝ᵥ x

theorem size_nonneg (x : p → ℝ) : 0 ≤ sizeSq x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem size_as_sum (x : p → ℝ) : sizeSq x = ∑ i, x i ^ 2 := by simp [sizeSq, dotProduct, sq]

theorem cs (x y : p → ℝ) : (x ⬝ᵥ y)^2 ≤ sizeSq x * sizeSq y := by
  rw [size_as_sum, size_as_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ x y

theorem size_mulVec (W : Matrix d p ℝ) (u : p → ℝ) :
    sizeSq (W *ᵥ u) ≤ (∑ i, sizeSq (W i)) * sizeSq u := by
  rw [size_as_sum (W *ᵥ u), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => cs (W i) u

def liftZ (t : p → ℤ) := fun j => (t j : ℝ)

def controlled (D : ι → Sym p) (w : ι → ℝ) : Submodule ℝ (Module.Dual ℝ (Sym p)) where
  carrier := {f | ∃ C : ℝ, ∀ i, (f (D i))^2 ≤ C * w i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨A,ha⟩ ⟨B,hb⟩
    refine ⟨2*(A+B),fun i => ?_⟩
    simp only [LinearMap.add_apply]
    nlinarith [ha i, hb i, sq_nonneg (f (D i) - g (D i))]
  smul_mem' := by
    rintro c f ⟨A,ha⟩
    refine ⟨c^2*A, fun i => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)

def entry (i j : p) : Module.Dual ℝ (Sym p) where
  toFun A := A.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Uniform control of every dual observable from the common neighborhood of realizations. -/
theorem bound_dual [Nonempty d] {V : Matrix d p ℝ} {t : ι → p → ℤ}
    {s : ι → ι → p → ℤ}
    (U : Set (Matrix d p ℝ)) (hu : IsOpen U) (hv : V ∈ U)
    (hy : ∀ W ∈ U, ∃ y : ι → d → ℝ, Realizes W t s y)
    (i : ι) (f : Module.Dual ℝ (Sym p)) :
    ∃ C : ℝ, ∀ z, (f (outerVec (liftZ (t z)) - outerVec (liftZ (s i z))))^2 ≤
      C * (1 + sizeSq (liftZ (t z))) := by
  let D := fun z => outerVec (liftZ (t z)) - outerVec (liftZ (s i z))
  let w := fun z => 1 + sizeSq (liftZ (t z))
  suffices h : Submodule.span ℝ (obs '' U) ≤ controlled D w by
    exact h ((trace_span U hu V hv).symm ▸ (show f ∈ (⊤ : Submodule ℝ _) from trivial))
  apply Submodule.span_le.mpr
  rintro _ ⟨W,hw,rfl⟩
  obtain ⟨y,hy⟩ := hy W hw
  let A := sizeSq (y i)
  let B := ∑ j, sizeSq (W j)
  have ha : 0 ≤ A := size_nonneg _
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => size_nonneg _
  refine ⟨8*A*B + 2*A^2, fun z => ?_⟩
  have hz : sizeSq (y z) ≤ B * sizeSq (liftZ (t z)) := by
    unfold sizeSq
    rw [← hy.1]
    exact size_mulVec W _
  change (obs W (_ - _))^2 ≤ _
  rw [map_sub, obs_outer, obs_outer]
  change (sqLen W (t z) - sqLen W (s i z))^2 ≤ _
  rw [hy.1, hy.2, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (y z) (y i)]
  change (_ - (A - _ - _))^2 ≤ _ * (1 + sizeSq (liftZ (t z)))
  have hcs : (y i ⬝ᵥ y z)^2 ≤ A * (B * sizeSq (liftZ (t z))) :=
    (cs _ _).trans (mul_le_mul_of_nonneg_left hz ha)
  nlinarith only [hcs, mul_nonneg ha hb,
    mul_nonneg (sq_nonneg A) (size_nonneg (liftZ (t z))),
    sq_nonneg (2*(y i ⬝ᵥ y z) + A)]


/-- A nonzero integral vector has squared norm at least one. -/
theorem one_le_size (t : p → ℤ) (ht : t ≠ 0) : 1 ≤ sizeSq (liftZ t) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  rw [size_as_sum]
  have hi' : (1 : ℤ) ≤ (t i)^2 := by
    have : t i ≠ 0 := hi
    exact Int.add_one_le_of_lt (sq_pos_of_ne_zero this)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => liftZ t j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  change (1 : ℝ) ≤ (t i : ℝ)^2
  exact_mod_cast hi'

/-- The label differences along any fixed anchor form a finite set. -/
theorem finite_offset [Nonempty d] {V : Matrix d p ℝ} {t : ι → p → ℤ}
    {s : ι → ι → p → ℤ}
    (U : Set (Matrix d p ℝ)) (hu : IsOpen U) (hv : V ∈ U)
    (hy : ∀ W ∈ U, ∃ y : ι → d → ℝ, Realizes W t s y)
    (ht : ∀ z, t z ≠ 0) (i : ι) (ho : ∀ z, 0 ≤ liftZ (t z) ⬝ᵥ liftZ (s i z)) :
    (Set.range fun z => t z - s i z).Finite := by
  choose B hB using fun j k => bound_dual U hu hv hy i (entry j k)
  let C := ∑ j, ∑ k, B j k
  have hsum (z) :
      (∑ j, ∑ k, (liftZ (t z) j * liftZ (t z) k - liftZ (s i z) j * liftZ (s i z) k)^2)
        ≤ C * (1 + sizeSq (liftZ (t z))) := by
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => hB j k z
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * |C| + 1)
  have hN' : (1 : ℝ) < N := by linarith [abs_nonneg C]
  apply (Set.Finite.pi' (fun _ : p => Set.finite_Icc (-(N : ℤ)) N)).subset
  rintro _ ⟨z,rfl⟩ j
  have hh := outer_product_diff_bound (liftZ (t z)) (liftZ (s i z)) (ho z)
  rw [← size_as_sum (liftZ (t z))] at hh
  have hs := one_le_size (t z) (ht z)
  have ht' : 0 < sizeSq (liftZ (t z)) := by linarith
  have hc := mul_le_mul_of_nonneg_right (le_abs_self C)
    (show 0 ≤ 1 + sizeSq (liftZ (t z)) by linarith)
  have h : ∑ l, (liftZ (t z) l - liftZ (s i z) l)^2 ≤ 4 * |C| := by
    apply le_of_mul_le_mul_right _ ht'
    nlinarith only [hh, hsum z, hc, mul_le_mul_of_nonneg_left hs (abs_nonneg C)]
  have hj := (Finset.single_le_sum (f := fun l => (liftZ (t z) l - liftZ (s i z) l)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans h
  let m : ℤ := (t z - s i z) j
  have hm : (m : ℝ)^2 ≤ 4 * |C| := by simpa [m, liftZ] using hj
  have hmn : -(N : ℝ) ≤ m ∧ (m : ℝ) ≤ N := by constructor <;> nlinarith
  change -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ)
  exact_mod_cast hmn

/-- Orient each pair independently to obtain the nonnegative scalar products. -/
theorem orient {V : Matrix d p ℝ} {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x) :
    ∃ u : ι → ι → p → ℤ, Realizes V t u x ∧
      ∀ i z, 0 ≤ liftZ (t z) ⬝ᵥ liftZ (u i z) := by
  let u := fun i z => if 0 ≤ liftZ (t z) ⬝ᵥ liftZ (s i z) then s i z else -s i z
  refine ⟨u,⟨hx.1,fun i z => ?_⟩,fun i z => ?_⟩
  · dsimp [u]
    split
    · exact hx.2 _ _
    · rw [← hx.2]
      have h : pt V (-s i z) = -pt V (s i z) := by
        unfold pt
        rw [← mulVec_neg]
        apply congrArg V.mulVec
        ext; simp
      unfold sqLen
      rw [h, neg_dotProduct, dotProduct_neg, neg_neg]
  · dsimp [u]
    split
    · assumption
    · have h : liftZ (-s i z) = -liftZ (s i z) := by ext; simp [liftZ]
      rw [h, dotProduct_neg]
      linarith

/-- The Gram cross terms are affine functions of the point label on each color. -/
theorem affine_cross {V : Matrix d p ℝ} {t : ι → p → ℤ} {s : ι → ι → p → ℤ}
    {x : ι → d → ℝ} (hx : Realizes V t s x) (i z : ι) (b : p → ℤ)
    (hb : t z - s i z = b) :
    x i ⬝ᵥ x z = pt V b ⬝ᵥ pt V (t z) + (x i ⬝ᵥ x i - sqLen V b)/2 := by
  have h : pt V (s i z) = pt V (t z) - pt V b := by
    unfold pt
    rw [← mulVec_sub]
    apply congrArg V.mulVec
    ext j
    rw [← hb]
    simp
  have hz := hx.2 i z
  simp only [sqLen, h, sub_dotProduct, dotProduct_sub, dotProduct_comm (pt V (t z)) (pt V b),
    dotProduct_comm (x z) (x i)] at hz
  have h' := hx.1 z
  unfold sqLen at h' ⊢
  linarith

omit [Fintype d] in
theorem pt_sub (V : Matrix d p ℝ) (t s : p → ℤ) :
    pt V (t - s) = pt V t - pt V s := by
  unfold pt
  rw [← mulVec_sub]
  apply congrArg V.mulVec
  ext; simp

omit [Fintype d] in
theorem pt_neg (V : Matrix d p ℝ) (t : p → ℤ) : pt V (-t) = -pt V t := by
  unfold pt
  rw [← mulVec_neg]
  apply congrArg V.mulVec
  ext; simp

/-- On a color the projected lattice label determines the original point. -/
theorem unique_at_color [DecidableEq d] {V : Matrix d p ℝ} {t : ι → p → ℤ}
    {s : ι → ι → p → ℤ} {x : ι → d → ℝ} (hx : Realizes V t s x)
    (a : d → ι) (ha : IsUnit (anchor x a).det) (z w : ι)
    (ht : t z = t w) (hc : ∀ i, t z - s (a i) z = t w - s (a i) w) : x z = x w := by
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr ha)
  ext i
  change x (a i) ⬝ᵥ x z = x (a i) ⬝ᵥ x w
  rw [affine_cross hx _ _ _ (hc i), affine_cross hx (a i) w _ rfl, ht]

section Polynomial
open MvPolynomial

def affinePoly {n : ℕ} (A : Matrix d (Fin n) ℝ) (c : d → ℝ) (i : d) :
    MvPolynomial (Fin n) ℝ := ∑ j, C (A i j) * X j + C (c i)

omit [Fintype d] in
@[simp] theorem eval_affinePoly {n : ℕ} (A : Matrix d (Fin n) ℝ) (c : d → ℝ)
    (v : Fin n → ℝ) (i : d) :
    eval v (affinePoly A c i) = (A *ᵥ v + c) i := by
  simp [affinePoly, mulVec, dotProduct]

def polyNorm {n : ℕ} (A : Matrix d (Fin n) ℝ) (c : d → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, (affinePoly A c i)^2

@[simp] theorem eval_polyNorm {n : ℕ} (A : Matrix d (Fin n) ℝ) (c : d → ℝ)
    (v : Fin n → ℝ) : eval v (polyNorm A c) = sizeSq (A *ᵥ v + c) := by
  simp [polyNorm, size_as_sum]

def DenseProj {n : ℕ} (r : ι → Fin n → ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin n) ℝ, (∀ z, eval (r z) P = 0) → P = 0

/-- Affine identities verified on the selected color hold on the full real space. -/
theorem affine_extension {n : ℕ} {r : ι → Fin n → ℝ} (hr : DenseProj r)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L.det) (e : Fin n → ℝ)
    (A : Matrix d (Fin n) ℝ) (b : d → ℝ) (u : d → ℝ) (v : Fin n → ℝ) (m : ℝ)
    (h : ∀ z, u ⬝ᵥ (A *ᵥ (L *ᵥ r z + e) + b) = v ⬝ᵥ (L *ᵥ r z + e) + m) :
    ∀ w, u ⬝ᵥ (A *ᵥ w + b) = v ⬝ᵥ w + m := by
  let P : MvPolynomial (Fin n) ℝ :=
    (∑ i, C (u i) * affinePoly (A * L) (A *ᵥ e + b) i) -
    ((∑ i, C (v i) * affinePoly L e i) + C m)
  have he (q) : eval q P = u ⬝ᵥ (A *ᵥ (L *ᵥ q + e) + b) - (v ⬝ᵥ (L *ᵥ q + e) + m) := by
    simp [P, dotProduct, mulVec_add, mulVec_mulVec, add_assoc]
  have hp := hr P fun z => by rw [he, h, sub_self]
  intro w
  have he' := he (L⁻¹ *ᵥ (w - e))
  rw [hp, map_zero, mulVec_mulVec _ L L⁻¹, mul_nonsing_inv _ hL, one_mulVec, sub_add_cancel] at he'
  exact sub_eq_zero.mp he'.symm

theorem norm_extension {n : ℕ} {r : ι → Fin n → ℝ} (hr : DenseProj r)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L.det) (e : Fin n → ℝ)
    (A : Matrix d (Fin n) ℝ) (b : d → ℝ)
    (h : ∀ z, sizeSq (A *ᵥ (L *ᵥ r z + e) + b) = sizeSq (L *ᵥ r z + e)) :
    ∀ w, sizeSq (A *ᵥ w + b) = sizeSq w := by
  let P := polyNorm (A * L) (A *ᵥ e + b) - polyNorm L e
  have he (q) : eval q P = sizeSq (A *ᵥ (L *ᵥ q + e) + b) - sizeSq (L *ᵥ q + e) := by
    simp [P, mulVec_add, mulVec_mulVec, add_assoc]
  have hp := hr P fun z => by rw [he, h, sub_self]
  intro w
  have he' := he (L⁻¹ *ᵥ (w - e))
  rw [hp, map_zero, mulVec_mulVec _ L L⁻¹, mul_nonsing_inv _ hL, one_mulVec, sub_add_cancel] at he'
  exact sub_eq_zero.mp he'.symm
end Polynomial


/-- Comparing the quadratic and linear parts after interpolation. -/
theorem quadratic_linear {n : ℕ} {r : ι → Fin n → ℝ} (hr : DenseProj r)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L.det) (e : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (h : ∀ z, sizeSq (A *ᵥ (L *ᵥ r z + e) + b) = sizeSq (L *ᵥ r z + e)) :
    A * Aᵀ = 1 ∧ ∀ u v m, (∀ z, u ⬝ᵥ (A *ᵥ (L *ᵥ r z + e) + b) =
      v ⬝ᵥ (L *ᵥ r z + e) + m) → Aᵀ *ᵥ u = v := by
  have hn := norm_extension hr L hL e A b h
  have hb : b = 0 := by
    have he := hn 0
    simp [sizeSq] at he
    exact he
  subst b
  simp only [add_zero] at hn
  have hd (x y) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
    have he := hn (x+y)
    simp only [sizeSq, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_comm (A *ᵥ y) (A *ᵥ x), dotProduct_comm y x] at he
    have hx := hn x
    have hy := hn y
    unfold sizeSq at hx hy
    linarith
  constructor
  · apply mul_eq_one_comm.mp
    ext i j
    have he := hd (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, single_dotProduct, one_mul] at he
    change Aᵀ i ⬝ᵥ Aᵀ j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    simpa [Pi.single_apply, Matrix.one_apply] using he
  · intro u v m hm
    have he := affine_extension hr L hL e A 0 u v m hm
    have hm' : m = 0 := by simpa [eq_comm] using he 0
    ext i
    have hi := he (Pi.single i 1)
    rw [add_zero, hm', add_zero, dotProduct_mulVec, dotProduct_single, dotProduct_single,
      mul_one, mul_one] at hi
    rw [mulVec_transpose]
    exact hi

/-- Recover every pair in a finite set of anchors using the same color. -/
theorem recover_color {n : ℕ} {Z : Type} {r : Z → Fin n → ℝ} (hr : DenseProj r)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L.det) (e : Fin n → ℝ)
    (x y : ι → Fin n → ℝ) (a : Fin n → ι) (ha : IsUnit (anchor x a).det)
    (z : Z → Fin n → ℝ) (c : ι → ℝ) (S : Set ι) (hS : ∀ i, a i ∈ S)
    (hn : ∀ j, sizeSq (z j) = sizeSq (L *ᵥ r j + e))
    (hc : ∀ i ∈ S, ∀ j, x i ⬝ᵥ z j = y i ⬝ᵥ (L *ᵥ r j + e) + c i) :
    ∀ i ∈ S, ∀ j ∈ S, x i ⬝ᵥ x j = y i ⬝ᵥ y j := by
  let X := anchor x a
  let Y := anchor y a
  let A := X⁻¹ * Y
  let b := X⁻¹ *ᵥ (c ∘ a)
  have hz (j) : z j = A *ᵥ (L *ᵥ r j + e) + b := by
    have h : X *ᵥ z j = Y *ᵥ (L *ᵥ r j + e) + (c ∘ a) :=
      funext fun i => hc _ (hS i) j
    unfold A b
    rw [← mulVec_mulVec, ← mulVec_add, ← h, mulVec_mulVec, nonsing_inv_mul _ ha, one_mulVec]
  obtain ⟨hQ,hy⟩ := quadratic_linear hr L hL e A b (fun j => (congrArg sizeSq (hz j).symm).trans (hn j))
  have hy' (i) (hi : i ∈ S) : Aᵀ *ᵥ x i = y i := hy _ _ (c i) fun j => by rw [← hz, hc i hi]
  intro i hi j hj
  rw [← hy' i hi, ← hy' j hj, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQ, one_mulVec]

def proj {n : ℕ} (t : (Fin n ⊕ p) → ℤ) : Fin n → ℝ := fun i => t (.inl i)

def tail {D : Type} (t : D ⊕ p → ℤ) : p → ℤ := fun j => t (.inr j)

theorem pt_split {n : ℕ} (V : Matrix (Fin n) (Fin n ⊕ p) ℝ) (t : Fin n ⊕ p → ℤ) :
    pt V t = (V.submatrix id Sum.inl) *ᵥ proj t + pt (V.submatrix id Sum.inr) (tail t) := by
  ext i
  simp [pt, proj, tail, mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype p] in
theorem choose_color {n : ℕ} {t : ι → Fin n ⊕ p → ℤ}
    (h : DenseProj (proj ∘ t)) (ht : (Set.range (tail ∘ t)).Finite)
    (s : ι → ι → Fin n ⊕ p → ℤ) (hs : ∀ i, (Set.range fun z => t z - s i z).Finite)
    (S : Finset ι) :
    ∃ (b : ι → Fin n ⊕ p → ℤ) (e : p → ℤ) (C : Set ι),
      DenseProj (fun z : C => proj (t z)) ∧
      (∀ z ∈ C, tail (t z) = e) ∧ ∀ i ∈ S, ∀ z ∈ C, t z - s i z = b i := by
  classical
  let col := fun z => (tail (t z),fun i : S => t z - s i z)
  have hf : (Set.range col).Finite := by
    apply (ht.prod (Set.Finite.pi' (fun i : S => hs i))).subset
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z,rfl⟩,fun _ => ⟨z,rfl⟩⟩
  letI := hf.fintype
  let f : ι → Set.range col := Set.rangeFactorization col
  obtain ⟨q,hq⟩ := dense_color f _ h
  let C := {z | f z = q}
  let b := fun i => if hi : i ∈ S then q.val.2 ⟨i,hi⟩ else 0
  refine ⟨b,q.val.1,C,?_,?_,?_⟩
  · intro P hp
    exact hq P (fun i hi => hp ⟨i,hi⟩)
  · intro z hz
    exact congrArg (fun v : Set.range col => v.val.1) (show f z = q from hz)
  · intro i hi z hz
    simp only [b, dif_pos hi]
    exact congrArg (fun v : Set.range col => v.val.2 ⟨i,hi⟩) (show f z = q from hz)

theorem finite_gram {n : ℕ} {V : Matrix (Fin n) (Fin n ⊕ p) ℝ} (hV : generic V)
    {t : ι → Fin n ⊕ p → ℤ} {s : ι → ι → Fin n ⊕ p → ℤ}
    {x : ι → Fin n → ℝ} (hx : Realizes V t s x)
    (a : Fin n → ι) (ha : IsUnit (anchor x a).det)
    (hd : DenseProj (proj ∘ t)) (ht : (Set.range (tail ∘ t)).Finite)
    (hs : ∀ i, (Set.range fun z => t z - s i z).Finite) (S : Finset ι) :
    ∃ b : ι → Fin n ⊕ p → ℤ, ∀ i ∈ S, ∀ j ∈ S, x i ⬝ᵥ x j = pt V (b i) ⬝ᵥ pt V (b j) := by
  classical
  let T := S ∪ Finset.univ.image a
  obtain ⟨b,e,C,hr,he,hb⟩ := choose_color hd ht s hs T
  let r := fun z : C => proj (t z)
  let L := V.submatrix id Sum.inl
  let E := pt (V.submatrix id Sum.inr) e
  have hpt (z : C) : pt V (t z) = L *ᵥ r z + E := by rw [pt_split, he _ z.property]
  let c := fun i => (x i ⬝ᵥ x i - sqLen V (b i))/2
  have hS (i) : a i ∈ (T : Set ι) := Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hn (z : C) : sizeSq (x z) = sizeSq (L *ᵥ r z + E) := by
    rw [← hpt]
    exact (hx.1 z).symm
  have hc (i) (hi : i ∈ (T : Set ι)) (z : C) :
      x i ⬝ᵥ x z = pt V (b i) ⬝ᵥ (L *ᵥ r z + E) + c i := by
    rw [← hpt]
    exact affine_cross hx i z _ (hb i hi z z.property)
  have hg := recover_color (r := r) hr L (prefix_invertible V hV) E x (pt V ∘ b) a ha
    (fun z : C => x z) c (T : Set ι) hS hn hc
  exact ⟨b,fun _ hi _ hj => hg _ (Finset.mem_union_left _ hi) _ (Finset.mem_union_left _ hj)⟩


theorem global_gram [Nonempty d] {V : Matrix d p ℝ} (hV : generic V) {t : ι → p → ℤ}
    {s : ι → ι → p → ℤ} {x : ι → d → ℝ} (hx : Realizes V t s x)
    (hf : ∀ S : Finset ι, ∃ b : ι → p → ℤ, ∀ i ∈ S, ∀ j ∈ S,
      x i ⬝ᵥ x j = pt V (b i) ⬝ᵥ pt V (b j)) :
    ∃ b : ι → p → ℤ, (∀ i, b i = t i ∨ b i = -t i) ∧
      (∀ i j, b i - b j = s i j ∨ b i - b j = -s i j) ∧
      ∀ i j, x i ⬝ᵥ x j = pt V (b i) ⬝ᵥ pt V (b j) := by
  classical
  let B := fun i (q : Bool) => if q then t i else -t i
  let R := fun i j q r => x i ⬝ᵥ x j = pt V (B i q) ⬝ᵥ pt V (B j r)
  have hs (S : Finset ι) : ∃ f : ι → Bool, ∀ i ∈ S, ∀ j ∈ S, R i j (f i) (f j) := by
    obtain ⟨b,hb⟩ := hf S
    let f := fun i => decide (b i = t i)
    have h (i) (hi : i ∈ S) : B i (f i) = b i := by
      have he : sqLen V (b i) = sqLen V (t i) := (hb i hi i hi).symm.trans (hx.1 i).symm
      rcases length_unique V hV _ _ he with h|h
      · simp [B,f,h]
      · by_cases g : b i = t i
        · simp [B,f,g]
        · simp only [B,f,decide_eq_true_eq,if_neg g]
          exact h.symm
    refine ⟨f,fun i hi j hj => ?_⟩
    unfold R
    rw [h i hi,h j hj,hb i hi j hj]
  obtain ⟨f,hf'⟩ := stable_signs R hs
  let b := fun i => B i (f i)
  have h (i j) : x i ⬝ᵥ x j = pt V (b i) ⬝ᵥ pt V (b j) := hf' i j
  refine ⟨b,fun i => ?_,fun i j => ?_,h⟩
  · unfold b B; split <;> simp
  · apply length_unique V hV
    rw [hx.2]
    unfold sqLen
    rw [pt_sub]
    simp only [sub_dotProduct, dotProduct_sub,h]

section Templates
variable {I : Type} [Fintype I] [DecidableEq I]

def Allowed (t : d ⊕ I → ℤ) : Prop := ∃ a b : I, tail t = Roots.root a b

def Template (V : Matrix d (d ⊕ I) ℝ) : Set (d → ℝ) :=
  {v | ∃ t : d ⊕ I → ℤ, ∃ i : I, tail t = Roots.unit i ∧ pt V t = v}

omit [Fintype d] [Fintype I] in
theorem allowed_neg {t : d ⊕ I → ℤ} (ht : Allowed t) : Allowed (-t) := by
  obtain ⟨a,b,h⟩ := ht
  refine ⟨b,a,?_⟩
  ext j
  change -tail t j = _
  rw [h]
  unfold Roots.root
  ring

omit [Fintype d] in
theorem tails_finite {t : ι → d ⊕ I → ℤ} (ht : ∀ i, Allowed (t i)) :
    (Set.range (tail ∘ t)).Finite := by
  apply (Set.finite_range (fun q : I × I => Roots.root q.1 q.2)).subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,b,h⟩ := ht i
  exact ⟨(a,b),h.symm⟩

/-- From compatible root labels and a Gram isometry to a single translate of the template.
The origin is included as the image of the common shift label. -/
theorem root_embedding [Nonempty I] [DecidableEq d]
    (V : Matrix d (d ⊕ I) ℝ) (x : ι → d → ℝ) (a : d → ι) (ha : IsUnit (anchor x a).det)
    (b : ι → d ⊕ I → ℤ) (ht : ∀ i, Allowed (b i)) (hs : ∀ i j, Allowed (b i - b j))
    (hg : ∀ i j, x i ⬝ᵥ x j = pt V (b i) ⬝ᵥ pt V (b j)) :
    ∃ (Q : Matrix d d ℝ) (v : d → ℝ), Qᵀ * Q = 1 ∧
      insert 0 (Set.range x) ⊆ (fun y => Q *ᵥ y + v) '' Template V := by
  choose f g hfg using ht
  have hd (i j) : ∃ a b', ∀ l,
      Roots.root (f i) (g i) l - Roots.root (f j) (g j) l = Roots.root a b' l := by
    obtain ⟨u,w,hw⟩ := hs i j
    refine ⟨u,w,fun l => ?_⟩
    rw [← hfg,← hfg,← hw]
    rfl
  obtain ⟨s,k,l,hsgn,hsk⟩ := Roots.embed f g (Classical.arbitrary I) hd
  let T : d ⊕ I → ℤ := Sum.elim (fun _ => 0) (Roots.unit k)
  let c := fun i => if s = 1 then b i else -b i
  have hc (i) : tail (c i + T) = Roots.unit (l i) := by
    ext j
    have h := hsk i j
    rw [← hfg] at h
    rcases hsgn with hh|hh
    · simp [c,hh,tail,T] at h ⊢
      exact h
    · simp [c,hh,tail,T] at h ⊢
      exact h
  have hgc (i j) : x i ⬝ᵥ x j = pt V (c i) ⬝ᵥ pt V (c j) := by
    rw [hg]
    by_cases h : s = 1
    · simp [c,h]
    · simp [c,h,pt_neg,neg_dotProduct,dotProduct_neg]
  obtain ⟨Q,hQ,hx⟩ := orthogonal_map x (pt V ∘ c) a ha hgc
  refine ⟨Q,-(Q *ᵥ pt V T),hQ,?_⟩
  rintro z (rfl|⟨i,rfl⟩)
  · exact ⟨pt V T,⟨T,k,rfl,rfl⟩,add_neg_cancel _⟩
  · refine ⟨pt V (c i + T),⟨_,l i,hc i,rfl⟩,?_⟩
    change Q *ᵥ pt V (c i + T) + -(Q *ᵥ pt V T) = x i
    rw [← sub_eq_add_neg, ← mulVec_sub, ← pt_sub, add_sub_cancel_right]
    exact hx i

/-- From the geometric data and Zariski density of the projected labels to full containment. -/
theorem rigidity_of_dense_projection {n : ℕ} [Nonempty (Fin n)] [Nonempty I]
    {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hV : generic V)
    {t : ι → Fin n ⊕ I → ℤ} {s : ι → ι → Fin n ⊕ I → ℤ}
    {x : ι → Fin n → ℝ} (hx : Realizes V t s x)
    (a : Fin n → ι) (ha : IsUnit (anchor x a).det)
    (ht : ∀ i, Allowed (t i)) (hs : ∀ i j, Allowed (s i j)) (ht0 : ∀ i, t i ≠ 0)
    (hd : DenseProj (proj ∘ t)) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), Qᵀ * Q = 1 ∧
      insert 0 (Set.range x) ⊆ (fun y => Q *ᵥ y + v) '' Template V := by
  obtain ⟨u,hu,ho⟩ := orient hx
  obtain ⟨U,hU,hv,h⟩ := anchor_neighborhood hV hu a ha
  have hdef (W) (hw : W ∈ U) : ∃ y, Realizes W t u y := by
    obtain ⟨y,hy,_⟩ := deformed_realization hV hu W a (h W hw).1
    exact ⟨y,hy⟩
  have hf := fun i => finite_offset U hU hv hdef ht0 i (ho i)
  obtain ⟨b,hb,hbb,hg⟩ := global_gram hV hx (finite_gram hV hu a ha hd (tails_finite ht) hf)
  apply root_embedding V x a ha b _ _ hg
  · intro i
    rcases hb i with he|he
    · rw [he]; exact ht _
    · rw [he]; exact allowed_neg (ht _)
  · intro i j
    rcases hbb i j with he|he
    · rw [he]; exact hs _ _
    · rw [he]; exact allowed_neg (hs _ _)

/-- A positive proportion of distinct projected lattice labels in arbitrarily large
grids suffices. The base may be translated by any prescribed point. -/
theorem rigidity_of_grid_density {n : ℕ} [Nonempty (Fin n)] [Nonempty I]
    {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hV : generic V)
    {t : ι → Fin n ⊕ I → ℤ} {s : ι → ι → Fin n ⊕ I → ℤ}
    {x : ι → Fin n → ℝ} (hx : Realizes V t s x)
    (a : Fin n → ι) (ha : IsUnit (anchor x a).det)
    (ht : ∀ i, Allowed (t i)) (hs : ∀ i j, Allowed (s i j)) (ht0 : ∀ i, t i ≠ 0)
    (hd : ∃ c : ℚ≥0, 0 < c ∧ ∀ N : ℕ, ∃ S : Finset ℝ, N < S.card ∧
      ∃ T : Finset (Fin n → ℝ), (T : Set _) ⊆ Set.range (proj ∘ t) ∧
        T ⊆ Fintype.piFinset (fun _ => S) ∧ c ≤ (T.card : ℚ≥0) / (S.card : ℚ≥0)^n)
    (x₀ : Fin n → ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), Qᵀ * Q = 1 ∧
      (fun u => u + x₀) '' (insert 0 (Set.range x)) ⊆ (fun y => Q *ᵥ y + v) '' Template V := by
  have hr : DenseProj (proj ∘ t) := by
    intro P hP
    apply grid_zariski _ hd P
    rintro _ ⟨z,rfl⟩
    exact hP z
  obtain ⟨Q,v,hQ,hsub⟩ := rigidity_of_dense_projection hV hx a ha ht hs ht0 hr
  refine ⟨Q,v+x₀,hQ,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hsub hz
  exact ⟨y,hy,(add_assoc _ _ _).symm⟩
end Templates

#print axioms spec_sqPoly
#print axioms same_square_all
#print axioms length_unique
#print axioms prefix_invertible
#print axioms spec_minor
#print axioms gram_at_template
#print axioms augmented_minor
#print axioms deformed_minor
#print axioms gram_symmetric
#print axioms gram_diag
#print axioms positive_near
#print axioms sqLen_continuous
#print axioms gram_positive
#print axioms anchor_neighborhood
#print axioms schur_vanish
#print axioms deformed_realization
#print axioms deformed_psd
#print axioms grid_zariski
#print axioms dense_color
#print axioms stable_signs
#print axioms Roots.bounds
#print axioms Roots.cross
#print axioms Roots.alternative
#print axioms Roots.pure
#print axioms Roots.embed
#print axioms orthogonal_map
#print axioms outer_product_frobenius_id
#print axioms outer_product_diff_bound
#print axioms gram_recovery
#print axioms trace_separates
#print axioms trace_span
#print axioms obs_outer
#print axioms size_nonneg
#print axioms size_as_sum
#print axioms cs
#print axioms size_mulVec
#print axioms bound_dual
#print axioms one_le_size
#print axioms finite_offset
#print axioms orient
#print axioms affine_cross
#print axioms pt_sub
#print axioms pt_neg
#print axioms unique_at_color
#print axioms eval_affinePoly
#print axioms eval_polyNorm
#print axioms affine_extension
#print axioms norm_extension
#print axioms quadratic_linear
#print axioms recover_color
#print axioms pt_split
#print axioms choose_color
#print axioms finite_gram
#print axioms global_gram
#print axioms allowed_neg
#print axioms tails_finite
#print axioms root_embedding
#print axioms rigidity_of_dense_projection
#print axioms rigidity_of_grid_density
end Paper2
