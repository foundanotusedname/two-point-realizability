import Pilot.Paper2.DistanceRigidity

/-!
Paper 2, Theorem "Containment from allowed distances".
The norm on coordinate functions below is used only for bounding cubes.
Squared Euclidean distances are written as sizeSq.
-/
open Matrix
noncomputable section
namespace Paper2

set_option maxHeartbeats 800000
variable {n : ℕ} {ι : Type}

/-- Arbitrarily large balls with at least c R^n points, up to a fixed change of radius. -/
def Abundant (x : ι → Fin n → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, ∃ R : ℝ, N ≤ R ∧ ∃ T : Finset ι,
    c * R^n ≤ T.card ∧ ∀ i ∈ T, sizeSq (x i) ≤ R^2

theorem cube_bound (v : Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R) (h : sizeSq v ≤ R^2) :
    ‖v‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [Real.norm_eq_abs]
  have hi : v i ^ 2 ≤ R^2 := by
    rw [size_as_sum] at h
    exact (Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  nlinarith [sq_abs (v i)]

def intGrid (R : ℝ) := Finset.Icc (- (⌈R⌉₊ : ℤ)) (⌈R⌉₊ : ℤ)

theorem intGrid_card (R : ℝ) : (intGrid R).card = 2*⌈R⌉₊+1 := by
  rw [intGrid, Int.card_Icc]
  omega

theorem grid_size {R C : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C) :
    ((intGrid (C*R)).card : ℝ) ≤ (2*C+3)*R := by
  rw [intGrid_card]
  push_cast
  linarith [Nat.ceil_lt_add_one (mul_nonneg hc (by linarith : 0 ≤ R))]

theorem floor_mem_grid {x R : ℝ} (h : |x| ≤ R) : ⌊x⌋ ∈ intGrid R := by
  have h' := h.trans (Nat.le_ceil R)
  rw [abs_le] at h'
  apply Finset.mem_Icc.mpr
  constructor
  · rw [Int.le_floor]
    push_cast
    exact h'.1
  · simpa using Int.floor_le_floor h'.2

theorem cube_count {S : Finset ι} (y : ι → Fin n → ℝ) {R d : ℝ}
    (hr : 1 ≤ R) (hd : 0 < d)
    (hy : ∀ i ∈ S, ‖y i‖ ≤ 2*R)
    (hsep : ∀ i j, ‖y i-y j‖ < d → i = j) :
    (S.card : ℝ) ≤ (2*(4/d)+3)^n * R^n := by
  classical
  let code := fun (i : ι) (j : Fin n) => ⌊y i j * 2/d⌋
  let G := intGrid (4/d*R)
  have hm (i) (hi : i ∈ S) : code i ∈ Fintype.piFinset (fun _ : Fin n => G) := by
    apply Fintype.mem_piFinset.mpr
    intro j
    apply floor_mem_grid
    have h : |y i j| ≤ 2*R := by simpa using (norm_le_pi_norm (y i) j).trans (hy i hi)
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hi : Function.Injective code := by
    intro i j he
    apply hsep
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ d/2)).mpr ?_) (by linarith)
    intro k
    have hp := congrFun he k
    have hl := Int.floor_le (y i k * 2/d)
    have hl' := Int.floor_le (y j k * 2/d)
    have hu := Int.lt_floor_add_one (y i k * 2/d)
    have hu' := Int.lt_floor_add_one (y j k * 2/d)
    unfold code at hp
    rw [hp] at hl hu
    have h1 : (y i k-y j k)*2/d ≤ 1 := by
      rw [sub_mul,sub_div]; linarith
    have h2 : (y j k-y i k)*2/d ≤ 1 := by
      rw [sub_mul,sub_div]; linarith
    rw [div_le_iff₀ hd] at h1 h2
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h := Finset.card_le_card_of_injOn code hm hi.injOn
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← mul_pow]
  exact le_trans (show (S.card : ℝ) ≤ (G.card:ℝ)^n by exact_mod_cast h)
    (pow_le_pow_left₀ (by positivity) (grid_size hr (by positivity)) n)

theorem span_abundant {x : ι → Fin n → ℝ} (hx : Abundant x)
    {ε : ℝ} (he : 0 < ε) (hsep : ∀ i j, ‖x i-x j‖ < ε → i = j) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  classical
  by_contra hs
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hs)
  have hzero (i : ι) : l (x i) = 0 :=
    hker (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  let f : (Fin n → ℝ) →L[ℝ] ℝ := ⟨l, l.continuous_of_finiteDimensional⟩
  obtain ⟨d,hd,hd'⟩ := exists_pos_mul_lt (abs_pos.mpr hv) ‖f‖
  let e := min d ε
  have he' : 0 < e := lt_min hd he
  obtain ⟨c,hc,hX⟩ := hx
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*(4/e)+3)^n / c)
  obtain ⟨R,hR,T,ht,hb⟩ := hX (max 1 (m*‖v‖))
  obtain ⟨hr,hr'⟩ := max_le_iff.mp hR
  let y := fun q : ι × ℕ => x q.1 + (q.2:ℝ) • v
  have HY : ∀ i ∈ T ×ˢ Finset.range m, ‖y i‖ ≤ 2*R := by
    rintro ⟨i,k⟩ h
    obtain ⟨hi,hk⟩ := Finset.mem_product.mp h
    have h1 := cube_bound _ (by linarith : 0 ≤ R) (hb i hi)
    have h2 : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hk).le
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ))]
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg v)]
  have Hsep : ∀ i j, ‖y i - y j‖ < e → i = j := by
    rintro ⟨i,k⟩ ⟨j,m'⟩ h
    have hf := (f.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left
      (h.le.trans (min_le_left _ _)) (norm_nonneg f)).trans_lt hd')
    change ‖l (x i + (k:ℝ) • v - (x j + (m':ℝ) • v))‖ < |l v| at hf
    rw [map_sub,map_add,map_add,hzero,hzero,map_smul,map_smul,zero_add,zero_add,
      smul_eq_mul,smul_eq_mul,← sub_mul, Real.norm_eq_abs, abs_mul] at hf
    have hkm : k = m' := by
      by_contra hne
      have lo : 1 ≤ |(k:ℝ) - m'| := by
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have h' : (k:ℝ)+1 ≤ m' := by exact_mod_cast h1
          linarith [neg_le_abs ((k:ℝ) - m')]
        · have h' : (m':ℝ)+1 ≤ k := by exact_mod_cast h1
          linarith [le_abs_self ((k:ℝ) - m')]
      exact (not_le.mpr hf) (le_mul_of_one_le_left (abs_nonneg _) lo)
    subst m'
    simp only [y,add_sub_add_right_eq_sub] at h
    rw [hsep i j (h.trans_le (min_le_right _ _))]
  have H := cube_count y hr he' HY Hsep
  rw [Finset.card_product, Finset.card_range,Nat.cast_mul] at H
  have ht' := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (m:ℝ))
  have hm' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hm)
    (by positivity : 0 < R^n)
  linarith

theorem basis_of_span {x : ι → Fin n → ℝ}
    (h : Submodule.span ℝ (Set.range x) = ⊤) : ∃ a, IsUnit (anchor x a).det := by
  classical
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℝ x
  let b := Basis.mk hi (hs.trans h).ge
  letI : Finite κ := Module.Finite.finite_basis b
  letI := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e,(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp ?_)⟩
  exact hi.comp e e.injective


variable {I : Type} [Fintype I] [DecidableEq I]

theorem prefix_control {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hv : generic V) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ t, Allowed t →
      sizeSq (pt V t) ≤ R^2 → ‖proj t‖ ≤ C * R := by
  classical
  let L := V.submatrix id Sum.inl
  have hl : IsUnit L.det := prefix_invertible V hv
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ⟨(L⁻¹).mulVecLin, (L⁻¹).mulVecLin.continuous_of_finiteDimensional⟩
  let B : (I → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ⟨(V.submatrix id Sum.inr).mulVecLin,
      (V.submatrix id Sum.inr).mulVecLin.continuous_of_finiteDimensional⟩
  refine ⟨1 + ‖A‖*(1 + ‖B‖),by positivity,?_⟩
  intro R hr t ht h
  have ht' : ‖liftZ (tail t)‖ ≤ 1 := by
    obtain ⟨a,b,hab⟩ := ht
    rw [hab,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    unfold liftZ
    exact_mod_cast Roots.bounds a b i
  have he : proj t = A (pt V t - B (liftZ (tail t))) := by
    change proj t = L⁻¹ *ᵥ (pt V t - pt (V.submatrix id Sum.inr) (tail t))
    rw [pt_split, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul L hl, one_mulVec]
  rw [he]
  refine (A.le_opNorm _).trans ?_
  have hu := cube_bound _ (by linarith : 0 ≤ R) h
  have hb := (B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg B) ht')
  have ht0 : ‖pt V t - B (liftZ (tail t))‖ ≤ (1+‖B‖)*R := by
    apply (norm_sub_le _ _).trans
    nlinarith [norm_nonneg B]
  linarith [mul_le_mul_of_nonneg_left ht0 (norm_nonneg A)]

theorem allowed_finite {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hv : generic V) :
    {t | Allowed t ∧ sizeSq (pt V t) ≤ 1}.Finite := by
  classical
  obtain ⟨C,hC,H⟩ := prefix_control hv
  let S := intGrid (C+1)
  have hS (t : Fin n ⊕ I → ℤ) (ht : Allowed t) (h : sizeSq (pt V t) ≤ 1)
      (i : Fin n ⊕ I) : |(t i:ℝ)| ≤ C+1 := by
    cases i with
    | inl i =>
      have b := (norm_le_pi_norm (proj t) i).trans (H 1 le_rfl t ht (by simpa using h))
      rw [Real.norm_eq_abs] at b
      change |proj t i| ≤ _
      linarith
    | inr i =>
      obtain ⟨a,b,hab⟩ := ht
      change |(tail t i:ℝ)| ≤ _
      rw [hab]
      apply le_trans _ (by linarith : (1:ℝ) ≤ C+1)
      rw [abs_le]
      exact_mod_cast Roots.bounds a b i
  apply (Fintype.piFinset (fun _ : Fin n ⊕ I => S)).finite_toSet.subset
  rintro t ⟨ht,h⟩
  exact Fintype.mem_piFinset.mpr fun i => by simpa using floor_mem_grid (hS t ht h i)

theorem allowed_gap [Nonempty (Fin n)] {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hv : generic V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, Allowed t → t ≠ 0 → ε ≤ sqLen V t := by
  classical
  let S := (allowed_finite hv).toFinset.erase 0
  have hpos (t) (ht : t ∈ S) : 0 < sqLen V t := by
    have hn := (Finset.mem_erase.mp ht).1
    refine lt_of_le_of_ne (size_nonneg (pt V t)) ?_
    intro he
    have hz : sqLen V 0 = 0 := by simp [sqLen,pt, ← Pi.zero_def]
    rcases length_unique V hv t 0 (he.symm.trans hz.symm) with h|h
    · exact hn h
    · exact hn (by simpa using h)
  by_cases hs : S.Nonempty
  · obtain ⟨t,ht,H⟩ := Finset.exists_min_image S (sqLen V) hs
    refine ⟨min 1 (sqLen V t),lt_min zero_lt_one (hpos t ht),?_⟩
    intro u hu hu'
    by_cases h : sqLen V u ≤ 1
    · apply le_trans (min_le_right _ _)
      exact H u (Finset.mem_erase.mpr ⟨hu', (Set.Finite.mem_toFinset _).mpr ⟨hu,h⟩⟩)
    · exact (min_le_left _ _).trans (le_of_not_ge h)
  · refine ⟨1,zero_lt_one,?_⟩
    intro u hu hu'
    by_contra! h
    exact hs ⟨u, Finset.mem_erase.mpr ⟨hu', (Set.Finite.mem_toFinset _).mpr ⟨hu,h.le⟩⟩⟩

theorem size_le_norm (x : Fin n → ℝ) : sizeSq x ≤ n * ‖x‖^2 := by
  rw [size_as_sum]
  calc
    _ ≤ ∑ _i : Fin n, ‖x‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h
      nlinarith [sq_abs (x i),abs_nonneg (x i)]
    _ = _ := by simp

theorem separated_of_allowed [Nonempty (Fin n)]
    {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hv : generic V) (x : ι → Fin n → ℝ)
    (h : ∀ i j, i ≠ j → ∃ t, Allowed t ∧ t ≠ 0 ∧ sqLen V t = sizeSq (x i - x j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ‖x i - x j‖ < δ → i = j := by
  obtain ⟨ε,he,H⟩ := allowed_gap hv
  obtain ⟨δ,hd,hd'⟩ := exists_pos_mul_lt he (n:ℝ)
  refine ⟨min δ 1, lt_min hd zero_lt_one,?_⟩
  intro i j hij
  by_contra hne
  obtain ⟨t,ht,ht',hL⟩ := h i j hne
  have h1 := H t ht ht'
  rw [hL] at h1
  have h2 : ‖x i - x j‖ ^ 2 ≤ δ := by
    obtain ⟨h0,h1'⟩ := lt_min_iff.mp hij
    nlinarith [norm_nonneg (x i - x j)]
  exact (not_le.mpr hd') (h1.trans ((size_le_norm _).trans (mul_le_mul_of_nonneg_left h2 (by positivity))))

omit [Fintype I] [DecidableEq I] in
/-- Positive density transfers through any bounded multiplicity integral coordinate map. -/
theorem projected_dense {x : ι → Fin n → ℝ} (hx : Abundant x)
    (t : ι → Fin n ⊕ I → ℤ) {α : Type} (color : ι → α)
    (hf : (Set.range color).Finite)
    (hinj : Function.Injective (fun i => (proj (t i),color i)))
    {C : ℝ} (hc : 0 < C) (hp : ∀ R : ℝ, 1 ≤ R → ∀ i, sizeSq (x i) ≤ R^2 →
       ‖proj (t i)‖ ≤ C*R) :
    DenseProj (proj ∘ t) := by
  classical
  obtain ⟨b,hb,H⟩ := hx
  let K := hf.toFinset
  obtain ⟨A,hA⟩ := exists_nat_gt (((2*C+3)^n * (K.card:ℝ)) / b)
  have ha : 0 < A := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hA : (0:ℝ) < A)
  suffices h : ∃ c : ℚ≥0, 0 < c ∧ ∀ N : ℕ, ∃ S : Finset ℝ, N < S.card ∧
      ∃ T : Finset (Fin n → ℝ), (T : Set _) ⊆ Set.range (proj ∘ t) ∧
        T ⊆ Fintype.piFinset (fun _ => S) ∧ c ≤ (T.card : ℚ≥0) / (S.card : ℚ≥0)^n by
    intro P hP
    apply grid_zariski _ h P
    rintro _ ⟨z,rfl⟩
    exact hP z
  refine ⟨1 / (A:ℚ≥0),by positivity,?_⟩
  intro N
  obtain ⟨R,hR,T,hT,hbT⟩ := H (max 1 ((N+1:ℝ)/C))
  obtain ⟨hr,hn⟩ := max_le_iff.mp hR
  let S := (intGrid (C*R)).image (fun k : ℤ => (k:ℝ))
  have hS : S.card = (intGrid (C*R)).card :=
    Finset.card_image_of_injective _ (by intro a b h; change (a:ℝ) = b at h; exact_mod_cast h)
  have hN : N < S.card := by
    rw [hS,intGrid_card]
    have h1 := ((div_le_iff₀ hc).mp hn)
    have h2 : (N:ℝ) < ↑⌈C*R⌉₊ := by linarith [Nat.le_ceil (C*R)]
    have h3 : N < ⌈C*R⌉₊ := by exact_mod_cast h2
    omega
  let U := T.image (proj ∘ t)
  refine ⟨S,hN,U,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Set.mem_range_self i
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro j
    have hj := (norm_le_pi_norm (proj (t i)) j).trans (hp R hr i (hbT i hi))
    rw [Real.norm_eq_abs] at hj
    exact Finset.mem_image.mpr ⟨t i (.inl j), by simpa [proj] using floor_mem_grid hj, rfl⟩
  · have hu : T.card ≤ U.card * K.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun i => (proj (t i),color i)) ?_ hinj.injOn
      intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi,
        hf.mem_toFinset.mpr (Set.mem_range_self _)⟩
    have hg : (S.card:ℝ)^n ≤ (2*C+3)^n*R^n := by
      rw [hS, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (grid_size hr hc.le) n
    have hreal : (S.card:ℝ)^n ≤ U.card * (A:ℝ) := by
      by_cases hk : K.card = 0
      · have ht0 : T.card = 0 := by simpa [hk] using hu
        rw [ht0,Nat.cast_zero] at hT
        exact False.elim (not_le.mpr (by positivity) hT)
      have h1 : (T.card:ℝ) ≤ U.card * (K.card:ℝ) := by exact_mod_cast hu
      have h2 := (div_lt_iff₀ hb).mp hA
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < K.card by positivity)
      calc
        _ ≤ ((2*C+3)^n * (K.card:ℝ)) * R^n := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right hg (by positivity)
        _ ≤ ((A:ℝ)*b) * R^n := mul_le_mul_of_nonneg_right h2.le (by positivity)
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (hT.trans h1) (Nat.cast_nonneg (α:=ℝ) A)]
    rw [div_le_div_iff₀ (by positivity) (by
      have : 0 < S.card := Nat.zero_lt_of_lt hN
      positivity),one_mul]
    exact_mod_cast hreal

theorem abundant_label_embedding [Nonempty (Fin n)] [Nonempty I]
    {V : Matrix (Fin n) (Fin n ⊕ I) ℝ} (hv : generic V)
    (x : ι → Fin n → ℝ) (hi : Function.Injective x) (hx : Abundant x)
    (h0 : ∀ i, ∃ t, Allowed t ∧ t ≠ 0 ∧ sqLen V t = sizeSq (x i))
    (h : ∀ i j, i ≠ j → ∃ t, Allowed t ∧ t ≠ 0 ∧ sqLen V t = sizeSq (x i - x j)) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), Qᵀ * Q = 1 ∧
      insert 0 (Set.range x) ⊆ (fun y => Q *ᵥ y + v) '' Template V := by
  classical
  obtain ⟨ε,he,hsep⟩ := separated_of_allowed hv x h
  obtain ⟨a,ha⟩ := basis_of_span (span_abundant hx he hsep)
  choose t ht ht0 hlen using h0
  have h' (i j : ι) : ∃ u, Allowed u ∧ sqLen V u = sizeSq (x i - x j) := by
    by_cases hij : i = j
    · refine ⟨0,⟨Classical.arbitrary I,Classical.arbitrary I,?_⟩,?_⟩
      · ext; simp [tail,Roots.root]
      · simp [hij,sqLen,pt,sizeSq, ← Pi.zero_def]
    obtain ⟨u,h1,_,h2⟩ := h i j hij
    exact ⟨u,h1,h2⟩
  choose s hs hdist using h'
  have hreal : Realizes V t s x := ⟨hlen,hdist⟩
  apply rigidity_of_dense_projection hv hreal a ha ht hs ht0
  obtain ⟨u,hu,ho⟩ := orient hreal
  obtain ⟨U,hU,hV,H⟩ := anchor_neighborhood hv hu a ha
  have hdef (W) (hw : W ∈ U) : ∃ y, Realizes W t u y := by
    obtain ⟨y,hy,_⟩ := deformed_realization hv hu W a (H W hw).1
    exact ⟨y,hy⟩
  let col := fun z => (tail (t z),fun j => t z - u (a j) z)
  have hfin : (Set.range col).Finite := by
    apply ((tails_finite ht).prod (Set.Finite.pi' (fun j =>
      finite_offset U hU hV hdef ht0 (a j) (ho (a j))))).subset
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z,rfl⟩,fun _ => ⟨z,rfl⟩⟩
  obtain ⟨C,hC,hcoord⟩ := prefix_control hv
  refine projected_dense hx t col hfin ?_ hC ?_
  · intro i j hij
    have hproj := congrArg Prod.fst hij
    have hcol := congrArg Prod.snd hij
    have htail : tail (t i) = tail (t j) := congrArg Prod.fst hcol
    have hti : t i = t j := by
      funext k
      cases k with
      | inl k => exact_mod_cast (show (t i (.inl k):ℝ) = t j (.inl k) from congrFun hproj k)
      | inr k => exact congrFun htail k
    exact hi (unique_at_color hu a ha i j hti fun k => congrFun (congrArg Prod.snd hcol) k)
  · intro R hr i h1
    apply hcoord R hr _ (ht i)
    exact (hlen i).trans_le h1

theorem remove_origin [Nonempty (Fin n)] {x : ι → Fin n → ℝ} (hx : Abundant x) (o : ι) :
    Abundant (fun z : {i // i ≠ o} => x z - x o) := by
  classical
  obtain ⟨c,hc,H⟩ := hx
  refine ⟨c / (2*2^n),by positivity,?_⟩
  intro N
  obtain ⟨R,hR,T,hT,hb⟩ := H (max (max N 1) (max (2/c) (sizeSq (x o))))
  obtain ⟨⟨hn,hr⟩,ho,ho'⟩ := (show (N ≤ R ∧ 1 ≤ R) ∧ 2/c ≤ R ∧ sizeSq (x o) ≤ R by
    simpa only [max_le_iff] using hR)
  let S := T.erase o
  let f : S → {i // i ≠ o} := fun i => ⟨i.val,(Finset.mem_erase.mp i.property).1⟩
  have hf : Function.Injective f := fun i j h => Subtype.ext (show i.val = j.val from congrArg (fun z : {i // i ≠ o} => z.val) h)
  refine ⟨2*R, by linarith,Finset.univ.image f,?_,?_⟩
  · have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (Classical.arbitrary (Fin n)).isLt)
    have h1 : R ≤ R^n := le_self_pow₀ hr hn0
    have h2 : 2 ≤ c*R^n := by nlinarith [(div_le_iff₀ hc).mp ho]
    have h3 : T.card ≤ S.card + 1 := by
      by_cases h : o ∈ T
      · simp only [S,Finset.card_erase_of_mem h]; omega
      · simp [S,Finset.erase_eq_of_not_mem h]
    have h4 : (T.card:ℝ) ≤ S.card + 1 := by exact_mod_cast h3
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe,mul_pow]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hh : c * R ^ n ≤ ↑S.card * 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^n)]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    have h1 := hb j.val (Finset.mem_of_mem_erase j.property)
    change sizeSq (x j.val - x o) ≤ _
    have h2 : sizeSq (x j.val - x o) ≤ 2*(sizeSq (x j.val)+sizeSq (x o)) := by
      simp only [size_as_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [Pi.sub_apply]
        nlinarith [sq_nonneg (x j.val i + x o i)]
    nlinarith

/-- The distance set in the paper. -/
def DistSet (V : Matrix (Fin n) (Fin n ⊕ I) ℝ) : Set ℝ :=
  {r | ∃ t, Allowed t ∧ t ≠ 0 ∧ r = Real.sqrt (sqLen V t)}

/-- Theorem th:geometry in the release. Arbitrarily large finite witnesses to
positive upper density avoid making local finiteness an extra hypothesis. -/
theorem containment_from_distances [Nonempty (Fin n)] [Nonempty I]
    (V : Matrix (Fin n) (Fin n ⊕ I) ℝ) (hv : generic V) (X : Set (Fin n → ℝ))
    (hd : Abundant ((↑) : X → Fin n → ℝ))
    (hD : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Real.sqrt (sizeSq (x-y)) ∈ DistSet V) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), Qᵀ * Q = 1 ∧
      X ⊆ (fun y => Q *ᵥ y + b) '' Template V := by
  classical
  obtain ⟨o⟩ : Nonempty X := by
    obtain ⟨c,hc,H⟩ := hd
    obtain ⟨R,hR,T,hT,_⟩ := H 1
    obtain ⟨o,_⟩ := Finset.card_pos.mp (show 0 < T.card by
      exact_mod_cast (lt_of_lt_of_le (by positivity) hT : (0:ℝ) < T.card))
    exact ⟨o⟩
  let x := fun z : {i : X // i ≠ o} => (z.val.val - o.val)
  have hi : Function.Injective x := fun i j h =>
    Subtype.ext (Subtype.ext (sub_left_inj.mp h))
  have hd' (i j : X) (hij : i ≠ j) : ∃ t, Allowed t ∧ t ≠ 0 ∧
      sqLen V t = sizeSq (i.val-j.val) := by
    obtain ⟨t,ht,h0,he⟩ := hD i i.property j j.property (fun e => hij (Subtype.ext e))
    refine ⟨t,ht,h0,?_⟩
    have h := congrArg (fun u : ℝ => u^2) he
    dsimp only at h
    unfold sqLen at h
    change (Real.sqrt (sizeSq (i.val-j.val)))^2 = (Real.sqrt (sizeSq (pt V t)))^2 at h
    rw [Real.sq_sqrt (size_nonneg _),Real.sq_sqrt (size_nonneg (pt V t))] at h
    exact h.symm
  obtain ⟨Q,v,hQ,hsub⟩ := abundant_label_embedding hv x hi (remove_origin hd o)
    (fun i => hd' i o i.property) (fun i j hij => by
      unfold x
      rw [sub_sub_sub_cancel_right]
      exact hd' i j (fun e => hij (Subtype.ext e)))
  refine ⟨Q,v+o.val,hQ,?_⟩
  intro y hy
  have hm : y-o.val ∈ insert 0 (Set.range x) := by
    by_cases h : (⟨y,hy⟩ : X) = o
    · have he : y = o.val := congrArg Subtype.val h
      simp [he]
    · exact Set.mem_insert_of_mem _ ⟨⟨⟨y,hy⟩,h⟩,rfl⟩
  obtain ⟨w,hw,he⟩ := hsub hm
  refine ⟨w,hw,?_⟩
  change Q *ᵥ w + v = y - o.val at he
  change Q *ᵥ w + (v + o.val) = y
  rw [← add_assoc,he,sub_add_cancel]

#print axioms cube_bound
#print axioms intGrid_card
#print axioms grid_size
#print axioms floor_mem_grid
#print axioms cube_count
#print axioms span_abundant
#print axioms basis_of_span
#print axioms prefix_control
#print axioms allowed_finite
#print axioms allowed_gap
#print axioms size_le_norm
#print axioms separated_of_allowed
#print axioms projected_dense
#print axioms abundant_label_embedding
#print axioms remove_origin
#print axioms containment_from_distances
end Paper2
