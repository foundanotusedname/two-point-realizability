import Pilot.Paper2Full.WordLimit

/-! A positive eigenvector for a primitive operator on a finite set.
The parameter is maximized over normalized nonnegative subeigenvectors. -/
open Set Finset
noncomputable section
namespace Paper2.Lattice.Perron
variable {S : Type} [Fintype S] [Nonempty S]

abbrev Op (S : Type) := (S → ℝ) →ₗ[ℝ] (S → ℝ)

theorem normalize {T : Op S} {x : S → ℝ} {a : ℝ}
    (hx : 0 ≤ x) (hne : x ≠ 0) (h : a • x ≤ T x) :
    ∃ y : S → ℝ, 0 ≤ y ∧ y ≤ 1 ∧ (∃ i, y i = 1) ∧ a • y ≤ T y := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ x univ_nonempty
  have hpos : 0 < x j := by
    by_contra! hn
    exact hne (funext fun i => le_antisymm ((hj i (mem_univ i)).trans hn) (hx i))
  refine ⟨(x j)⁻¹ • x,fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hx i),?_,
    ⟨j,inv_mul_cancel₀ hpos.ne'⟩,?_⟩
  · intro i
    change (x j)⁻¹ * x i ≤ 1
    rw [inv_mul_eq_div]
    exact (div_le_one hpos).mpr (hj i (mem_univ i))
  · rw [map_smul,smul_comm a]
    exact fun i => mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr hpos.le)

theorem subeigen_max (T : Op S) (ho : Monotone T) :
    ∃ (a : ℝ) (x : S → ℝ), 0 ≤ a ∧ 0 ≤ x ∧ x ≠ 0 ∧ a • x ≤ T x ∧
      ∀ (b : ℝ) (y : S → ℝ), 0 ≤ b → 0 ≤ y → y ≠ 0 → b • y ≤ T y → b ≤ a := by
  classical
  let B := ∑ i, T 1 i
  have ht : 0 ≤ T 1 := by simpa only [map_zero] using ho (show (0:S → ℝ) ≤ 1 from zero_le_one)
  have hb : 0 ≤ B := sum_nonneg fun i _ => ht i
  let C : Set (ℝ × (S → ℝ)) := Set.Icc (0,0) (B,1) ∩
    ({z | ∃ i, z.2 i = 1} ∩ {z | z.1 • z.2 ≤ T z.2})
  have hc : IsCompact C := by
    refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
    · rw [show {z : ℝ × (S → ℝ) | ∃ i, z.2 i = 1} =
          ⋃ i : S, {z : ℝ × (S → ℝ) | z.2 i = 1} by ext; simp]
      exact isClosed_iUnion_of_finite fun i => isClosed_eq
        ((continuous_apply i).comp continuous_snd) continuous_const
    · exact isClosed_le (continuous_fst.smul continuous_snd)
        (T.continuous_of_finiteDimensional.comp continuous_snd)
  have hn : C.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact ⟨(0,1),⟨⟨le_rfl,zero_le_one⟩,hb,le_rfl⟩,⟨i,rfl⟩,by simpa using ht⟩
  obtain ⟨⟨a,x⟩,⟨⟨ha,_⟩,⟨j,hj⟩,hf⟩,hm⟩ := hc.exists_isMaxOn hn continuous_fst.continuousOn
  change x j = 1 at hj
  refine ⟨a,x,ha.1,ha.2,fun hzero => ?_,hf,?_⟩
  · simp [hzero] at hj
  intro b y hb' hy hne hsub
  obtain ⟨u,hu,hu1,⟨i,hi⟩,ht'⟩ := normalize hy hne hsub
  have hbi : b ≤ T 1 i := by
    have h : b * u i ≤ T 1 i := (ht' i).trans (ho hu1 i)
    simpa [hi] using h
  have hbB : b ≤ B := hbi.trans (single_le_sum (f := T 1) (fun k _ => ht k) (mem_univ i))
  have hmem : (b,u) ∈ C := ⟨⟨⟨hb',hu⟩,hbB,hu1⟩,⟨i,hi⟩,ht'⟩
  exact hm hmem

theorem positive_eigenvector (T : Op S) (ho : Monotone T) (R : ℕ) (hR : 0 < R)
    (hpower : ∀ x : S → ℝ, 0 ≤ x → x ≠ 0 → ∀ i, 0 < (T^R) x i) :
    ∃ (a : ℝ) (x : S → ℝ), 0 < a ∧ (∀ i, 0 < x i) ∧ T x = a • x := by
  obtain ⟨a,x,ha,hx,hne,hsub,hmax⟩ := subeigen_max T ho
  let y := (T^R) x
  have hy (i) : 0 < y i := hpower x hx hne i
  have hy0 : 0 ≤ y := fun i => (hy i).le
  have hyne : y ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact fun h => (hy i).ne' (congrFun h i)
  have comm : (T^R) (T x) = T y := by
    change (T^R*T) x = (T*T^R) x
    rw [← pow_succ,← pow_succ']
  have he : T x = a • x := by
    by_contra h
    have hg := hpower (T x - a • x) (sub_nonneg.mpr hsub) (sub_ne_zero.mpr h)
    rw [map_sub,map_smul,comm] at hg
    have hevery (i) : a < T y i / y i := by
      apply (lt_div_iff₀ (hy i)).mpr
      exact sub_pos.mp (hg i)
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => T y i / y i) univ_nonempty
    apply (not_le.mpr (hevery j))
    exact hmax _ y (ha.trans (hevery j).le) hy0 hyne
      (fun i => (le_div_iff₀ (hy i)).mp (hj i (mem_univ i)))
  have hpos : 0 < a := by
    apply lt_of_le_of_ne ha
    intro h
    have h0 : T x = 0 := by rw [he,← h,zero_smul]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
    obtain ⟨i⟩ := ‹Nonempty S›
    have h' := hpower x hx hne i
    rw [pow_succ] at h'
    change 0 < (T^k) (T x) i at h'
    rw [h0,map_zero] at h'
    exact lt_irrefl _ h'
  exact ⟨a,y,hpos,hy,by rw [← comm,he,map_smul]⟩

variable {r : ℕ} {p : Word (r+1) → Bool → ℝ}

theorem step_mono (hp : ∀ w b, 0 < p w b) : Monotone (step p) := by
  intro f g h w
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (hp w false).le)
    (mul_le_mul_of_nonneg_left (h _) (hp w true).le)

theorem step_pos (hp : ∀ w b, 0 < p w b) {f : Word (r+1) → ℝ} (hf : 0 ≤ f)
    (w : Word (r+1)) (b : Bool) (h : 0 < f (advance w b)) : 0 < step p f w := by
  cases b
  · exact add_pos_of_pos_of_nonneg (mul_pos (hp _ _) h)
      (mul_nonneg (hp _ _).le (hf _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hp _ _).le (hf _))
      (mul_pos (hp _ _) h)

/-- A word can be reached by spelling out any suffix compatible with the prefix. -/
theorem reach (hp : ∀ w b, 0 < p w b) (n : ℕ) (hn : n ≤ r+1) (x y : Word (r+1))
    (hxy : ∀ (i : ℕ) (hi : i+n < r+1), y ⟨i,by omega⟩ = x ⟨i+n,hi⟩)
    (f : Word (r+1) → ℝ) (hf : 0 ≤ f) (hy : 0 < f y) : 0 < (step p ^ n) f x := by
  induction n generalizing y f with
  | zero =>
    have h : y = x := funext fun i => hxy i i.isLt
    subst y
    exact hy
  | succ n ih =>
    let z := front (Fin.init y) (x ⟨n,by omega⟩)
    have hz : advance z (y (Fin.last r)) = y := by
      unfold z
      rw [advance_front]
      exact Fin.snoc_init_self y
    have hxz : ∀ (i : ℕ) (hi : i+n < r+1), z ⟨i,by omega⟩ = x ⟨i+n,hi⟩ := by
      intro i hi
      cases i with
      | zero =>
        simp [z,front]
      | succ i =>
        change z (Fin.succ (⟨i,by omega⟩ : Fin r)) = _
        unfold z front
        rw [Fin.cons_succ]
        exact (hxy i (by omega)).trans (congrArg x (Fin.ext (by simp; omega)))
    rw [pow_succ]
    change 0 < (step p ^ n) (step p f) x
    apply ih (by omega) z hxz (step p f)
    · simpa only [map_zero] using step_mono hp hf
    · exact step_pos hp hf z (y (Fin.last r)) (by rwa [hz])

theorem strong_step (hp : ∀ w b, 0 < p w b) (f : Word (r+1) → ℝ)
    (hf : 0 ≤ f) (hne : f ≠ 0) (x : Word (r+1)) : 0 < (step p ^ (r+1)) f x := by
  have : ∃ y, 0 < f y := by
    by_contra! h
    exact hne (funext fun i => le_antisymm (h i) (hf i))
  obtain ⟨y,hy⟩ := this
  exact reach hp (r+1) le_rfl x y (by intros; omega) f hf hy

/-- Normalization is by the eigenfunction at the two endpoints of each edge. -/
theorem stochastic (hp : ∀ w b, 0 < p w b) :
    ∃ (a : ℝ) (v : Word (r+1) → ℝ) (q : Word (r+1) → Bool → ℝ),
      0 < a ∧ (∀ w, 0 < v w) ∧ (∀ w b, 0 < q w b) ∧
      (∀ w, q w false + q w true = 1) ∧
      ∀ w b, q w b = p w b * v (advance w b) / (a * v w) := by
  obtain ⟨a,v,ha,hv,he⟩ := positive_eigenvector (step p) (step_mono hp) (r+1)
    (Nat.succ_pos _) (strong_step hp)
  refine ⟨a,v,fun w b => p w b * v (advance w b) / (a * v w),ha,hv,
    fun w b => div_pos (mul_pos (hp _ _) (hv _)) (mul_pos ha (hv _)),?_,fun _ _ => rfl⟩
  intro w
  rw [← add_div,div_eq_iff (mul_pos ha (hv w)).ne',one_mul]
  exact congrFun he w

theorem normalized_row {a : ℝ} {v : Word (r+1) → ℝ} {q : Word (r+1) → Bool → ℝ}
    (hp : ∀ w b, 0 < p w b) (hlog : rowLog p) (ha : 0 < a) (hv : ∀ w, 0 < v w)
    (h : ∀ w b, q w b = p w b * v (advance w b) / (a * v w)) : rowLog q := by
  obtain ⟨c,h',J,g,hg⟩ := hlog
  refine ⟨c - Real.log a,h',J,fun w => g w + Real.log (v w),?_⟩
  intro w b
  rw [h,Real.log_div (mul_pos (hp _ _) (hv _)).ne' (mul_pos ha (hv _)).ne',
    Real.log_mul (hp _ _).ne' (hv _).ne',Real.log_mul ha.ne' (hv _).ne',hg]
  ring

#print axioms normalize
#print axioms subeigen_max
#print axioms positive_eigenvector
#print axioms step_mono
#print axioms step_pos
#print axioms reach
#print axioms strong_step
#print axioms stochastic
#print axioms normalized_row
end Paper2.Lattice.Perron
end
