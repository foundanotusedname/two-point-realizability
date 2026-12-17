import Pilot.Paper2Full.WordLimit

/-! On a finite state space a positive power of a Markov operator forces
all subsequential limits to equal the supremum of the running minima. -/
open Filter Topology Finset
noncomputable section
namespace Paper2.Lattice

/-- Convergence of a primitive, constant-preserving positive operator. -/
theorem primitive_mixing {S : Type} [Fintype S] [Nonempty S]
    (T : Module.End ℝ (S → ℝ)) (ho : Monotone T) (h1 : T 1 = 1) (R : ℕ)
    (hp : ∀ x : S → ℝ, 0 ≤ x → x ≠ 0 → ∀ i, 0 < (T^R) x i) (f : S → ℝ) :
    ∃ c : ℝ, (∀ i, Tendsto (fun n => (T^[n] f) i) atTop (𝓝 c)) ∧
      ((0 ≤ f ∧ f ≠ 0) → 0 < c) := by
  classical
  let x : ℕ → S → ℝ := fun n => T^[n] f
  have hconst (b : ℝ) : T (fun _ => b) = fun _ => b := by
    have h := T.map_smul b (1 : S → ℝ)
    rw [h1] at h
    simpa only [show b • (1 : S → ℝ) = (fun _ => b) by ext; simp] using h
  have hmin (n : ℕ) : ∃ j, ∀ i, x n j ≤ x n i := by
    obtain ⟨j,_,hj⟩ := exists_min_image univ (x n) univ_nonempty
    exact ⟨j,fun i => hj i (mem_univ i)⟩
  choose j hj using hmin
  let a : ℕ → ℝ := fun n => x n (j n)
  have hsucc (n : ℕ) : x (n+1) = T (x n) := Function.iterate_succ_apply' T n f
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    have h := ho (show (fun _ => a n) ≤ x n from hj n)
    rw [hconst,← hsucc] at h
    exact h (j (n+1))
  have hprop (b : ℝ) {n m : ℕ} (hn : n ≤ m) (hb : x n ≤ fun _ => b) : x m ≤ fun _ => b := by
    induction m, hn using Nat.le_induction with
    | base => exact hb
    | succ k _ ih => rw [hsucc,← hconst b]; exact ho ih
  obtain ⟨k,_,hk⟩ := exists_max_image univ (x 0) univ_nonempty
  have hb (n : ℕ) : x n ≤ fun _ => x 0 k :=
    hprop _ (Nat.zero_le n) (fun i => hk i (mem_univ i))
  have hbdd : BddAbove (Set.range a) := ⟨x 0 k,by rintro _ ⟨n,rfl⟩; exact hb n (j n)⟩
  let c := ⨆ n, a n
  have hc : Tendsto a atTop (𝓝 c) := tendsto_atTop_ciSup ha hbdd
  have hc' (n : ℕ) : a n ≤ c := le_ciSup hbdd n
  have hbound (n : ℕ) : x n ∈ Set.Icc (fun _ => a 0) (fun _ => x 0 k) :=
    ⟨fun i => (ha (Nat.zero_le n)).trans (hj n i),hb n⟩
  obtain ⟨y,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq hbound
  have hlow : (fun _ => c) ≤ y := fun i => le_of_tendsto_of_tendsto'
    (hc.comp hφ.tendsto_atTop) (tendsto_pi_nhds.mp hy i) (fun n => hj (φ n) i)
  have hyc : y = fun _ => c := by
    by_contra hne
    have hpos := hp (y - fun _ => c) (sub_nonneg.mpr hlow) (sub_ne_zero.mpr hne)
    have hfix : (T^R) (fun _ => c) = fun _ => c := by
      rw [Module.End.pow_apply]
      exact Function.iterate_fixed (hconst c) R
    rw [map_sub,hfix] at hpos
    have ht : Tendsto (fun n => x (R + φ n)) atTop (𝓝 ((T^R) y)) := by
      have ht' := ((T^R).continuous_of_finiteDimensional.tendsto y).comp hy
      simpa only [Function.comp_def,x,Function.iterate_add_apply,Module.End.pow_apply] using ht'
    have hev : ∀ᶠ n in atTop, ∀ i, c < x (R + φ n) i := by
      apply eventually_all.mpr
      intro i
      exact (tendsto_pi_nhds.mp ht i).eventually (lt_mem_nhds (sub_pos.mp (hpos i)))
    obtain ⟨n,hn⟩ := hev.exists
    exact not_lt.mpr (hc' (R + φ n)) (hn (j (R + φ n)))
  rw [hyc] at hy
  refine ⟨c,?_,?_⟩
  · intro i
    apply tendsto_order.mpr
    constructor
    · intro b hb'
      filter_upwards [hc.eventually (lt_mem_nhds hb')] with n hn
      exact lt_of_lt_of_le hn (hj n i)
    · intro b hb'
      obtain ⟨u,hu,hb''⟩ := exists_between hb'
      have hev : ∀ᶠ n in atTop, ∀ i, x (φ n) i < u := by
        apply eventually_all.mpr
        intro i
        exact (tendsto_pi_nhds.mp hy i).eventually (gt_mem_nhds hu)
      obtain ⟨n,hn⟩ := hev.exists
      filter_upwards [eventually_ge_atTop (φ n)] with m hm
      exact lt_of_le_of_lt (hprop u hm (fun l => (hn l).le) i) hb''
  · rintro ⟨hf,hne⟩
    have h := hp f hf hne (j R)
    rw [Module.End.pow_apply] at h
    exact lt_of_lt_of_le h (hc' R)

theorem word_mixing {r : ℕ} (p : Word (r+1) → Bool → ℝ)
    (hp : ∀ w b, 0 < p w b) (hs : ∀ w, p w false + p w true = 1)
    (hpower : ∀ x : Word (r+1) → ℝ, 0 ≤ x → x ≠ 0 → ∀ i, 0 < (step p ^ (r+1)) x i)
    (f : Word (r+1) → ℝ) :
    ∃ c : ℝ, (∀ w, Tendsto (fun n => ((step p)^[n] f) w) atTop (𝓝 c)) ∧
      ((0 ≤ f ∧ f ≠ 0) → 0 < c) := by
  apply primitive_mixing (step p) _ _ (r+1) hpower f
  · intro u v huv w
    exact add_le_add (mul_le_mul_of_nonneg_left (huv _) (hp w false).le)
      (mul_le_mul_of_nonneg_left (huv _) (hp w true).le)
  · ext w
    change p w false * 1 + p w true * 1 = 1
    simpa only [mul_one] using hs w

#print axioms primitive_mixing
#print axioms word_mixing
end Paper2.Lattice
end
