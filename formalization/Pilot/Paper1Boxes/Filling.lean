import Pilot.Paper1Boxes.Correction

/-! Two-site moments of the exact-size filling law. The law is a probability
on all subsets, with zero mass away from the required cardinality. -/
open Finset
noncomputable section
namespace Paper1.Boxes
variable {S : Type*} [DecidableEq S] [Fintype S]

omit [Fintype S] in
theorem move_occ (e : Equiv.Perm S) (X : Finset S) (i : S) :
    occ (e i) (e.finsetCongr X) = occ i X := by
  simp [occ,Equiv.finsetCongr_apply]

theorem pair_exchange (k : ℕ) {i j l : S} (hij : i ≠ j) (hil : i ≠ l) :
    avg (uniform k) (fun X => occ i X * occ j X) =
      avg (uniform k) (fun X => occ i X * occ l X) := by
  let e := Equiv.swap j l
  have ei : e i = i := Equiv.swap_apply_of_ne_of_ne hij hil
  have ej : e j = l := Equiv.swap_apply_left j l
  unfold avg
  refine Fintype.sum_equiv e.finsetCongr _ _ (fun X => ?_)
  have h1 := move_occ e X i
  have h2 := move_occ e X j
  rw [ei] at h1
  rw [ej] at h2
  have hc : (e.finsetCongr X).card = X.card := by simp [Equiv.finsetCongr_apply]
  simp only [uniform,h1,h2,hc]

theorem pair_row {k : ℕ} {φ : ℝ} {p : Finset S → ℝ} (hp : Legal k φ p) (i : S) :
    ∑ j : S, avg p (fun X => occ i X * occ j X) = φ * k := by
  have hsum (X : Finset S) : ∑ j : S, occ j X = (X.card : ℝ) := by
    have h : univ.filter (fun j => j ∈ X) = X := by ext; simp
    simp [occ,← sum_filter,h]
  rw [← hp.2.2.2 i]
  unfold avg
  rw [sum_comm,sum_mul]
  refine sum_congr rfl (fun X _ => ?_)
  rw [← mul_sum,← mul_sum,hsum]
  by_cases hc : X.card = k
  · rw [hc,mul_assoc]
  · rw [hp.2.1 X hc,zero_mul,zero_mul,zero_mul]

theorem uniform_pair_cov {k : ℕ} (hk : k ≤ Fintype.card S) (hs : 2 ≤ Fintype.card S)
    {i j : S} (hij : i ≠ j) :
    let φ := (k:ℝ)/(Fintype.card S:ℝ)
    avg (uniform k) (fun X => occ i X * occ j X) - φ^2 =
      -(φ*(1-φ)) / ((Fintype.card S:ℝ)-1) := by
  intro φ
  let a := avg (uniform k) (fun X => occ i X * occ j X)
  have hp := uniform_legal hk (by omega)
  have hd : avg (uniform k) (fun X => occ i X * occ i X) = φ := by
    have he : (fun X => occ i X * occ i X) = occ i := by
      funext X
      unfold occ
      split <;> norm_num
    rw [he]
    exact hp.2.2.2 i
  have he (l : S) : avg (uniform k) (fun X => occ i X * occ l X) =
      a + if i = l then φ - a else 0 := by
    by_cases h : i = l
    · subst l
      rw [hd,if_pos rfl]
      ring
    · rw [if_neg h,add_zero]
      exact pair_exchange k h hij
  have hr := pair_row hp i
  simp_rw [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hr
  rw [sum_ite_eq,if_pos (mem_univ i)] at hr
  have hn : (2:ℝ) ≤ Fintype.card S := by exact_mod_cast hs
  have hφ : φ * (Fintype.card S:ℝ) = k := div_mul_cancel₀ _ (by linarith)
  change (Fintype.card S:ℝ) * a + (φ - a) = φ * (k:ℝ) at hr
  change a - φ^2 = _
  apply (eq_div_iff (by linarith : (Fintype.card S:ℝ)-1 ≠ 0)).mpr
  nlinarith [congrArg (fun x : ℝ => φ*x) hφ]

theorem uniform_group {q k : ℕ} (hk : k ≤ q) (hq : 2 ≤ q) :
    let φ := (k:ℝ)/(q:ℝ)
    Legal k φ (uniform k : Finset (Fin q) → ℝ) ∧
    ∀ i j : Fin q, avg (uniform k) (fun X => occ i X * occ j X) - φ^2 =
      if i = j then φ*(1-φ) else -(φ*(1-φ)) / ((q:ℝ)-1) := by
  intro φ
  have hm := uniform_legal (S := Fin q) (k := k) (by simpa) (by simp; omega)
  rw [Fintype.card_fin] at hm
  refine ⟨hm,fun i j => ?_⟩
  by_cases h : i = j
  · subst j
    have he : (fun X => occ i X * occ i X) = occ i := by
      funext X
      unfold occ
      split <;> norm_num
    rw [if_pos rfl,he,hm.2.2.2 i]
    unfold φ
    ring
  · rw [if_neg h]
    simpa only [Fintype.card_fin] using uniform_pair_cov (k := k) (by simpa) (by simpa) h

#print axioms move_occ
#print axioms pair_exchange
#print axioms pair_row
#print axioms uniform_pair_cov
#print axioms uniform_group
end Paper1.Boxes
end
