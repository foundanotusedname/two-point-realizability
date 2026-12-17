import Pilot.Paper1Boxes.BoxImage

open Finset
noncomputable section
namespace Paper1.Boxes
variable {d n : ℕ} {J : Type*} [Fintype J]

def orient (z h : Disp d) : ℝ := (if z = h then 1 else 0) + (if -z = h then 1 else 0)

def coeff (rep : J → Disp d) (c : J → ℝ) (z : Disp d) : ℝ := ∑ j, c j * orient z (rep j)

theorem coeff_even (rep : J → Disp d) (c : J → ℝ) (z : Disp d) :
    coeff rep c (-z) = coeff rep c z := by
  unfold coeff
  apply sum_congr rfl
  intro i _
  rw [orient,orient,neg_neg,add_comm]

theorem coeff_rep (rep : J → Disp d) (hi : Function.Injective rep)
    (hn : ∀ i j, -rep i ≠ rep j) (c : J → ℝ) (i : J) : coeff rep c (rep i) = c i := by
  classical
  unfold coeff
  rw [sum_eq_single i]
  · simp [orient,hn]
  · intro j _ hji
    have hne : rep i ≠ rep j := fun e => hji (hi e).symm
    simp [orient,hn,hne]
  · simp

def centered (φ : ℝ) (f : Disp d → ℝ) (X : Finset (Site d n)) : ℝ :=
  ∑ x : Site d n, ∑ y : Site d n, f (diff x y) * (occ x X * occ y X - φ^2)

theorem centered_energy (φ : ℝ) (f : Disp d → ℝ) (X : Finset (Site d n)) :
    centered φ f X = energy (fun x y => f (diff x y)) X -
      ∑ x : Site d n, ∑ y : Site d n, f (diff x y) * φ^2 := by
  simp only [centered,mul_sub,sum_sub_distrib]
  congr 1
  have filt : univ.filter (fun i => i ∈ X) = X := by ext; simp
  have h (x : Site d n) : (∑ y : Site d n, f (diff x y) * (occ x X * occ y X)) =
      if x ∈ X then ∑ y ∈ X, f (diff x y) else 0 := by
    by_cases hx : x ∈ X
    · simp [occ,hx,mul_ite,← sum_filter,filt]
    · simp [occ,hx]
  simp_rw [h]
  rw [← sum_filter,filt,energy]

theorem centered_pair (φ : ℝ) (h : Disp d) (X : Finset (Site d n)) :
    centered φ (fun z => orient z h) X / (n:ℝ)^d = 2 * coordinate φ h X := by
  let g := fun (x y : Site d n) => if diff x y = h then occ x X * occ y X - φ^2 else 0
  have ht (x y : Site d n) : orient (diff x y) h * (occ x X * occ y X - φ^2) = g x y + g y x := by
    simp only [g,orient,← diff_symm x y,add_mul,ite_mul,one_mul,zero_mul]
    rw [mul_comm (occ y X)]
  have he : centered φ (fun z => orient z h) X = 2 * ∑ x, ∑ y, g x y := by
    simp only [centered,ht,sum_add_distrib,two_mul]
    congr 1
    exact sum_comm
  rw [he,mul_div_assoc]
  rfl

theorem centered_coeff (φ : ℝ) (rep : J → Disp d) (c : J → ℝ) (X : Finset (Site d n)) :
    centered φ (coeff rep c) X / (n:ℝ)^d = 2 * ∑ j, c j * coordinate φ (rep j) X := by
  have he : centered φ (coeff rep c) X =
      ∑ j, c j * centered φ (fun z => orient z (rep j)) X := by
    unfold centered coeff
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm (s := (univ : Finset J))]
    exact sum_congr rfl fun x _ => sum_comm
  rw [he,sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_div_assoc,centered_pair,mul_left_comm]

theorem coeff_average {k : ℕ} {φ : ℝ} (rep : J → Disp d) (c : J → ℝ)
    (hn : 0 < n) {p : Finset (Site d n) → ℝ} (hp : Legal k φ p) :
    avg p (energy (fun x y => coeff rep c (diff x y))) =
      (2 * ∑ j, c j * boxMap d n φ rep p j) * (n:ℝ)^d +
        ∑ x : Site d n, ∑ y : Site d n, coeff rep c (diff x y) * φ^2 := by
  let f := coeff rep c
  let C := ∑ x : Site d n, ∑ y : Site d n, f (diff x y) * φ^2
  have he (X : Finset (Site d n)) : energy (fun x y => f (diff x y)) X =
      (2 * ∑ j, c j * coordinate φ (rep j) X) * (n:ℝ)^d + C := by
    have h := (div_eq_iff (by positivity : (n:ℝ)^d ≠ 0)).mp (centered_coeff φ rep c X)
    rw [centered_energy] at h
    exact sub_eq_iff_eq_add.mp h
  have hm : ∑ X, p X = 1 := by simpa [avg] using hp.2.2.1
  change (∑ X, p X * energy (fun x y => f (diff x y)) X) =
    (2 * ∑ j, c j * (∑ X, p X * coordinate φ (rep j) X)) * (n:ℝ)^d + C
  have step (X : Finset (Site d n)) : p X * energy (fun x y => f (diff x y)) X =
      2 * (∑ j, c j * (p X * coordinate φ (rep j) X)) * (n:ℝ)^d + p X * C := by
    rw [he,mul_add,← mul_assoc, mul_left_comm (p X) 2, show p X * (∑ j, c j * coordinate φ (rep j) X) = ∑ j, p X * (c j * coordinate φ (rep j) X) from mul_sum _ _ _]
    simp_rw [mul_left_comm (p X)]
  simp only [step,sum_add_distrib,← sum_mul,hm,one_mul,← mul_sum]
  have aux : (∑ X, ∑ j, c j * (p X * coordinate φ (rep j) X)) =
      ∑ j, c j * (∑ X, p X * coordinate φ (rep j) X) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  rw [aux]

theorem box_annihilator (hd : 1 ≤ d) (hn : 4 ≤ n) {k : ℕ} (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (rep : J → Disp d) (hi : Function.Injective rep) (hh : ∀ i j, -rep i ≠ rep j)
    (hr : ∀ j, ∃ x y : Site d n, x ≠ y ∧ diff x y = rep j) (c : J → ℝ)
    (hc : ∀ p q : Finset (Site d n) → ℝ, Legal k ((k:ℝ)/(n:ℝ)^d) p →
      Legal k ((k:ℝ)/(n:ℝ)^d) q →
      ∑ j, c j * boxMap d n ((k:ℝ)/(n:ℝ)^d) rep p j =
      ∑ j, c j * boxMap d n ((k:ℝ)/(n:ℝ)^d) rep q j) : ∃ t, ∀ j, c j = t := by
  have same : ∀ p q : Finset (Site d n) → ℝ, Legal k ((k:ℝ)/(n:ℝ)^d) p →
      Legal k ((k:ℝ)/(n:ℝ)^d) q →
      avg p (energy (fun x y => coeff rep c (diff x y))) =
      avg q (energy (fun x y => coeff rep c (diff x y))) := by
    intro p q hp hq
    rw [coeff_average rep c (by omega) hp, coeff_average rep c (by omega) hq,hc p q hp hq]
  obtain ⟨t,ht⟩ := fixed_count_annihilator hd hn hk hs _ (coeff_even rep c) same
  refine ⟨t,fun j => ?_⟩
  obtain ⟨x,y,hxy,he⟩ := hr j
  have h := ht x y hxy
  rwa [he,coeff_rep rep hi hh c] at h

theorem diff_zero_iff (x y : Site d n) : diff x y = 0 ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [diff,Pi.zero_apply,sub_eq_zero] at hi
    exact_mod_cast hi.symm
  · rintro rfl; ext i; simp [diff]

theorem full_coeff (rep : J → Disp d) (hi : Function.Injective rep)
    (hh : ∀ i j, -rep i ≠ rep j)
    (cover : ∀ x y : Site d n, x ≠ y → ∃ j, diff x y = rep j ∨ diff x y = -rep j)
    (x y : Site d n) : coeff rep (fun _ => 1) (diff x y) = if x = y then 0 else 1 := by
  by_cases h : x = y
  · rw [if_pos h,(diff_zero_iff x y).mpr h]
    have hn (i : J) : (0 : Disp d) ≠ rep i := by
      intro e
      exact hh i i (by rw [← e,neg_zero])
    simp [coeff,orient,hn]
  · rw [if_neg h]
    obtain ⟨j,hj|hj⟩ := cover x y h
    · rw [hj,coeff_rep rep hi hh]
    · rw [hj,coeff_even,coeff_rep rep hi hh]

theorem pair_count {S : Type*} [DecidableEq S] (X : Finset S) :
    energy (fun x y => if x = y then 0 else 1) X = (X.card : ℝ) * (X.card - 1 : ℝ) := by
  unfold energy
  have h (x : S) (hx : x ∈ X) : (∑ y ∈ X, if x = y then (0:ℝ) else 1) = (X.card : ℝ) - 1 := by
    calc
      _ = ∑ y ∈ X, ((1:ℝ) - if x = y then 1 else 0) := by
        refine sum_congr rfl fun y _ => ?_
        split <;> simp
      _ = _ := by simp [sum_sub_distrib,hx]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

theorem box_sum (hn : 0 < n) {k : ℕ} {φ : ℝ} (hk : (k : ℝ) = (n:ℝ)^d * φ)
    (rep : J → Disp d) (hi : Function.Injective rep) (hh : ∀ i j, -rep i ≠ rep j)
    (cover : ∀ x y : Site d n, x ≠ y → ∃ j, diff x y = rep j ∨ diff x y = -rep j)
    {p : Finset (Site d n) → ℝ} (hp : Legal k φ p) :
    2 * ∑ j, boxMap d n φ rep p j = -(φ*(1-φ)) := by
  let g : Site d n → Site d n → ℝ := fun x y => if x = y then 0 else 1
  have he : (fun x y : Site d n => coeff rep (fun _ => 1) (diff x y)) = g := by
    ext x y
    exact full_coeff rep hi hh cover x y
  have hm : ∑ X, p X = 1 := by simpa [avg] using hp.2.2.1
  have h1 : avg p (energy g) = (k:ℝ) * (k-1:ℝ) := by
    calc
      _ = ∑ X, p X * ((k:ℝ) * (k-1:ℝ)) := by
        apply sum_congr rfl
        intro X _
        by_cases hx : X.card = k
        · rw [show energy g X = _ from pair_count X,hx]
        · simp [hp.2.1 X hx]
      _ = _ := by rw [← sum_mul,hm,one_mul]
  have h2 : (∑ x, ∑ y, g x y * φ^2) = ((n:ℝ)^d * ((n:ℝ)^d - 1)) * φ^2 := by
    simp only [← sum_mul]
    have h := pair_count (univ : Finset (Site d n))
    simp only [energy,card_univ,Site,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
    exact congrArg (fun x : ℝ => x * φ^2) h
  have h := coeff_average rep (fun _ => 1) hn hp
  rw [he,h1] at h
  simp only [one_mul,full_coeff rep hi hh cover] at h
  change (k:ℝ) * (k-1:ℝ) = (2 * ∑ j, boxMap d n φ rep p j) * (n:ℝ)^d +
    ∑ x, ∑ y, g x y * φ^2 at h
  rw [h2,hk] at h
  apply mul_right_cancel₀ (by positivity : (n:ℝ)^d ≠ 0)
  linarith

#print axioms box_sum

#print axioms diff_zero_iff
#print axioms full_coeff
#print axioms pair_count

#print axioms coeff_average
#print axioms box_annihilator

#print axioms coeff_even
#print axioms coeff_rep
#print axioms centered_energy
#print axioms centered_pair
#print axioms centered_coeff
end Paper1.Boxes
end
