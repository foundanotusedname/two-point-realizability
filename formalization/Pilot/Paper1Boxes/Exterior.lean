import Pilot.Paper1Boxes.Representatives
import Pilot.Paper1Boxes.Filling

/-! The exterior correction is computed from the law of actual q-site shapes.
For each shape the root is averaged over its q sites. -/
open Finset
noncomputable section
namespace Paper1.Boxes
variable {d n q : ℕ}

abbrev Shape (d n q : ℕ) := Fin q ↪ Site d n

def multiplicity (f : Shape d n q) (z : Disp d) : ℝ :=
  ∑ i : Fin q, ∑ l : Fin q, if diff (f i) (f l) = z then (1:ℝ) else 0

theorem mult_bounds (f : Shape d n q) (z : Disp d) :
    0 ≤ multiplicity f z ∧ multiplicity f z ≤ (q:ℝ) := by
  unfold multiplicity
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun l _ => by split <;> norm_num
  · have h (i : Fin q) : (∑ l : Fin q, if diff (f i) (f l) = z then (1:ℝ) else 0) ≤ 1 := by
      by_cases he : ∃ l, diff (f i) (f l) = z
      · obtain ⟨l,hl⟩ := he
        rw [sum_eq_single l]
        · simp [hl]
        · intro m _ hml
          apply if_neg
          intro hm
          apply hml
          apply f.injective
          funext k
          have h := congrFun (hm.trans hl.symm) k
          simp only [diff,sub_left_inj] at h
          apply Fin.ext
          exact Int.ofNat_injective h
        · simp
      · push_neg at he
        simp [he]
    exact (sum_le_sum (fun i _ => h i)).trans (by simp)

theorem mult_sum (f : Shape d n q) :
    2 * ∑ j : Axis d n, multiplicity f (representative d n j) = (q:ℝ)*((q:ℝ)-1) := by
  let r := representative d n
  have h (i l : Fin q) :
      (∑ j, orient (diff (f i) (f l)) (r j)) = (if i = l then (0:ℝ) else 1) := by
    have he := full_coeff r (rep_injective d n) rep_opposite rep_cover (f i) (f l)
    simpa only [coeff,one_mul,f.injective.eq_iff] using he
  have htot : (∑ i : Fin q, ∑ l : Fin q, ∑ j, orient (diff (f i) (f l)) (r j)) =
      (q:ℝ)*((q:ℝ)-1) := by
    simp_rw [h]
    simpa only [energy,card_univ,Fintype.card_fin] using pair_count (univ : Finset (Fin q))
  rw [← htot]
  change 2 * ∑ j, multiplicity f (r j) = _
  simp_rw [orient,← diff_symm (f _) (f _),sum_add_distrib]
  let a (i l : Fin q) (j : Axis d n) := if diff (f i) (f l) = r j then (1:ℝ) else 0
  have h1 : ∑ j, multiplicity f (r j) = ∑ i, ∑ l, ∑ j, a i l j := by
    unfold multiplicity
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [two_mul,h1]
  exact congrArg (fun x : ℝ => (∑ i, ∑ l, ∑ j, a i l j) + x)
    (sum_comm (s := univ) (t := univ) (f := fun i l => ∑ j, a i l j))

def shapeCov (p : ℕ) (f : Shape d n q) (j : Axis d n) : ℝ :=
  (∑ i : Fin q, ∑ l : Fin q, if diff (f i) (f l) = representative d n j then
    avg (uniform p) (fun X => occ i X * occ l X) - ((p:ℝ)/q)^2 else 0) / q

theorem shape_formula {p : ℕ} (hp : p ≤ q) (hq : 2 ≤ q) (f : Shape d n q) (j : Axis d n) :
    let φ := (p:ℝ)/q
    shapeCov p f j = (-(φ*(1-φ)) / ((q:ℝ)-1)) * multiplicity f (representative d n j) / q := by
  intro φ
  have h0 : representative d n j ≠ 0 := by
    intro he
    exact rep_opposite j j (by rw [he,neg_zero])
  unfold shapeCov multiplicity
  simp only [mul_sum]
  congr 1
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun l _ => ?_))
  by_cases h : diff (f i) (f l) = representative d n j
  · have hne : i ≠ l := by
      intro e
      exact h0 (h.symm.trans ((diff_zero_iff _ _).mpr (congrArg f e)))
    rw [if_pos h,if_pos h,mul_one,(uniform_group hp hq).2 i l,if_neg hne]
  · rw [if_neg h,if_neg h,mul_zero]

theorem shape_total {p : ℕ} (hp : p ≤ q) (hq : 2 ≤ q) (f : Shape d n q) :
    let φ := (p:ℝ)/q
    2 * ∑ j, shapeCov p f j = -(φ*(1-φ)) := by
  intro φ
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q:ℝ) ≠ 0 := by linarith
  have hq1 : (q:ℝ)-1 ≠ 0 := by linarith
  simp only [shape_formula hp hq,← sum_div,← mul_sum,← mul_div_assoc]
  rw [mul_left_comm (2:ℝ) _ (∑ j, multiplicity f (representative d n j)),mult_sum]
  unfold φ
  field_simp
  ring

theorem shape_nonpos {p : ℕ} (hp : p ≤ q) (hq : 2 ≤ q) (f : Shape d n q) (j : Axis d n) :
    shapeCov p f j ≤ 0 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < (q:ℝ) := by linarith
  have hp' : (p:ℝ)/q ≤ 1 := (div_le_one h0).mpr (by exact_mod_cast hp)
  rw [shape_formula hp hq]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) (by linarith)))
      (by linarith)) (mult_bounds _ _).1) h0.le

variable {W : Type*} [Fintype W]

def exterior (p : ℕ) (f : W → Shape d n q) (w : W → ℝ) (j : Axis d n) : ℝ :=
  ∑ x, w x * shapeCov p (f x) j

theorem exterior_bounds {p : ℕ} (hp : p ≤ q) (hq : 2 ≤ q) (f : W → Shape d n q)
    (w : W → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) :
    let φ := (p:ℝ)/q
    2 * ∑ j, exterior p f w j = -(φ*(1-φ)) ∧ ‖exterior p f w‖ ≤ φ*(1-φ) := by
  intro φ
  have hsum : 2 * ∑ j, exterior p f w j = -(φ*(1-φ)) := by
    unfold exterior
    rw [sum_comm,mul_sum]
    calc
      _ = ∑ x, w x * (-(φ*(1-φ))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum,mul_left_comm (2:ℝ),shape_total hp hq]
      _ = _ := by rw [← sum_mul,hm,one_mul]
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hφ : 0 ≤ φ := by unfold φ; positivity
  have hφ' : φ ≤ 1 := (div_le_one (by linarith : 0 < (q:ℝ))).mpr (by exact_mod_cast hp)
  have hv : 0 ≤ φ*(1-φ) := mul_nonneg hφ (sub_nonneg.mpr hφ')
  have hn (j) : exterior p f w j ≤ 0 := sum_nonpos fun x _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw x) (shape_nonpos hp hq _ _)
  refine ⟨hsum,(pi_norm_le_iff_of_nonneg hv).mpr (fun j => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonpos (hn j)]
  have hle := single_le_sum (f := fun i => -exterior p f w i)
    (fun i _ => neg_nonneg.mpr (hn i)) (mem_univ j)
  rw [sum_neg_distrib] at hle
  change -exterior p f w j ≤ -∑ i, exterior p f w i at hle
  exact hle.trans (by linarith only [hsum,hv])

theorem correct_exterior {k p : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (hp : p ≤ q) (hq : 2 ≤ q) (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {a | Legal k φ a}) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 1-δ < c → c ≤ 1 →
      ∀ (f : W → Shape d n q) (w : W → ℝ), (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
      ∃ a, Legal k φ a ∧ c • boxMap d n φ (representative d n) a + (1-c) • exterior p f w = y := by
  intro φ hy
  obtain ⟨δ,hδ,ht⟩ := correct_displacements hd hn hk hs y hy
  refine ⟨δ,hδ,fun c hc hc' f w hw hm => ?_⟩
  have hb := exterior_bounds hp hq f w hw hm
  dsimp only at hb
  rw [← he] at hb
  exact ht c hc hc' _ hb.1 hb.2

#print axioms mult_bounds
#print axioms mult_sum
#print axioms shape_formula
#print axioms shape_total
#print axioms shape_nonpos
#print axioms exterior_bounds
#print axioms correct_exterior
end Paper1.Boxes
end
