import Pilot.Paper2Full.WordLimit

/-! Binary one-site and pair potentials on the full word graph.
The linear terms in old spins are a field on the new spin plus a difference
of endpoint functions. No symmetry of the pair tables is required. -/
open Finset Real
noncomputable section
namespace Paper2.Lattice
variable {r : ℕ}

def rawLog (u : Bool → ℝ) (J : Fin (r+1) → Bool → Bool → ℝ)
    (w : Word (r+1)) (b : Bool) : ℝ := u b + ∑ i, J i (w i) b

theorem spin_coboundary (i : Fin (r+1)) :
    ∃ g : Word (r+1) → ℝ, ∀ w b, spin (w i) = spin b + g (advance w b) - g w := by
  induction i using Fin.reverseInduction with
  | last =>
    refine ⟨fun w => -spin (w (Fin.last r)),?_⟩
    intro w b
    simp only [advance,back,Fin.snoc_last]
    ring
  | cast i ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨fun w => g w - spin (w i.castSucc),?_⟩
    intro w b
    have hs : advance w b i.castSucc = w i.succ := by
      unfold advance back
      rw [Fin.snoc_castSucc]
      rfl
    simp only [hs,hg w b]
    ring

theorem unary_coefficients (u : Bool → ℝ) :
    ∃ c h : ℝ, ∀ b, u b = c + h * spin b := by
  refine ⟨(u true + u false) / 2,(u true - u false) / 2,?_⟩
  intro b
  cases b <;> simp only [spin,Bool.false_eq_true,if_false,if_true] <;> ring

theorem pair_coefficients (J : Bool → Bool → ℝ) :
    ∃ c l h k : ℝ, ∀ a b, J a b = c + l * spin a + (h + k * spin a) * spin b := by
  choose m n hmn using fun a => unary_coefficients (J a)
  obtain ⟨c,l,hm⟩ := unary_coefficients m
  obtain ⟨h,k,hn⟩ := unary_coefficients n
  exact ⟨c,l,h,k,fun a b => by rw [hmn,hm,hn]⟩

theorem pair_coboundary (i : Fin (r+1)) (J : Bool → Bool → ℝ) :
    ∃ (c h k : ℝ) (g : Word (r+1) → ℝ), ∀ w b,
      J (w i) b = c + h * spin b + k * spin (w i) * spin b + g (advance w b) - g w := by
  obtain ⟨c,l,h,k,hJ⟩ := pair_coefficients J
  obtain ⟨g,hg⟩ := spin_coboundary i
  refine ⟨c,l+h,k,fun w => l * g w,?_⟩
  intro w b
  rw [hJ,hg w b]
  ring

theorem rawLog_gauge (u : Bool → ℝ) (J : Fin (r+1) → Bool → Bool → ℝ) :
    ∃ (c h : ℝ) (K : Fin (r+1) → ℝ) (g : Word (r+1) → ℝ), ∀ w b,
      rawLog u J w b = c + field h K w * spin b + g (advance w b) - g w := by
  obtain ⟨d,t,hu⟩ := unary_coefficients u
  choose c h K g hJ using fun i => pair_coboundary i (J i)
  refine ⟨d + ∑ i, c i,t + ∑ i, h i,K,fun w => ∑ i, g i w,?_⟩
  intro w b
  simp only [rawLog,hu,hJ,field,sum_sub_distrib,sum_add_distrib,← sum_mul]
  ring

theorem log_product_weight {u : Bool → ℝ} {J : Fin (r+1) → Bool → Bool → ℝ}
    (hu : ∀ b, 0 < u b) (hJ : ∀ i a b, 0 < J i a b) (w : Word (r+1)) (b : Bool) :
    log (u b * ∏ i, J i (w i) b) = rawLog (fun a => log (u a))
      (fun i a t => log (J i a t)) w b := by
  rw [log_mul (hu b).ne' (prod_pos fun i _ => hJ i (w i) b).ne',
    Real.log_prod _ _ (fun i _ => (hJ i (w i) b).ne')]
  rfl

theorem product_weight_exp {u : Bool → ℝ} {J : Fin (r+1) → Bool → Bool → ℝ}
    (hu : ∀ b, 0 < u b) (hJ : ∀ i a b, 0 < J i a b) (w : Word (r+1)) (b : Bool) :
    u b * ∏ i, J i (w i) b = exp (rawLog (fun a => log (u a))
      (fun i a t => log (J i a t)) w b) := by
  rw [← log_product_weight hu hJ w b,exp_log (mul_pos (hu b) (prod_pos fun i _ => hJ i (w i) b))]

theorem rowLog_product_weight {u : Bool → ℝ} {J : Fin (r+1) → Bool → Bool → ℝ}
    (hu : ∀ b, 0 < u b) (hJ : ∀ i a b, 0 < J i a b) :
    rowLog (fun w b => u b * ∏ i, J i (w i) b) := by
  obtain ⟨c,h,K,g,hg⟩ := rawLog_gauge (fun a => log (u a)) (fun i a t => log (J i a t))
  exact ⟨c,h,K,g,fun w b => (log_product_weight hu hJ w b).trans (hg w b)⟩

theorem rowLog_normalize {q : Word (r+1) → Bool → ℝ} {a : ℝ} {v : Word (r+1) → ℝ}
    (hq : ∀ w b, 0 < q w b) (hr : rowLog q) (ha : 0 < a) (hv : ∀ w, 0 < v w) :
    rowLog (fun w b => q w b * v (advance w b) / (a * v w)) := by
  obtain ⟨c,h,J,g,hg⟩ := hr
  refine ⟨c - log a,h,J,fun w => g w + log (v w),?_⟩
  intro w b
  rw [log_div (mul_pos (hq w b) (hv _)).ne' (mul_pos ha (hv w)).ne',
    log_mul (hq w b).ne' (hv _).ne',log_mul ha.ne' (hv w).ne',hg]
  ring

#print axioms spin_coboundary
#print axioms unary_coefficients
#print axioms pair_coefficients
#print axioms pair_coboundary
#print axioms rawLog_gauge
#print axioms log_product_weight
#print axioms product_weight_exp
#print axioms rowLog_product_weight
#print axioms rowLog_normalize
end Paper2.Lattice
end
