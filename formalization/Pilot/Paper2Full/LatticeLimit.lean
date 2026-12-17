import Pilot.Paper2Full.Transfer

/-! Finite-range Gibbs chains. Limiting transition probabilities can be controlled
by comparing two fixed edge laws with the same energy moments. This avoids bounds
on the parameters and the entropy-continuity argument at the dimer endpoint. -/
open Filter Topology Real Finset
noncomputable section
namespace Paper2.Lattice
set_option maxHeartbeats 800000

variable {E V I : Type} [Fintype E] [Fintype I]

def avg (w f : E → ℝ) := ∑ e, w e * f e

def matching (src dst : E → V) (w : E → ℝ) :=
  ∀ g : V → ℝ, avg w (g ∘ src) = avg w (g ∘ dst)

def potential (src dst : E → V) (u : I → E → ℝ)
    (c : ℝ) (θ : I → ℝ) (g : V → ℝ) (e : E) :=
  c + ∑ i, θ i * u i e + (g (dst e) - g (src e))

theorem avg_potential {src dst : E → V} {w : E → ℝ} (hm : matching src dst w)
    (h1 : ∑ e, w e = 1) (u : I → E → ℝ) (c : ℝ) (θ : I → ℝ) (g : V → ℝ) :
    avg w (potential src dst u c θ g) = c + ∑ i, θ i * avg w (u i) := by
  have hg := hm g
  unfold avg at *
  simp only [Function.comp_apply] at hg
  simp only [potential, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hg,
    sub_self, add_zero, ← sum_mul, h1, one_mul]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring

theorem avg_log_eq {src dst : E → V} {w v : E → ℝ} {u : I → E → ℝ}
    (hw : matching src dst w) (hv : matching src dst v)
    (hw1 : ∑ e, w e = 1) (hv1 : ∑ e, v e = 1)
    (hx : ∀ i, avg w (u i) = avg v (u i)) {p : E → ℝ}
    {c : ℝ} {θ : I → ℝ} {g : V → ℝ}
    (hp : ∀ e, log (p e) = potential src dst u c θ g e) :
    avg w (fun e => log (p e)) = avg v (fun e => log (p e)) := by
  rw [show (fun e => log (p e)) = _ from funext hp,
    avg_potential hw hw1, avg_potential hv hv1]
  simp_rw [hx]

/-- Fixed edge weights let us take logarithms only on edges of positive
limiting probability. At all other edges the weighted summand is identically zero. -/
theorem avg_log_tendsto {p : ℕ → E → ℝ} {P w : E → ℝ}
    (hp : ∀ e, Tendsto (fun n => p n e) atTop (𝓝 (P e)))
    (hs : ∀ e, w e ≠ 0 → 0 < P e) :
    Tendsto (fun n => avg w (fun e => log (p n e))) atTop
      (𝓝 (avg w (fun e => log (P e)))) := by
  unfold avg
  apply tendsto_finset_sum
  intro e _
  by_cases h : w e = 0
  · simp [h]
  · exact ((hp e).log (hs e h).ne').const_mul _

/-- No uniform bound on the pair couplings or external fields is used. -/
theorem limit_support {p : ℕ → E → ℝ} {P w v : E → ℝ}
    (h0 : ∀ n e, 0 < p n e) (h1 : ∀ n e, p n e ≤ 1)
    (hp : ∀ e, Tendsto (fun n => p n e) atTop (𝓝 (P e)))
    (hs : ∀ e, w e ≠ 0 → 0 < P e) (hv : ∀ e, 0 ≤ v e)
    (he : ∀ n, avg w (fun e => log (p n e)) = avg v (fun e => log (p n e)))
    (e : E) (he' : 0 < v e) : 0 < P e := by
  classical
  let K := avg w (fun i => log (P i))
  have ht : Tendsto (fun n => avg w (fun i => log (p n i))) atTop (𝓝 K) :=
    avg_log_tendsto hp hs
  have hle : exp ((K - 1) / v e) ≤ P e := by
    refine ge_of_tendsto (hp e) ?_
    filter_upwards [ht.eventually (lt_mem_nhds (show K - 1 < K by linarith))] with n hn
    apply le_of_lt
    rw [← Real.lt_log_iff_exp_lt (h0 n e), div_lt_iff₀ he', mul_comm]
    rw [he n] at hn
    apply lt_of_lt_of_le hn
    unfold avg
    rw [← add_sum_erase _ _ (mem_univ e)]
    exact add_le_of_nonpos_right (sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (hv i) (log_nonpos (h0 n i).le (h1 n i))))
  exact (exp_pos _).trans_le hle

/-- Full support of a comparison flow propagates to the limiting transition
kernel whenever the limiting edge flow factors through that kernel. -/
theorem gibbs_limit_support {src dst : E → V} {u : I → E → ℝ}
    {p : ℕ → E → ℝ} {P w v : E → ℝ} {mass : V → ℝ}
    (h0 : ∀ n e, 0 < p n e) (h1 : ∀ n e, p n e ≤ 1)
    (hp : ∀ e, Tendsto (fun n => p n e) atTop (𝓝 (P e)))
    (hlog : ∀ n, ∃ c θ g, ∀ e, log (p n e) = potential src dst u c θ g e)
    (hw : matching src dst w) (hv : matching src dst v)
    (hw1 : ∑ e, w e = 1) (hv1 : ∑ e, v e = 1)
    (hfac : ∀ e, w e = mass (src e) * P e) (hnn : ∀ e, 0 ≤ v e)
    (hx : ∀ i, avg w (u i) = avg v (u i))
    (e : E) (he : 0 < v e) : 0 < P e := by
  refine limit_support (w := w) h0 h1 hp ?_ hnn ?_ e he
  · intro j hj
    apply lt_of_le_of_ne (ge_of_tendsto (hp j) (Eventually.of_forall fun n => (h0 n j).le))
    intro hz
    exact hj (by rw [hfac, ← hz, mul_zero])
  · intro n
    obtain ⟨c,θ,g,h⟩ := hlog n
    exact avg_log_eq hw hv hw1 hv1 hx h

theorem compact_subsequence {κ : Type} [Fintype κ]
    (p : ℕ → κ → ℝ) (hp : ∀ n i, p n i ∈ Set.Icc (0:ℝ) 1) :
    ∃ P : κ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => p (φ n) i) atTop (𝓝 (P i)) := by
  have h : ∀ n, p n ∈ Set.Icc (0 : κ → ℝ) 1 := fun n =>
    ⟨fun i => (hp n i).1, fun i => (hp n i).2⟩
  obtain ⟨P,_,φ,hφ,hP⟩ := isCompact_Icc.tendsto_subseq h
  exact ⟨P,φ,hφ,tendsto_pi_nhds.mp hP⟩


section Blocks
variable {S : Type} [Fintype S]

/-- A transfer row reads the oldest bit first and appends a fresh bit. -/
def binaryTransfer (p : S → Bool → ℝ) (shift : S → Bool → S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f i := p i false * f (shift i false) + p i true * f (shift i true)
  map_add' := by intro f g; ext i; simp only [Pi.add_apply]; ring
  map_smul' := by
    intro c f
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- The determinant of a two-row block is nonzero as soon as the
extreme pair coupling is nonzero, regardless of the one-body terms. -/
theorem block_det (a b c d J : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hJ : J ≠ 0) (h : log a + log d - log b - log c = 4 * J) :
    a * d - b * c ≠ 0 := by
  intro hz
  have hh := congrArg Real.log (sub_eq_zero.mp hz)
  rw [Real.log_mul ha.ne' hd.ne',Real.log_mul hb.ne' hc.ne'] at hh
  exact hJ (by linarith)

variable {A : Type}

omit [Fintype S] in
theorem transfer_inj (p : S → Bool → ℝ) (shift : S → Bool → S)
    (first last : A → Bool → S)
    (hend : ∀ s : S, ∃ a b, last a b = s)
    (hs : ∀ a i j, shift (first a i) j = last a j)
    (hdet : ∀ a, p (first a false) false * p (first a true) true -
      p (first a false) true * p (first a true) false ≠ 0)
    : Function.Injective (binaryTransfer p shift) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  ext i
  obtain ⟨a,b,rfl⟩ := hend i
  have h0 := congrFun hf (first a false)
  have h1 := congrFun hf (first a true)
  simp only [binaryTransfer, LinearMap.coe_mk, AddHom.coe_mk, hs, Pi.zero_apply] at h0 h1
  cases b
  · apply (mul_eq_zero.mp (show (p (first a false) false * p (first a true) true -
      p (first a false) true * p (first a true) false) * f (last a false) = 0 from ?_)).resolve_left (hdet a)
    linear_combination p (first a true) true * h0 - p (first a false) true * h1
  · apply (mul_eq_zero.mp (show (p (first a false) false * p (first a true) true -
      p (first a false) true * p (first a true) false) * f (last a true) = 0 from ?_)).resolve_left (hdet a)
    linear_combination p (first a false) false * h1 - p (first a true) false * h0

theorem binary_obstruction (p : S → Bool → ℝ) (shift : S → Bool → S)
    (first last : A → Bool → S)
    (hend : ∀ s : S, ∃ a b, last a b = s)
    (hs : ∀ a i j, shift (first a i) j = last a j)
    (hp : ∀ a b, 0 < p a b) (J : ℝ) (hJ : J ≠ 0)
    (h : ∀ a, log (p (first a false) false) + log (p (first a true) true) -
      log (p (first a false) true) - log (p (first a true) false) = 4 * J)
    (mass f : S → ℝ) (hπ : ∑ i, mass i = 1) (hf : ∀ i, f i ^ 2 = 1)
    (N : ℕ) :
    ∃ k ≥ N, (∑ i, mass i * f i * ((binaryTransfer p shift)^[k] f) i) ≠ 0 := by
  have hi := transfer_inj p shift first last hend hs
    (fun a => block_det _ _ _ _ J (hp _ _) (hp _ _) (hp _ _) (hp _ _) hJ (h a))
  let e := LinearEquiv.ofBijective (binaryTransfer p shift)
    ⟨hi, LinearMap.surjective_of_injective hi⟩
  exact transfer_obstruction e mass f hπ hf N

end Blocks

section Words
abbrev Word (r : ℕ) := Fin r → Bool
variable {r : ℕ}

def spin (b : Bool) : ℝ := if b then 1 else -1

def front (w : Word r) (a : Bool) : Word (r+1) := Fin.cons a w
def back (w : Word r) (b : Bool) : Word (r+1) := Fin.snoc w b
def cut (w : Word (r+1)) : Word r := Fin.tail w
def advance (w : Word (r+1)) (b : Bool) : Word (r+1) := back (cut w) b
def obs (w : Word (r+1)) : ℝ := spin (w (Fin.last r))
def field (h : ℝ) (J : Fin r → ℝ) (w : Word r) := h + ∑ i, J i * spin (w i)
def rowLog (p : Word (r+1) → Bool → ℝ) :=
  ∃ (c h : ℝ) (J : Fin (r+1) → ℝ) (g : Word (r+1) → ℝ), ∀ w b,
    log (p w b) = c + field h J w * spin b + g (advance w b) - g w

@[simp] theorem cut_front (w : Word r) (a : Bool) : cut (front w a) = w :=
  Fin.tail_cons _ _

@[simp] theorem advance_front (w : Word r) (a b : Bool) :
    advance (front w a) b = back w b := by simp [advance]

theorem back_onto (w : Word (r+1)) : ∃ a b, back a b = w :=
  ⟨Fin.init w, w (Fin.last r), Fin.snoc_init_self w⟩

theorem front_cut (w : Word (r+1)) : front (cut w) (w 0) = w := by
  ext j
  cases j using Fin.cases <;> simp [front,cut,Fin.tail]

theorem cut_advance (w : Word (r+1+1)) (b : Bool) :
    cut (advance w b) = advance (cut w) b := by
  change cut (back (cut w) b) = back (cut (cut w)) b
  generalize cut w = v
  conv_lhs => rw [← front_cut v]
  unfold front back
  rw [← Fin.cons_snoc_eq_snoc_cons]
  exact Fin.tail_cons _ _

theorem field_front (w : Word r) (a : Bool) (h : ℝ) (J : Fin (r+1) → ℝ) :
    field h J (front w a) = J 0 * spin a + field h (Fin.tail J) w := by
  simp [field, Fin.sum_univ_succ,front,Fin.tail]
  ring

/-- Removal of a zero outer interaction also removes the oldest symbol
from the Perron correction. This uses both row normalization identities. -/
theorem delete_oldest {p : Word (r+1) → Bool → ℝ} {h c : ℝ}
    {J : Fin (r+1) → ℝ} {g : Word (r+1) → ℝ}
    (hp : ∀ w b, 0 < p w b) (hs : ∀ w, p w false + p w true = 1)
    (he : ∀ w b, log (p w b) = c + field h J w * spin b + g (advance w b) - g w)
    (hz : J 0 = 0) (w : Word (r+1)) :
    g (front (cut w) false) = g w ∧ ∀ b, p (front (cut w) false) b = p w b := by
  let v := front (cut w) false
  have hfield : field h J w = field h J v := by
    conv_lhs => rw [← front_cut w]
    simp [v,field_front,hz]
  have ha : ∀ b, p v b = exp (g w - g v) * p w b := by
    intro b
    apply Real.log_injOn_pos (hp v b) (mul_pos (exp_pos _) (hp w b))
    rw [Real.log_mul (exp_pos _).ne' (hp w b).ne', log_exp,he,he,hfield]
    have hshift : advance v b = advance w b := by simp [v,advance]
    rw [hshift]
    ring
  have h1 := hs v
  rw [ha,ha, ← mul_add,hs,mul_one,Real.exp_eq_one_iff] at h1
  have hv : g w = g v := sub_eq_zero.mp h1
  refine ⟨hv.symm, fun b => ?_⟩
  simpa only [hv, sub_self,exp_zero,one_mul] using ha b

abbrev step (p : Word (r+1) → Bool → ℝ) := binaryTransfer p advance

def liftWord : (Word (r+1) → ℝ) →ₗ[ℝ] (Word (r+1+1) → ℝ) where
  toFun f w := f (cut w)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem remove_step (p : Word (r+1+1) → Bool → ℝ) (q : Word (r+1) → Bool → ℝ)
    (h : ∀ w b, q (cut w) b = p w b) (n : ℕ) :
    (step p)^[n] obs = liftWord ((step q)^[n] obs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext i
    simp only [step,binaryTransfer,liftWord,LinearMap.coe_mk,AddHom.coe_mk,h,cut_advance]

theorem word_obstruction (p : Word (r+1) → Bool → ℝ)
    (hp : ∀ w b, 0 < p w b) (hs : ∀ w, p w false + p w true = 1)
    (hlog : rowLog p) (L : (Word (r+1) → ℝ) →ₗ[ℝ] ℝ)
    (hobs : L obs = 1) (h1 : L ((step p) obs) ≠ 0) :
    ∃ k ≥ 2, L ((step p)^[k] obs) ≠ 0 := by
  induction r with
  | zero =>
    have hf : ∀ (w : Word 1) (b : Bool), obs (advance w b) = spin b := by
      intro w b
      unfold obs advance back
      rw [Fin.snoc_last]
    obtain ⟨c,h,J,g,he⟩ := hlog
    by_cases hJ : J 0 = 0
    · refine ⟨2,le_rfl,?_⟩
      let f := (step p) obs
      have hc (w z : Word 1) : f w = f z := by
        have hw := (delete_oldest hp hs he hJ w).2
        have hz := (delete_oldest hp hs he hJ z).2
        have hz' : cut z = cut w := Subsingleton.elim _ _
        rw [hz'] at hz
        simp only [f,step,binaryTransfer,LinearMap.coe_mk,AddHom.coe_mk,hf, ← hw, ← hz]
      have heq : step p f = f := by
        ext w
        change p w false * f (advance w false) + p w true * f (advance w true) = f w
        rw [hc _ w,hc (advance w true) w,← add_mul,hs,one_mul]
      change L (step p f) ≠ 0
      rw [heq]
      exact h1
    · have hdet (w : Word 0) : p (front w false) false * p (front w true) true -
          p (front w false) true * p (front w true) false ≠ 0 := by
        apply block_det _ _ _ _ (J 0) (hp _ _) (hp _ _) (hp _ _) (hp _ _) hJ
        simp only [he,field_front,advance_front,spin, Bool.false_eq_true,↓reduceIte]
        ring
      have hi := transfer_inj p advance front back back_onto advance_front hdet
      let e := LinearEquiv.ofBijective (step p) ⟨hi, LinearMap.surjective_of_injective hi⟩
      apply Classical.byContradiction
      intro hcontra
      have htail : ∀ n ≥ 2, L ((step p)^[n] obs) = 0 := by
        intro n hn
        exact Classical.byContradiction (fun hnz => hcontra ⟨n,hn,hnz⟩)
      exact one_ne_zero (hobs.symm.trans (backward e L obs 2 htail))
  | succ r ih =>
    obtain ⟨c,h,J,g,he⟩ := hlog
    by_cases hJ : J 0 = 0
    · let q := fun (w : Word (r+1)) => p (front w false)
      have hd := delete_oldest hp hs he hJ
      have eq : ∀ w b, q (cut w) b = p w b := fun w => (hd w).2
      have hq : rowLog q := by
        refine ⟨c,h,Fin.tail J,fun w => g (front w false),?_⟩
        intro w b
        have hf := (hd (advance (front w false) b)).1
        rw [cut_advance,cut_front] at hf
        unfold q
        rw [he,field_front,hJ,zero_mul,zero_add,← hf]
      obtain ⟨k,hk,hk'⟩ := ih q (fun w => hp _) (fun w => hs _) hq (L.comp liftWord) hobs
        (by rw [show (L.comp liftWord) (step q obs) = L (step p obs) from
              congrArg L (remove_step p q eq 1).symm]; exact h1)
      exact ⟨k,hk,by rw [remove_step p q eq]; exact hk'⟩
    · have hdet (w : Word (r+1)) : p (front w false) false * p (front w true) true -
          p (front w false) true * p (front w true) false ≠ 0 := by
        apply block_det _ _ _ _ (J 0) (hp _ _) (hp _ _) (hp _ _) (hp _ _) hJ
        simp only [he,field_front,advance_front,spin, Bool.false_eq_true,↓reduceIte]
        ring
      have hi := transfer_inj p advance front back back_onto advance_front hdet
      let e := LinearEquiv.ofBijective (step p) ⟨hi, LinearMap.surjective_of_injective hi⟩
      apply Classical.byContradiction
      intro hcontra
      have htail : ∀ n ≥ 2, L ((step p)^[n] obs) = 0 := by
        intro n hn
        exact Classical.byContradiction (fun hnz => hcontra ⟨n,hn,hnz⟩)
      exact one_ne_zero (hobs.symm.trans (backward e L obs 2 htail))
end Words
#print axioms cut_front
#print axioms advance_front
#print axioms back_onto
#print axioms front_cut
#print axioms cut_advance
#print axioms field_front
#print axioms delete_oldest
#print axioms remove_step
#print axioms word_obstruction

#print axioms block_det
#print axioms transfer_inj
#print axioms binary_obstruction

#print axioms avg_potential
#print axioms avg_log_eq
#print axioms avg_log_tendsto
#print axioms limit_support
#print axioms gibbs_limit_support
#print axioms compact_subsequence
end Paper2.Lattice
