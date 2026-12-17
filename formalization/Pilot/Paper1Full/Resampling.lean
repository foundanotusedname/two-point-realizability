import Pilot.Paper1Full.Prediction
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.Variance
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory Finset ProbabilityTheory
noncomputable section
namespace Paper1Full.Resampling
open Paper1Full.Prediction

set_option maxHeartbeats 600000

variable {A I J : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

abbrev iid (I : Type) := Measure.infinitePi (fun _ : I => μ)

theorem eval_law (i : I) : (iid μ I).map (fun x => x i) = μ := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have h := Measure.infinitePi_pi (fun _ : I => μ) (s := {i}) (t := fun _ => s)
    (fun _ _ => hs)
  simpa [Set.pi, Set.preimage] using h

theorem independent_labels (I : Type) :
    iIndepFun (fun i : I => fun ω : I → A => ω i) (iid μ I) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t ht
  have eq : (⋂ i ∈ s, (fun x : I → A => x i) ⁻¹' t i) = Set.pi (s : Set I) t := by
    ext x; simp [Set.mem_pi]
  rw [eq, Measure.infinitePi_pi _ ht]
  exact prod_congr rfl fun i hi => by
    rw [← Measure.map_apply (measurable_pi_apply i) (ht i hi), eval_law]

theorem finite_law [Fintype J] (g : J → I) (hg : Function.Injective g) :
    (iid μ I).map (fun ω j => ω (g j)) = Measure.pi (fun _ : J => μ) := by
  have h := (independent_labels μ I).precomp hg
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (g i)).aemeasurable)] at h
  simpa only [eval_law] using h

theorem transfer [Fintype J] (g : J → I) (hg : Function.Injective g) (F : (J → A) → ℝ)
    (hF : Measurable F) :
    (∫ ω, F (fun j => ω (g j)) ∂iid μ I) = ∫ ω, F ω ∂Measure.pi (fun _ : J => μ) := by
  rw [← finite_law μ g hg]
  exact (integral_map (measurable_pi_lambda _ (fun j => measurable_pi_apply (g j))).aemeasurable
    hF.aestronglyMeasurable).symm

theorem disjoint_windows [Fintype J] (g h : J → I)
    (hd : ∀ a b, g a ≠ h b) (F : (J → A) → ℝ) (hF : Measurable F) :
    IndepFun (fun ω => F (fun j => ω (g j))) (fun ω => F (fun j => ω (h j))) (iid μ I) := by
  classical
  let S := univ.image g
  let T := univ.image h
  have hdis : Disjoint S T := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    exact hd a b he.symm
  let p : J → S := fun i => ⟨g i,mem_image_of_mem g (mem_univ i)⟩
  let q : J → T := fun i => ⟨h i,mem_image_of_mem h (mem_univ i)⟩
  have h1 : Measurable (fun x : S → A => F (fun j => x (p j))) :=
    hF.comp (measurable_pi_lambda _ (fun j => measurable_pi_apply (p j)))
  have h2 : Measurable (fun x : T → A => F (fun j => x (q j))) :=
    hF.comp (measurable_pi_lambda _ (fun j => measurable_pi_apply (q j)))
  exact ((independent_labels μ I).indepFun_finset S T hdis (fun i => measurable_pi_apply i)).comp h1 h2

theorem disjoint_integral [Fintype J] (g h : J → I)
    (hd : ∀ a b, g a ≠ h b) (F : (J → A) → ℝ) (hF : Measurable F) :
    (∫ ω, F (fun i => ω (g i)) * F (fun i => ω (h i)) ∂iid μ I) =
    (∫ ω, F (fun i => ω (g i)) ∂iid μ I) * ∫ ω, F (fun i => ω (h i)) ∂iid μ I := by
  let f := fun ω : I → A => F (fun i => ω (g i))
  let k := fun ω : I → A => F (fun i => ω (h i))
  have hf : Measurable f := hF.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (g i)))
  have hk : Measurable k := hF.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (h i)))
  have he := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hk.aemeasurable).mp
    (disjoint_windows μ g h hd F hF)
  have hp : Measurable (fun x : ℝ × ℝ => x.1*x.2) := by fun_prop
  have eq := integral_map (μ := iid μ I) (hf.prodMk hk).aemeasurable hp.aestronglyMeasurable
  rw [he,integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),
    integral_map hf.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable,
    integral_map hk.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at eq
  exact eq.symm

abbrev Grid (d : ℕ) := Fin d → ℤ
def box (d r : ℕ) : Finset (Grid d) :=
  Fintype.piFinset (fun _ => Icc (-(r:ℤ)) (r:ℤ))

variable {d r : ℕ}
theorem box_mem (x : Grid d) : x ∈ box d r ↔ ∀ i, -(r:ℤ) ≤ x i ∧ x i ≤ (r:ℤ) := by
  simp [box, Fintype.mem_piFinset]

abbrev Torus (d : ℕ) (n : ℕ → ℕ) := (i : Fin d) → ZMod (n i)
def modMap (n : ℕ → ℕ) : Grid d →+ Torus d n where
  toFun x := fun i => (x i : ZMod (n i))
  map_zero' := by ext i; simp
  map_add' := by intro a b; ext i; simp

theorem mod_inj (n : ℕ → ℕ) (hn : ∀ i, 4*r < n i) :
    Set.InjOn (modMap n) (box d (2*r) : Set (Grid d)) := by
  intro x hx y hy h
  funext i
  have a := (box_mem x).mp hx i
  have b := (box_mem y).mp hy i
  have e := (ZMod.intCast_eq_intCast_iff (x i) (y i) (n i)).mp (congrFun h i)
  have h0 := hn i
  rcases lt_trichotomy (x i) (y i) with hlt|he|hgt
  · have hl := Int.le_of_dvd (sub_pos.mpr hlt) e.dvd
    omega
  · exact he
  · have hl := Int.le_of_dvd (sub_pos.mpr hgt) e.symm.dvd
    omega

theorem sub_box (a b : box d r) : (a.val - b.val) ∈ box d (2*r) := by
  apply (box_mem _).mpr
  intro i
  have ha := (box_mem _).mp a.property i
  have hb := (box_mem _).mp b.property i
  rw [Pi.sub_apply]
  omega

theorem mod_window (n : ℕ → ℕ) (hn : ∀ i, 4*r < n i) (z : Torus d n) :
    Function.Injective (fun j : box d r => z + modMap n j.val) := by
  intro a b h
  have hm (x : box d r) : x.val ∈ box d (2*r) := by
    apply (box_mem _).mpr
    intro i
    have hh := (box_mem _).mp x.property i
    omega
  exact Subtype.ext (mod_inj n hn (hm a) (hm b) (add_left_cancel h))


theorem transport_pair {K : Type} [Fintype J] (S : Finset I) (g h : J → I)
    (h₁ : ∀ j, g j ∈ S) (h₂ : ∀ j, h j ∈ S)
    (e : I → K) (he : Set.InjOn e (S : Set I)) (F : (J → A) → ℝ) (hF : Measurable F) :
    (∫ ω, F (fun j => ω (e (g j))) * F (fun j => ω (e (h j))) ∂iid μ K) =
    (∫ ω, F (fun j => ω (g j)) * F (fun j => ω (h j)) ∂iid μ I) := by
  let p : J → S := fun i => ⟨g i,h₁ i⟩
  let q : J → S := fun i => ⟨h i,h₂ i⟩
  let G : (S → A) → ℝ := fun x => F (fun i => x (p i)) * F (fun i => x (q i))
  have hG : Measurable G :=
    (hF.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (p i)))).mul
    (hF.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (q i))))
  have hinj : Function.Injective (fun i : S => e i.val) :=
    fun i j hij => Subtype.ext (he i.property j.property hij)
  exact (transfer μ _ hinj G hG).trans
    (transfer μ (fun i : S => i.val) Subtype.val_injective G hG).symm

def cov (F : (box d r → A) → ℝ) (y : Grid d) : ℝ :=
  ∫ ω, F (fun j => ω j.val) * F (fun j => ω (y+j.val)) ∂iid μ (Grid d)
def susceptibility (F : (box d r → A) → ℝ) : ℝ := ∑ y ∈ box d (2*r), cov μ F y

def windowUnion (d r : ℕ) (y : Grid d) : Finset (Grid d) :=
  box d r ∪ (box d r).image (fun i => y + i)

theorem pair_transfer {K : Type} (F : (box d r → A) → ℝ) (hF : Measurable F)
    (y : Grid d) (e : Grid d → K)
    (he : Set.InjOn e (windowUnion d r y : Set (Grid d))) :
    (∫ ω, F (fun j => ω (e j.val)) * F (fun j => ω (e (y+j.val))) ∂iid μ K) = cov μ F y := by
  exact transport_pair μ (windowUnion d r y) (fun j : box d r => j.val)
    (fun j => y+j.val) (fun j => mem_union_left _ j.property)
    (fun j => mem_union_right _ (mem_image_of_mem _ j.property)) e he F hF

theorem lift_injective (n : ℕ → ℕ) (hn : ∀ i, 4*r < n i) (x : Torus d n)
    (y : Grid d) (hy : y ∈ box d (2*r)) :
    Set.InjOn (fun z => x + modMap n z) (windowUnion d r y : Set (Grid d)) := by
  have hbox (z : Grid d) (hz : z ∈ windowUnion d r y) (i : Fin d) :
      (-(r:ℤ) ≤ z i ∧ z i ≤ (r:ℤ)) ∨
      (y i - (r:ℤ) ≤ z i ∧ z i ≤ y i + (r:ℤ)) := by
    rcases mem_union.mp hz with h|h
    · exact Or.inl ((box_mem _).mp h i)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have hi := (box_mem _).mp ha i
      right
      simp only [Pi.add_apply]
      omega
  intro a ha b hb hab
  funext i
  have e := (ZMod.intCast_eq_intCast_iff (a i) (b i) (n i)).mp (congrFun (add_left_cancel hab) i)
  have h0 := hn i
  have h₁ := hbox a ha i
  have h₂ := hbox b hb i
  have h₃ := (box_mem y).mp hy i
  rcases lt_trichotomy (a i) (b i) with hlt|he|hgt
  · have hl := Int.le_of_dvd (sub_pos.mpr hlt) e.dvd
    omega
  · exact he
  · have hl := Int.le_of_dvd (sub_pos.mpr hgt) e.symm.dvd
    omega

def torusWindow (n : ℕ → ℕ) (x : Torus d n) (j : box d r) := x + modMap n j.val

theorem torus_row (F : (box d r → A) → ℝ) (hF : Measurable F)
    (h0 : (∫ ω, F ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (n : ℕ → ℕ) (hn : ∀ i, 4*r < n i) [∀ i : Fin d, NeZero (n i)] (x : Torus d n) :
    (∑ z : Torus d n, ∫ ω, F (fun j => ω (torusWindow n x j)) *
        F (fun j => ω (torusWindow n z j)) ∂iid μ (Torus d n)) = susceptibility μ F := by
  classical
  let e : Grid d → Torus d n := fun y => x + modMap n y
  let s := (box d (2*r)).image e
  let H := fun z : Torus d n => ∫ ω, F (fun j => ω (torusWindow n x j)) *
       F (fun j => ω (torusWindow n z j)) ∂iid μ (Torus d n)
  have hz (z : Torus d n) (_ : z ∈ univ) (ho : z ∉ s) : H z = 0 := by
    have hd (a b : box d r) : torusWindow n x a ≠ torusWindow n z b := by
      intro h
      apply ho
      refine mem_image.mpr ⟨a.val-b.val,sub_box a b,?_⟩
      unfold e
      rw [map_sub, ← add_sub_assoc, sub_eq_iff_eq_add]
      exact h
    unfold H
    rw [disjoint_integral μ _ _ hd F hF,
      transfer μ (torusWindow n x) (mod_window n hn x) F hF, h0, zero_mul]
  change ∑ z, H z = _
  rw [← sum_subset (subset_univ s) hz]
  unfold s
  rw [sum_image (fun a ha b hb h => mod_inj n hn ha hb (add_left_cancel h))]
  apply sum_congr rfl
  intro y hy
  have hp := pair_transfer μ F hF y e (lift_injective n hn x y hy)
  simp only [H,torusWindow,e,map_add,add_assoc] at hp ⊢
  exact hp


def bit (b : Bool) : ℤ := if b then 1 else 0
def raw (F : (box d r → A) → Bool) (ω : box d r → A) : ℝ := bit (F ω)
def center (F : (box d r → A) → Bool) (φ : ℝ) (ω : box d r → A) : ℝ := raw F ω - φ
def density (F : (box d r → A) → Bool) : ℝ :=
  ∫ ω, raw F ω ∂Measure.pi (fun _ : box d r => μ)

theorem raw_meas (F : (box d r → A) → Bool) (hF : Measurable F) : Measurable (raw F) :=
  (measurable_of_finite (fun b => (bit b : ℝ))).comp hF

theorem raw_int {K : Type} (F : (box d r → A) → Bool) (hF : Measurable F) (g : box d r → K) :
    Integrable (fun ω => raw F (fun j => ω (g j))) (iid μ K) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((raw_meas F hF).comp
      (measurable_pi_lambda _ (fun i => measurable_pi_apply (g i)))).aestronglyMeasurable
  · filter_upwards with ω
    unfold raw bit
    split <;> simp

theorem centered (F : (box d r → A) → Bool) (hF : Measurable F) :
    (∫ ω, center F (density μ F) ω ∂Measure.pi (fun _ : box d r => μ)) = 0 := by
  have hi : Integrable (raw F) (Measure.pi (fun _ : box d r => μ)) := by
    apply (integrable_const (1:ℝ)).mono' (raw_meas F hF).aestronglyMeasurable
    filter_upwards with ω
    unfold raw bit
    split <;> simp
  unfold center density
  rw [integral_sub hi (integrable_const _)]
  simp

theorem count_square {K : Type} (F : (box d r → A) → Bool) (hF : Measurable F)
    (g : K → box d r → K) (B : Finset K) (φ : ℝ) :
    let ν := iid μ K
    let Y := fun x : K => fun ω : K → A => center F φ (fun j => ω (g x j))
    let total := fun ω : K → A => ((↑(∑ x ∈ B, bit (F (fun j => ω (g x j)))) : ℝ) - φ*B.card)^2
    Integrable total ν ∧
    (∫ ω, total ω ∂ν) = ∑ x ∈ B, ∑ y ∈ B, ∫ ω, Y x ω * Y y ω ∂ν := by
  intro ν Y total
  have hi (x : K) : Integrable (Y x) ν := (raw_int μ F hF (g x)).sub (integrable_const φ)
  have hm (x y : K) : Integrable (fun ω => Y x ω * Y y ω) ν := by
    refine (hi y).bdd_mul (hi x).aestronglyMeasurable ⟨1+|φ|,fun ω => ?_⟩
    unfold Y center
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    unfold raw bit
    split <;> simp
  have hrow (x : K) : Integrable (fun ω => ∑ y ∈ B, Y x ω * Y y ω) ν :=
    integrable_finset_sum B (fun y _ => hm x y)
  have he : total = fun ω => ∑ x ∈ B, ∑ y ∈ B, Y x ω * Y y ω := by
    funext ω
    rw [← sum_mul_sum]
    simp only [total, Y, center, raw, sum_sub_distrib, sum_const, nsmul_eq_mul, Int.cast_sum, sq,
      mul_comm φ]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun x _ => hrow x),?_⟩
  rw [integral_finset_sum _ (fun x _ => hrow x)]
  apply sum_congr rfl
  intro x _
  exact integral_finset_sum B (fun y _ => hm x y)


theorem torus_moments (F : (box d r → A) → Bool) (hF : Measurable F)
    (n : ℕ → ℕ) (hn : ∀ i, 4*r < n i) [∀ i : Fin d, NeZero (n i)] :
    let ν := iid μ (Torus d n)
    let V := ∏ i ∈ range d, (n i:ℝ)
    let φ := density μ F
    let D := fun ω : Torus d n → A => ∑ x, bit (F (fun j => ω (torusWindow n x j)))
    Integrable (fun ω => (D ω:ℝ)) ν ∧ Integrable (fun ω => ((D ω:ℝ)-φ*V)^2) ν ∧
    (∫ ω, (D ω:ℝ) ∂ν) = φ*V ∧
    (∫ ω, ((D ω:ℝ)-φ*V)^2 ∂ν) = V*susceptibility μ (center F φ) := by
  intro ν V φ D
  have hc : (↑(univ : Finset (Torus d n)).card : ℝ) = V := by
    simp only [card_univ,Torus,Fintype.card_pi,ZMod.card,Nat.cast_prod]
    exact Fin.prod_univ_eq_prod_range (fun i => (n i:ℝ)) d
  obtain ⟨hv,hv'⟩ := count_square μ F hF (torusWindow n) (univ : Finset (Torus d n)) φ
  rw [hc] at hv hv'
  have hraw : (fun ω => (D ω:ℝ)) = fun ω => ∑ x : Torus d n,
      raw F (fun j => ω (torusWindow n x j)) := by
    funext ω; simp [D,raw]
  refine ⟨?_,hv,?_,?_⟩
  · rw [hraw]
    exact integrable_finset_sum _ (fun x _ => raw_int μ F hF _)
  · rw [hraw, integral_finset_sum _ (fun x _ => raw_int μ F hF _)]
    have he (x : Torus d n) :
        (∫ ω, raw F (fun j => ω (torusWindow n x j)) ∂ν) = φ :=
      transfer μ _ (mod_window n hn x) _ (raw_meas F hF)
    calc
      _ = ∑ _ : Torus d n, φ := sum_congr rfl (fun x _ => he x)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc,mul_comm]
  · refine hv'.trans ?_
    have hM : Measurable (center F φ) := (raw_meas F hF).sub measurable_const
    have hrow := torus_row μ _ hM (centered μ F hF) n hn
    calc
      _ = ∑ _ : Torus d n, susceptibility μ (center F φ) :=
        sum_congr rfl (fun x _ => hrow x)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc]


/-- The block lower bound for *every* measurable binary rule on the radius-r
cube, on arbitrary iid label spaces. The torus is built from the rule. -/
theorem block_factor_lower (F : (box d r → A) → Bool) (hF : Measurable F)
    (hφ : 0 < density μ F) (hφ' : density μ F < 1) :
    let δ := alpha (density μ F) / 2^d
    δ * (1-δ) / (4*(r:ℝ)+2)^d ≤ susceptibility μ (center F (density μ F)) := by
  let φ := density μ F
  let χ := susceptibility μ (center F φ)
  obtain ⟨n,hn,hgap⟩ := adjacent_volumes φ d (fun _ => 4*r+1)
  have hn' (i) : 4*r < n i := by rcases hn i with h|h <;> omega
  letI : ∀ i : Fin d, NeZero (n i) := fun i => ⟨by have := hn' i; omega⟩
  let D := fun ω : Torus d n → A => ∑ x, bit (F (fun j => ω (torusWindow n x j)))
  obtain ⟨hi,hs,he,hv⟩ := torus_moments μ F hF n hn'
  let V := ∏ i ∈ range d, (n i:ℝ)
  let a := φ*V
  let δ := alpha φ / 2^d
  change δ * (1-δ) / (4*(r:ℝ)+2)^d ≤ χ
  have hvar := count_variance (iid μ (Torus d n)) D a hi hs he
  rw [hv] at hvar
  have hp : 0 < V := prod_pos (fun i _ => by
    exact_mod_cast (show 0 < n i by rcases hn i with h|h <;> omega))
  have hvol : V ≤ (4*(r:ℝ)+2)^d := by
    calc
      V ≤ ∏ _i ∈ range d, (4*(r:ℝ)+2) := by
        refine prod_le_prod (fun i _ => by positivity) ?_
        intro i _
        exact_mod_cast (show n i ≤ 4*r+2 by rcases hn i with h|h <;> omega)
      _ = _ := by simp
  have hlo : δ ≤ Int.fract a := by
    have h : δ ≤ |a - ↑⌊a⌋| := hgap ⌊a⌋
    rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))] at h
  have hhi : δ ≤ 1-Int.fract a := by
    have h : δ ≤ |a - ↑(⌊a⌋+1)| := hgap (⌊a⌋+1)
    rw [Int.cast_add, Int.cast_one,abs_of_nonpos (by linarith [Int.lt_floor_add_one a])] at h
    unfold Int.fract
    linarith
  have hlow : δ*(1-δ) ≤ V*χ :=
    le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]) hvar
  have hd : 0 < δ := div_pos (lt_min hφ (sub_pos.mpr hφ')) (by positivity)
  have hχ : 0 ≤ χ := nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg hd.le (by linarith)) hlow) hp
  rw [div_le_iff₀ (by positivity), mul_comm χ]
  exact hlow.trans (mul_le_mul_of_nonneg_right hvol hχ)


open Filter

/-- The observation windows in the paper, with side length n and lower corner 0. -/
def cube (d n : ℕ) : Finset (Grid d) :=
  Fintype.piFinset (fun _ => Ico (0:ℤ) (n:ℤ))

theorem cube_mem (x : Grid d) (n : ℕ) :
    x ∈ cube d n ↔ ∀ i, 0 ≤ x i ∧ x i < (n:ℤ) := by
  simp [cube, Fintype.mem_piFinset]

theorem cube_card (d n : ℕ) : (cube d n).card = n^d := by
  simp [cube,Fintype.card_piFinset,Int.card_Ico]

theorem overlap_card (n : ℕ) (h : Grid d) :
    ((cube d n).filter (fun x => x+h ∈ cube d n)).card =
      ∏ i : Fin d, (n - (h i).natAbs) := by
  let s := fun i : Fin d => Ico (max 0 (-h i)) (min (n:ℤ) (n-h i))
  have he : (cube d n).filter (fun x => x+h ∈ cube d n) = Fintype.piFinset s := by
    ext x
    simp only [mem_filter,cube_mem,Fintype.mem_piFinset,s,mem_Ico,Pi.add_apply,
      max_le_iff,lt_min_iff]
    constructor
    · rintro ⟨h1,h2⟩ i
      have := h1 i
      have := h2 i
      omega
    · intro h
      constructor <;> intro i <;> specialize h i <;> omega
  rw [he,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  dsimp [s]
  rw [Int.card_Ico]
  omega

def atSite (x : Grid d) (j : box d r) := x + j.val

theorem cube_row (F : (box d r → A) → ℝ) (hF : Measurable F)
    (h0 : (∫ ω, F ω ∂Measure.pi (fun _ : box d r => μ)) = 0)
    (B : Finset (Grid d)) (x : Grid d) :
    (∑ z ∈ B, ∫ ω, F (fun j => ω (atSite x j)) * F (fun j => ω (atSite z j))
      ∂iid μ (Grid d)) = ∑ h ∈ box d (2*r), if x+h ∈ B then cov μ F h else 0 := by
  let H := fun z : Grid d => ∫ ω, F (fun j => ω (atSite x j)) *
      F (fun j => ω (atSite z j)) ∂iid μ (Grid d)
  let s := (box d (2*r)).filter (fun h => x+h ∈ B)
  have hs : s.image (fun h => x+h) ⊆ B := by
    intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hh).2
  have hz (z : Grid d) (hb : z ∈ B) (ho : z ∉ s.image (fun h => x+h)) : H z = 0 := by
    have hd (a b : box d r) : atSite x a ≠ atSite z b := by
      intro h
      apply ho
      have he : x + (a.val - b.val) = z := by
        rw [← add_sub_assoc, sub_eq_iff_eq_add]
        exact h
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨sub_box a b,he.symm ▸ hb⟩,he⟩
    have hj : Function.Injective (atSite (r:=r) x) :=
      fun _ _ h => Subtype.ext (add_left_cancel h)
    unfold H
    rw [disjoint_integral μ _ _ hd F hF, transfer μ _ hj F hF,h0,zero_mul]
  change ∑ z ∈ B, H z = _
  rw [← sum_subset hs hz,sum_image (fun _ _ _ _ h => add_left_cancel h), ← sum_filter]
  apply sum_congr rfl
  intro h _
  have hp := pair_transfer μ F hF h (fun k => x+k) (fun _ _ _ _ h => add_left_cancel h)
  simp only [H,atSite,add_assoc] at hp ⊢
  exact hp

def count (F : (box d r → A) → Bool) (B : Finset (Grid d)) (ω : Grid d → A) : ℝ :=
  ∑ x ∈ B, raw F (fun j => ω (atSite x j))

theorem count_mean (F : (box d r → A) → Bool) (hF : Measurable F) (B : Finset (Grid d)) :
    Integrable (count F B) (iid μ (Grid d)) ∧
    (∫ ω, count F B ω ∂iid μ (Grid d)) = density μ F * B.card := by
  have hi (x : Grid d) (_ : x ∈ B) := raw_int μ F hF (atSite x)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold count
  rw [integral_finset_sum _ hi]
  have he (x : Grid d) : (∫ ω, raw F (fun j => ω (atSite x j)) ∂iid μ (Grid d)) =
      density μ F := transfer μ _ (fun _ _ h => Subtype.ext (add_left_cancel h)) _ (raw_meas F hF)
  calc
    _ = ∑ _ ∈ B, density μ F := sum_congr rfl (fun x _ => he x)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem cube_variance (F : (box d r → A) → Bool) (hF : Measurable F) (n : ℕ) :
    variance (count F (cube d n)) (iid μ (Grid d)) =
    ∑ h ∈ box d (2*r), (∏ i, ((n - (h i).natAbs : ℕ) : ℝ)) * cov μ (center F (density μ F)) h := by
  let φ := density μ F
  obtain ⟨hi,he⟩ := count_mean μ F hF (cube d n)
  rw [variance_eq_integral hi.aemeasurable, he]
  have hcount : count F (cube d n) = fun ω : Grid d → A =>
      ((∑ x ∈ cube d n, bit (F (fun j => ω (atSite x j))) : ℤ) : ℝ) := by
    funext ω
    simp only [count,raw,Int.cast_sum]
  rw [hcount,(count_square μ F hF atSite (cube d n) φ).2]
  have hM : Measurable (center F φ) := (raw_meas F hF).sub measurable_const
  have hrow := cube_row μ _ hM (centered μ F hF) (cube d n)
  simp_rw [hrow]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← sum_filter,sum_const,overlap_card,nsmul_eq_mul,Nat.cast_prod]

theorem coordinate_ratio (a : ℕ) : Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ)/n) atTop (nhds 1) := by
  have ht : Tendsto (fun n : ℕ => (a:ℝ)/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv := ht.const_sub (1:ℝ)
  rw [sub_zero] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop a,eventually_gt_atTop 0] with n hn hp
  rw [Nat.cast_sub hn,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem cube_limit (F : (box d r → A) → Bool) (hF : Measurable F) :
    Tendsto (fun n : ℕ => variance (count F (cube d n)) (iid μ (Grid d)) / (n:ℝ)^d)
      atTop (nhds (susceptibility μ (center F (density μ F)))) := by
  simp_rw [cube_variance μ F hF,Finset.sum_div]
  unfold susceptibility
  refine tendsto_finset_sum _ (fun h _ => ?_)
  have ht := tendsto_finset_prod (univ : Finset (Fin d)) (fun i _ => coordinate_ratio (h i).natAbs)
  simp only [prod_const_one] at ht
  have hh := ht.mul_const (cov μ (center F (density μ F)) h)
  rw [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

/-- Paper 1, Theorem 1, block-factor lower bound with the actual variance limit. -/
theorem block_factor_variance_limit (F : (box d r → A) → Bool) (hF : Measurable F)
    (hφ : 0 < density μ F) (hφ' : density μ F < 1) :
    let δ := alpha (density μ F) / 2^d
    ∃ χ : ℝ, Tendsto (fun n : ℕ => variance (count F (cube d n)) (iid μ (Grid d)) / (n:ℝ)^d)
      atTop (nhds χ) ∧ δ*(1-δ)/(4*(r:ℝ)+2)^d ≤ χ := by
  exact ⟨_,cube_limit μ F hF,block_factor_lower μ F hF hφ hφ'⟩

/-- An explicit factor of every prescribed density: read the label at the origin. -/
theorem bernoulli_witness (d r : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ν := (PMF.bernoulli (ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp')).toMeasure
    ∃ F : (box d r → Bool) → Bool, Measurable F ∧ density ν F = p := by
  intro ν
  let j : box d r := ⟨0, (box_mem _).mpr (fun i => by simp)⟩
  let F := fun ω : box d r → Bool => ω j
  refine ⟨F,measurable_pi_apply j,?_⟩
  let G : Bool → ℝ := fun b => (bit b : ℝ)
  have hg : Measurable G := measurable_of_finite G
  have he : G = ({true} : Set Bool).indicator (fun _ => (1:ℝ)) := by
    funext b
    cases b <;> simp [G,bit]
  calc
    density ν F = ∫ ω, raw F (fun i => ω i.val) ∂iid ν (Grid d) :=
      (transfer ν (fun i : box d r => i.val) Subtype.val_injective _ (raw_meas F (measurable_pi_apply j))).symm
    _ = ∫ b, G b ∂ν := by
      have h := integral_map (μ := iid ν (Grid d)) (measurable_pi_apply j.val).aemeasurable
        hg.aestronglyMeasurable
      rw [eval_law] at h
      exact h.symm
    _ = p := by
      rw [he,integral_indicator (measurableSet_singleton true),setIntegral_const,smul_eq_mul,mul_one]
      unfold Measure.real ν
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),PMF.bernoulli_apply]
      exact ENNReal.toReal_ofReal hp

#print axioms bernoulli_witness
#print axioms cube_mem
#print axioms cube_card
#print axioms overlap_card
#print axioms cube_row
#print axioms count_mean
#print axioms cube_variance
#print axioms coordinate_ratio
#print axioms cube_limit
#print axioms block_factor_variance_limit
#print axioms eval_law
#print axioms independent_labels
#print axioms finite_law
#print axioms transfer
#print axioms disjoint_windows
#print axioms disjoint_integral
#print axioms box_mem
#print axioms mod_inj
#print axioms sub_box
#print axioms mod_window
#print axioms transport_pair
#print axioms pair_transfer
#print axioms lift_injective
#print axioms torus_row
#print axioms raw_meas
#print axioms raw_int
#print axioms centered
#print axioms count_square
#print axioms torus_moments
#print axioms block_factor_lower
end Paper1Full.Resampling
