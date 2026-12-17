import Pilot.Analysis.InsertionEnergy
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Paper2.Insertion
set_option maxHeartbeats 800000

variable {E : Type*} [MeasurableSpace E] {n : ℕ}

def particles (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance particles_prob (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (particles μ n) := by unfold particles; infer_instance

/-- A bounded change of one-particle measure costs at most the nth power of the bound. -/
theorem particles_domination (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : ℝ≥0∞) (hc : C ≠ ⊤) (hd : ν ≤ C • μ) (n : ℕ) :
    particles ν n ≤ (C^n) • particles μ n := by
  haveI : IsFiniteMeasure (C • μ) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)
  have he : particles (C • μ) n = (C^n) • particles μ n := by
    unfold particles
    apply Measure.pi_eq
    intro s _
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← he]
  have hle : (particles ν n).toOuterMeasure ≤
      OuterMeasure.pi (fun _ : Fin n => (C • μ).toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro s _
    simp only [Measure.coe_toOuterMeasure,particles,Measure.pi_pi]
    exact Finset.prod_le_prod' fun i _ => hd (s i)
  refine Measure.le_iff.mpr fun s hs => ?_
  change particles ν n s ≤ Measure.pi (fun _ : Fin n => C • μ) s
  rw [Measure.pi, toMeasure_apply _ _ hs]
  exact hle s

theorem coord_preserving (ν : Measure E) [IsProbabilityMeasure ν] (i : Fin n) :
    MeasurePreserving (fun x : Fin n → E => x i) (particles ν n) ν := by
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have he : (fun x : Fin n → E => x i) ⁻¹' s =
      Set.univ.pi (fun j : Fin n => if j = i then s else Set.univ) := by
    ext x
    simp [Set.mem_pi]
  rw [he,particles,Measure.pi_pi,Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem pair_preserving (ν : Measure E) [IsProbabilityMeasure ν] (i j : Fin n) (h : i ≠ j) :
    MeasurePreserving (fun x : Fin n → E => (x i,x j)) (particles ν n) (ν.prod ν) := by
  have hm : Measurable (fun x : Fin n → E => (x i,x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hm,?_⟩
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht)]
  have he : (fun x : Fin n → E => (x i,x j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k : Fin n => if k = i then s else if k = j then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · rintro ⟨h1,h2⟩ k
      split_ifs with hki hkj
      · simpa [hki] using h1
      · simpa [hkj] using h2
      · exact Set.mem_univ _
    · intro hx
      exact ⟨by simpa using hx i, by simpa [h.symm] using hx j⟩
  rw [he,particles,Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_eq_single j]
  · simp [h.symm]
  · intro k hk hkj
    simp [(Finset.mem_erase.mp hk).1,hkj]
  · simp [h.symm]


/-- Total insertion energy, with half of the ordered sum over distinct indices. -/
def energy (V : E × E → ℝ) (H : E → ℝ) (x : Fin n → E) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, V (x i,x j))/2 + ∑ i, H (x i)

theorem pull_expectation {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B}
    (h : MeasurePreserving f μ ν) {g : B → ℝ} (hg : Integrable g ν) :
    Integrable (fun x => g (f x)) μ ∧ (∫ x, g (f x) ∂μ) = ∫ x, g x ∂ν := by
  have hg' : Integrable g (μ.map f) := by rwa [h.map_eq]
  exact ⟨(integrable_map_measure hg'.aestronglyMeasurable h.measurable.aemeasurable).mp hg',
    (integral_map h.measurable.aemeasurable hg'.aestronglyMeasurable).symm.trans
      (by rw [h.map_eq])⟩

theorem energy_mean (ν : Measure E) [IsProbabilityMeasure ν]
    (V : E × E → ℝ) (H : E → ℝ) (hv : Integrable V (ν.prod ν)) (hh : Integrable H ν)
    (n : ℕ) :
    Integrable (energy V H) (particles ν n) ∧
    (∫ x, energy V H x ∂particles ν n) =
      (n:ℝ)*(n-1)/2 * (∫ p, V p ∂ν.prod ν) + n*(∫ p, H p ∂ν) := by
  have hs (i : Fin n) : Integrable (fun x => H (x i)) (particles ν n) :=
    (pull_expectation (coord_preserving ν i) hh).1
  have hp (i j : Fin n) (h : j ∈ Finset.univ.erase i) :
      Integrable (fun x => V (x i,x j)) (particles ν n) :=
    (pull_expectation (pair_preserving ν i j (Finset.mem_erase.mp h).1.symm) hv).1
  have hi (i : Fin n) : Integrable (fun x => ∑ j ∈ Finset.univ.erase i, V (x i,x j))
      (particles ν n) := integrable_finset_sum _ (hp i)
  have hi' := integrable_finset_sum Finset.univ (fun i _ => hi i)
  have hs' := integrable_finset_sum Finset.univ (fun i _ => hs i)
  refine ⟨(hi'.div_const 2).add hs',?_⟩
  unfold energy
  rw [integral_add (hi'.div_const 2) hs', integral_div, integral_finset_sum _ (fun i _ => hi i),
    integral_finset_sum _ (fun i _ => hs i)]
  have hP (i : Fin n) :
      (∫ x, ∑ j ∈ Finset.univ.erase i, V (x i,x j) ∂particles ν n) =
        ((n:ℝ)-1)*(∫ p, V p ∂ν.prod ν) := by
    rw [integral_finset_sum _ (hp i)]
    have hc : ((Finset.univ.erase i).card : ℝ) = (n:ℝ)-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
        Nat.cast_sub (Nat.zero_lt_of_lt i.isLt),Nat.cast_one]
    rw [← hc,← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j h =>
      (pull_expectation (pair_preserving ν i j (Finset.mem_erase.mp h).1.symm) hv).2
  have hS (i : Fin n) : (∫ x, H (x i) ∂particles ν n) = ∫ p, H p ∂ν :=
    (pull_expectation (coord_preserving ν i) hh).2
  simp only [hP,hS,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def partitionTerm (μ : Measure E) (V : E × E → ℝ) (H : E → ℝ) (z : ℝ) (n : ℕ) :=
  z^n / n.factorial * ∫ x, exp (-energy V H x) ∂particles μ n

theorem jensen_n (μ ν : Measure E) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {C z : ℝ} (hc : 0 < C) (hz : 0 < z) (hd : ν ≤ ENNReal.ofReal C • μ)
    (V : E × E → ℝ) (H : E → ℝ) (hv : Integrable V (ν.prod ν)) (hh : Integrable H ν)
    (n : ℕ) (hZ : Integrable (fun x => exp (-energy V H x)) (particles μ n)) :
    term (z/C) (∫ p, V p ∂ν.prod ν) (∫ x, H x ∂ν) n ≤ partitionTerm μ V H z n := by
  have hd' := particles_domination μ ν _ ENNReal.ofReal_ne_top hd n
  have hi' := hZ.smul_measure (show (ENNReal.ofReal C)^n ≠ ⊤ from
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  obtain ⟨hb,he⟩ := energy_mean ν V H hv hh n
  have hje := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hb.neg (hi'.mono_measure hd')
  change exp (∫ x, -energy V H x ∂particles ν n) ≤
    (∫ x, exp (-energy V H x) ∂particles ν n) at hje
  rw [integral_neg,he] at hje
  have hu := integral_mono_measure hd'
    (Filter.Eventually.of_forall fun x => (exp_pos (-energy V H x)).le) hi'
  rw [integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at hu
  have hle := hje.trans hu
  unfold partitionTerm term
  rw [show -(n:ℝ)*(n-1)/2 * (∫ p, V p ∂ν.prod ν) - n * (∫ x, H x ∂ν) =
      -((n:ℝ)*(n-1)/2 * (∫ p, V p ∂ν.prod ν) + n*(∫ x, H x ∂ν)) by ring]
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (z/C)^n / n.factorial)).trans_eq ?_
  rw [div_pow]
  field_simp
  ring

/-- Actual Lebesgue-type partition contributions under a bounded probability density.
Normalizability enforces a nonnegative pair-energy expectation for iid trial points. -/
theorem partition_energy_nonneg (μ : Measure E) [IsFiniteMeasure μ]
    (k : E → ℝ) {C z : ℝ} (hc : 0 < C) (hz : 0 < z)
    (hk : ∀ᵐ x ∂μ, k x ≤ C)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hd : ν = μ.withDensity (fun x => ENNReal.ofReal (k x)))
    (V : E × E → ℝ) (H : E → ℝ) (hv : Integrable V (ν.prod ν)) (hh : Integrable H ν)
    (hZ : ∀ n, Integrable (fun x => exp (-energy V H x)) (particles μ n))
    (hs : Summable (partitionTerm μ V H z)) : 0 ≤ ∫ p, V p ∂ν.prod ν := by
  have hν : ν ≤ ENNReal.ofReal C • μ := by
    rw [hd, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [hk] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  by_contra! he
  exact no_normalization (div_pos hz hc) he _
    (fun n => jensen_n μ ν hc hz hν V H hv hh n (hZ n)) hs

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]

/-- A reduced Campbell measure with an insertion density gives weighted moments. -/
theorem insertion_integral (P Γ : Measure Ω) (L : Ω → ℝ) (hL : Measurable L)
    (hp : ∀ x, 0 ≤ L x) (hΓ : Γ = P.withDensity (fun x => ENNReal.ofReal (L x)))
    (F : Ω → ℝ) (hi : Integrable F Γ) :
    Integrable (fun x => L x * F x) P ∧
      (∫ x, L x * F x ∂P) = ∫ x, F x ∂Γ := by
  have ht : ∀ᵐ x ∂P, ENNReal.ofReal (L x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hΓ,integrable_withDensity_iff_integrable_smul' hL.ennreal_ofReal ht] at hi
  rw [hΓ,integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal ht]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] at hi ⊢
  exact ⟨hi,True.intro⟩

/-- Linear statistic of a configuration of relative displacements. -/
def stat (η : Ω → Measure D) (f : D → ℝ) (ω : Ω) := ∫ y, f y ∂η ω

/-- Target excess correlations are specified by the law of displacement of two
independent trial points. The reduced Campbell insertion identity and first and
second moment measures force a strictly negative trial pair energy. -/
theorem energy_from_insertion (P Γ : Measure Ω) [IsProbabilityMeasure P] [IsFiniteMeasure Γ]
    (η : Ω → Measure D) (m : Measure D)
    (ν : Measure E) [IsProbabilityMeasure ν] (δ : E × E → D) (v : D → ℝ)
    {ρ α z : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hz : 0 < z)
    (hc : Γ.real Set.univ = ρ)
    (hfirst : ∀ f : D → ℝ, Integrable f m →
       Integrable (stat η f) P ∧ (∫ ω, stat η f ω ∂P) = ρ * ∫ x, f x ∂m)
    (hsecond : ∀ f : D → ℝ, Integrable f m → Integrable (f ∘ δ) (ν.prod ν) →
       Integrable (stat η f) Γ ∧ (∫ ω, stat η f ω ∂Γ) =
         ρ^2 * ((∫ x, f x ∂m) + α * (∫ p, (f ∘ δ) p ∂ν.prod ν)))
    (hins : Γ = P.withDensity (fun ω => ENNReal.ofReal (z * exp (-stat η v ω))))
    (hv : Integrable v m) (hv' : Integrable (v ∘ δ) (ν.prod ν))
    (hm : Measurable (stat η v))
    (B : Set D) (hb : MeasurableSet B) (hb' : m B ≠ ⊤)
    (hs : ∀ᵐ p ∂ν.prod ν, δ p ∈ B) :
    (∫ p, (v ∘ δ) p ∂ν.prod ν) < 0 := by
  let L := fun ω => z * exp (-stat η v ω)
  have hl : Measurable L := by unfold L; fun_prop
  have hp (ω : Ω) : 0 ≤ L ω := by unfold L; positivity
  have hgnz := insertion_integral P Γ L hl hp hins
  obtain ⟨hi,hmean⟩ := hgnz (fun _ => 1) (integrable_const _)
  simp only [mul_one, integral_const,smul_eq_mul,hc] at hi hmean
  let w := B.indicator (fun _ => (1:ℝ))
  have hw : Integrable w m := (integrable_indicator_iff hb).mpr
    (integrableOn_const.mpr (Or.inr hb'.lt_top))
  have hw' : w ∘ δ =ᵐ[ν.prod ν] (fun _ => (1:ℝ)) := by
    filter_upwards [hs] with p h
    exact Set.indicator_of_mem h (fun _ => (1:ℝ))
  obtain ⟨hsw,hΓw⟩ := hsecond w hw ((integrable_const _).congr hw'.symm)
  obtain ⟨hsv,hΓv⟩ := hsecond v hv hv'
  obtain ⟨_,hwL⟩ := hgnz (stat η w) hsw
  obtain ⟨hLH,hvL⟩ := hgnz (stat η v) hsv
  have hw2 : 0 < (∫ p, (w ∘ δ) p ∂ν.prod ν) := by rw [integral_congr_ae hw']; simp
  exact negative_energy hρ hα hz hw2 (Filter.Eventually.of_forall fun _ => rfl) hi
    (hfirst v hv).1 hLH hmean (hfirst w hw).2 (hfirst v hv).2
    (hwL.trans hΓw) (hvL.trans hΓv)

/-- No normalized finite-volume pair specification can satisfy the insertion law
with this excess displacement measure. Here H is the exterior energy in one box. -/
theorem no_pair_specification (P Γ : Measure Ω) [IsProbabilityMeasure P] [IsFiniteMeasure Γ]
    (η : Ω → Measure D) (m : Measure D) (μ : Measure E) [IsFiniteMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (δ : E × E → D) (v : D → ℝ)
    {ρ α z : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hz : 0 < z)
    (hc : Γ.real Set.univ = ρ)
    (hfirst : ∀ f : D → ℝ, Integrable f m →
       Integrable (stat η f) P ∧ (∫ ω, stat η f ω ∂P) = ρ * ∫ x, f x ∂m)
    (hsecond : ∀ f : D → ℝ, Integrable f m → Integrable (f ∘ δ) (ν.prod ν) →
       Integrable (stat η f) Γ ∧ (∫ ω, stat η f ω ∂Γ) =
         ρ^2 * ((∫ x, f x ∂m) + α * (∫ p, (f ∘ δ) p ∂ν.prod ν)))
    (hins : Γ = P.withDensity (fun ω => ENNReal.ofReal (z * exp (-stat η v ω))))
    (hv : Integrable v m) (hv' : Integrable (v ∘ δ) (ν.prod ν))
    (hm : Measurable (stat η v))
    (B : Set D) (hb : MeasurableSet B) (hb' : m B ≠ ⊤)
    (hs : ∀ᵐ p ∂ν.prod ν, δ p ∈ B)
    (k : E → ℝ) {C : ℝ} (hC : 0 < C) (hk : ∀ᵐ x ∂μ, k x ≤ C)
    (hd : ν = μ.withDensity (fun x => ENNReal.ofReal (k x)))
    (H : E → ℝ) (hh : Integrable H ν)
    (hZ : ∀ n, Integrable (fun x => exp (-energy (v ∘ δ) H x)) (particles μ n)) :
    ¬ Summable (partitionTerm μ (v ∘ δ) H z) := by
  intro hz'
  have he := energy_from_insertion P Γ η m ν δ v hρ hα hz hc hfirst hsecond hins
    hv hv' hm B hb hb' hs
  exact (not_le.mpr he) (partition_energy_nonneg μ k hC hz hk ν hd (v ∘ δ) H hv' hh hZ hz')

#print axioms particles_domination
#print axioms coord_preserving
#print axioms pair_preserving
#print axioms pull_expectation
#print axioms energy_mean
#print axioms jensen_n
#print axioms partition_energy_nonneg
#print axioms insertion_integral
#print axioms energy_from_insertion
#print axioms no_pair_specification
end Paper2.Insertion
