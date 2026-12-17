import Pilot.Paper1Tail.PlanarFillGraph
import Pilot.Paper1Tail.PlanarAveragedCounts

/-! A product probability space for both the table choices and the
fresh rounding marks. The counts are jointly measurable functions of
the two fields, and their mixed moment uses the actual choice table. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Phase.FluxReal
open Paper1Tail.Planar (Layered budget stage load noise variance touch charge)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2400000
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I J : Type} {d : ℕ} (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → J → I → ℝ) (b : I → ℝ) (A : Grid d → Finset I)
  (z : J) (T : I → Finset J) (w : I → J → ℝ) (Λ : ℝ)
  {φ : ℝ} {D n m : ℕ}

abbrev CountMarks (I : Type) := (I → ℝ) × (I → ℝ)
abbrev countLaw (I : Type) := (iid uniform I).prod (iid uniform I)

def picked (u : I → ℝ) (i : I) := β i (Planar.select z T w u i)

def mixedCount (u : CountMarks I) :=
  totalAt k L P (picked β z T w u.1) b (variance Λ T w) A u.2

variable [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
local notation "M" => mixedCount k L P β b A z T w Λ
local notation "V" => variance Λ T w
local notation "W" => picked β z T w

theorem mixed_meas (a : Grid d) : Measurable (fun u => M u a) := by
  have hu (i : I) : Measurable (fun u : CountMarks I => u.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hw (i j : I) : Measurable (fun u : CountMarks I => W u.1 i j) :=
    (measurable_of_countable (fun p => β i p j)).comp ((Planar.select_meas z T w i).comp measurable_fst)
  have h (r : ℕ) (i : I) : Measurable (fun u : CountMarks I => stage k P (W u.1) b V u.2 r i) := by
    induction r generalizing i with
    | zero =>
      simp only [stage]
      exact Planar.error_meas k measurable_const measurable_const (hu i)
    | succ r ih =>
      simp only [stage]
      exact Planar.error_meas k (measurable_const.sub (Finset.measurable_sum (P i)
        (fun j _ => (hw j i).mul (ih j)))) measurable_const (hu i)
  unfold mixedCount totalAt Planar.count load noise
  exact Finset.measurable_sum (A a) fun i _ => (measurable_const.sub
    (Finset.measurable_sum (P i) fun j _ => (hw j i).mul (h (L j) j))).add (h (L i) i)

variable [DecidableEq I]

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] in
theorem mixed_valid (h : Layered L P) (hz : ∀ i, 0 < ∑ p ∈ T i, w i p)
    (a : Grid d) (ha : (A a).card = 4) (hb : ∀ i ∈ A a, b i = φ*n/4)
    (hd : ∀ i ∈ A a, (P i).card ≤ D)
    (hβ : ∀ i ∈ A a, ∀ j ∈ P i, ∀ p ∈ T j, 0 < w j p → |β j p i| ≤ 1)
    (hn : budget k D+1 < min φ (1-φ)*n) :
    ∀ᵐ u ∂countLaw I, Feasible n (M u a) ∧ |M u a - φ*n| ≤ budget k D := by
  have hp : MeasurePreserving Prod.fst (countLaw I) (iid uniform I) :=
    ⟨measurable_fst,by rw [countLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩
  have sel : ∀ᵐ u ∂iid uniform I, ∀ j ∈ (A a).biUnion P,
      Planar.select z T w u j ∈ T j ∧ 0 < w j (Planar.select z T w u j) :=
    (ae_ball_iff ((A a).biUnion P).countable_toSet).mpr (fun j _ => Planar.select_mem z T w j (hz j))
  filter_upwards [hp.quasiMeasurePreserving.ae sel] with u hs
  have hW (i) (hi : i ∈ A a) (j) (hj : j ∈ P i) : |W u.1 j i| ≤ 1 := by
    have H := hs j (mem_biUnion.mpr ⟨i,hi,hj⟩)
    exact hβ i hi j hj _ H.1 H.2
  exact ⟨total_feasible k L P (W u.1) b V A h a ha hb hd hW hn u.2,
    Planar.count_bound k L P (W u.1) b V _ ha hb hd hW u.2⟩

def tableForm (P : I → Finset I) (β : I → J → I → ℝ) (A : Grid d → Finset I)
    (T : I → Finset J) (w : I → J → ℝ) (Λ : ℝ) (a c : Grid d) :=
  ∑ i ∈ touch P (A a) ∪ touch P (A c), ∑ p ∈ T i,
    Λ * w i p * (charge P β (A a) i p * charge P β (A c) i p)

theorem mixed_mean (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
    (a : Grid d) (ha : (A a).card = 4) (hb : ∀ i ∈ A a, b i = φ*n/4)
    (hf : ∀ᵐ u ∂countLaw I, Feasible n (M u a)) :
    (∫ u, M u a - φ*n ∂countLaw I) = 0 := by
  have hi : Integrable (fun u => M u a - φ*n) (countLaw I) :=
    (count_int (mixed_meas k L P β b A z T w Λ a) hf).sub (integrable_const _)
  rw [integral_prod _ hi]
  exact integral_eq_zero_of_ae (ae_of_all _ fun u => graph_mean k L P (W u) b V A h hk hv a ha hb)

theorem mixed_cross (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
    (hz : ∀ i, 0 < ∑ p ∈ T i, w i p) (hw : ∀ i, ∀ p ∈ T i, 0 ≤ w i p)
    (a c : Grid d) (ha : (A a).card = 4) (hb : ∀ i ∈ A a, b i = φ*n/4)
    (hc : (A c).card = 4) (hg : ∀ i ∈ A c, b i = φ*m/4)
    (hf : ∀ᵐ u ∂countLaw I, |M u a - φ*n| ≤ budget k D)
    (ht : ∀ᵐ u ∂countLaw I, |M u c - φ*m| ≤ budget k D) :
    (∫ u, (M u a - φ*n)*(M u c - φ*m) ∂countLaw I) = tableForm P β A T w Λ a c := by
  have hi : Integrable (fun u => (M u a - φ*n)*(M u c - φ*m)) (countLaw I) := by
    have hm := mixed_meas k L P β b A z T w Λ
    apply (integrable_const (budget k D * budget k D)).mono'
      (((hm a).sub measurable_const).mul ((hm c).sub measurable_const)).aestronglyMeasurable
    filter_upwards [hf,ht] with u hu hv'
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hu hv' (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [integral_prod _ hi,← sum_base b A a ha hb,← sum_base b A c hc hg]
  exact Planar.averaged_counts P β k L b z T w Λ h hk hv hz hw _ _ _ subset_union_left subset_union_right

#print axioms mixed_meas
#print axioms mixed_valid
#print axioms mixed_mean
#print axioms mixed_cross
end Paper1Tail.PlanarFill
end
