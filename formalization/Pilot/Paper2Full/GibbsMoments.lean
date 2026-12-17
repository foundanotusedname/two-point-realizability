import Pilot.Paper2Full.IntervalLaw
import Pilot.Paper2Full.BridgeLimit
import Pilot.Paper2Full.PairGauge

/-! From the actual finite-volume conditional law to every two-point moment. -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace Paper2.Lattice.Interval
variable {r : ℕ} {μ : Measure Config} [IsProbabilityMeasure μ]

def cell (x : Word (r+1)) := {ω : Config | block r 0 ω = x}

def mass (μ : Measure Config) (x : Word (r+1)) := μ.real (cell x)

theorem cell_meas (x : Word (r+1)) : MeasurableSet (cell x) :=
  measurableSet_eq_fun (block_measurable _ _) measurable_const

theorem finite_integrable {S : Type} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure Config) [IsProbabilityMeasure μ]
    (F : Config → S) (hF : Measurable F) (f : S → ℝ) : Integrable (fun ω => f (F ω)) μ := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun x => ‖f x‖) univ_nonempty
  exact (integrable_const (μ := μ) ‖f i‖).mono' ((measurable_of_finite f).comp hF).aestronglyMeasurable
    (Eventually.of_forall fun ω => hi (F ω) (mem_univ _))

omit [IsProbabilityMeasure μ] in
theorem finite_partition {S : Type} [Fintype S] (X : Config → S)
    (h : ∀ i, MeasurableSet {ω | X ω = i}) (A : Set Config) (hA : MeasurableSet A)
    (f : Config → ℝ) (hf : Integrable f μ) :
    (∑ i, ∫ ω in A ∩ {ω | X ω = i}, f ω ∂μ) = ∫ ω in A, f ω ∂μ := by
  classical
  let B := fun i => A ∩ {ω | X ω = i}
  have hb (i) : MeasurableSet (B i) := hA.inter (h i)
  calc
    _ = ∑ i, ∫ ω, (B i).indicator f ω ∂μ :=
      sum_congr rfl fun i _ => (integral_indicator (hb i)).symm
    _ = ∫ ω, ∑ i, (B i).indicator f ω ∂μ :=
      (integral_finset_sum univ (f := fun i => (B i).indicator f)
        (fun i _ => hf.indicator (hb i))).symm
    _ = ∫ ω in A, f ω ∂μ := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change (∑ i, (B i).indicator f ω) = A.indicator f ω
      rw [sum_eq_single_of_mem (X ω) (mem_univ _)]
      · simp [B,Set.indicator]
      · intro i _ hi
        have hn : ω ∉ B i := by
          intro hm
          exact hi (show X ω = i from hm.2).symm
        exact Set.indicator_of_not_mem hn _

omit [IsProbabilityMeasure μ] in
theorem boundary_sum (x : Word (r+1)) (n : ℕ) (f : Config → ℝ) (hf : Integrable f μ) :
    (∑ z, ∫ ω in boundary r 0 n x z, f ω ∂μ) = ∫ ω in cell x, f ω ∂μ :=
  finite_partition (block r ((0:ℤ)+n+(r+1:ℕ)))
    (fun _ => measurableSet_eq_fun (block_measurable _ _) measurable_const)
    (cell x) (cell_meas x) f hf

theorem mass_sum (μ : Measure Config) [IsProbabilityMeasure μ] (r : ℕ) :
    ∑ x : Word (r+1), mass μ x = 1 := by
  have h := finite_partition (block r 0) cell_meas Set.univ MeasurableSet.univ
    (fun _ => (1:ℝ)) (integrable_const (μ := μ) 1)
  simpa [mass,cell,setIntegral_const] using h

theorem cell_moment {p : Weight r} (h : DLR μ p) (hp : ∀ w b, 0 < p w b)
    (hs : ∀ w, p w false + p w true = 1) (k : ℕ) (f : Word (r+1) → ℝ) (x : Word (r+1)) :
    (∫ ω in cell x, f (block r k ω) ∂μ) = mass μ x * ((step p)^[k] f) x := by
  let a := fun (n : ℕ) (z : Word (r+1)) =>
    ((step p)^[k] (fun w => f w * ((step p)^[n+1+(r+1)] (terminal z)) w)) x /
      ((step p)^[k+(n+1+(r+1))] (terminal z)) x
  let m := fun (n : ℕ) (z : Word (r+1)) => μ.real (boundary r 0 (k+(n+1)) x z)
  have ha (z) : Tendsto (fun n => a n z) atTop (𝓝 (((step p)^[k] f) x)) := by
    have ht : Tendsto (fun n : ℕ => n+1+(r+1)) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ n+1+(r+1) by omega) tendsto_id
    exact (bridge_limit p hp hs k f x z).comp ht
  have hm (n : ℕ) : ∑ z, m n z = mass μ x := by
    simpa [m,mass,setIntegral_const] using
      boundary_sum x (k+(n+1)) (fun _ => 1) (integrable_const (μ := μ) (1:ℝ))
  have ht := moving_mixture_limit (m := m) ha (fun _ _ => measureReal_nonneg) hm
  have he (n : ℕ) : (∑ z, m n z * a n z) = ∫ ω in cell x, f (block r k ω) ∂μ := by
    rw [← boundary_sum x (k+(n+1)) _ (finite_integrable μ _ (block_measurable r k) f)]
    exact sum_congr rfl fun z _ => (conditional_probe h k n f x z).symm
  simp_rw [he] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem joint_moment {p : Weight r} (h : DLR μ p) (hp : ∀ w b, 0 < p w b)
    (hs : ∀ w, p w false + p w true = 1) (k : ℕ) (f g : Word (r+1) → ℝ) :
    (∫ ω, g (block r 0 ω) * f (block r k ω) ∂μ) =
      ∑ x : Word (r+1), mass μ x * g x * ((step p)^[k] f) x := by
  have hi := finite_integrable μ _ ((block_measurable r 0).prodMk (block_measurable r k))
    (fun y => g y.1 * f y.2)
  have he := finite_partition (block r 0) cell_meas Set.univ MeasurableSet.univ _ hi
  simp only [Set.univ_inter,setIntegral_univ] at he
  refine he.symm.trans (sum_congr rfl fun x _ => ?_)
  have hh : (∫ ω in cell x, g (block r 0 ω) * f (block r k ω) ∂μ) =
      ∫ ω in cell x, g x * f (block r k ω) ∂μ := by
    apply setIntegral_congr_fun (cell_meas x)
    intro ω hw
    dsimp only
    rw [show block r 0 ω = x from hw]
  exact hh.trans (by rw [integral_const_mul,cell_moment h hp hs]; ring)

theorem word_mean {p : Weight r} (h : DLR μ p) (hp : ∀ w b, 0 < p w b)
    (hs : ∀ w, p w false + p w true = 1) (f : Word (r+1) → ℝ) :
    (∫ ω, f (block r 0 ω) ∂μ) = ∑ x : Word (r+1), mass μ x * f x := by
  simpa using joint_moment h hp hs 0 f 1

theorem word_matching {p : Weight r} (h : DLR μ p) (hp : ∀ w b, 0 < p w b)
    (hs : ∀ w, p w false + p w true = 1) (ht : stationary μ) :
    matching Prod.fst arrive (edgeWeight (mass μ) p) := by
  intro f
  have he : (∫ ω, f (block r 0 ω) ∂μ) = ∫ ω, f (block r 1 ω) ∂μ := by
    have heq : (fun ω => f (block r 1 ω)) = (fun ω => f (block r 0 (translate 1 ω))) := by
      funext ω
      congr 1
      funext i
      unfold block translate
      congr 1
      ring
    rw [heq]
    have hm := (ht 1).map_eq
    have hi := integral_map (μ := μ) (ht 1).measurable.aemeasurable
      (f := fun ω => f (block r 0 ω)) (((measurable_of_finite f).comp (block_measurable r 0)).aestronglyMeasurable)
    rw [hm] at hi
    exact hi
  rw [word_mean h hp hs] at he
  have hj : (∫ ω, f (block r 1 ω) ∂μ) = ∑ w, mass μ w * step p f w := by
    simpa using joint_moment h hp hs 1 f 1
  rw [hj] at he
  simp only [avg,Fintype.sum_prod_type,Fintype.sum_bool,edgeWeight,Function.comp_apply,arrive]
  refine Eq.trans (b := ∑ w, mass μ w * f w) (sum_congr rfl fun w _ => ?_) ?_
  · linear_combination mass μ w * f w * hs w
  · refine he.trans (sum_congr rfl fun w _ => ?_)
    change mass μ w * (p w false * _ + p w true * _) = _
    ring

theorem word_correlation {p : Weight r} (h : DLR μ p) (hp : ∀ w b, 0 < p w b)
    (hs : ∀ w, p w false + p w true = 1) (k : ℕ) :
    (∫ ω, spin (ω 0) * spin (ω k) ∂μ) = lag (mass μ) p k := by
  have hh := joint_moment h hp hs k obs obs
  simp only [obs,block_end] at hh
  exact hh

#print axioms cell_meas
#print axioms finite_integrable
#print axioms finite_partition
#print axioms boundary_sum
#print axioms mass_sum
#print axioms cell_moment
#print axioms joint_moment
#print axioms word_mean
#print axioms word_matching
#print axioms word_correlation
end Paper2.Lattice.Interval
end
