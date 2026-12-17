import Pilot.Paper1Tail.QuartetSwitchEdges
import Pilot.Paper1Tail.QuartetSwitchSimplex

/-! Independent switch minima, discrete displacement labels and uniform coins.
The rate is computed from the original first-round law on every translate. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
set_option maxHeartbeats 2100000

theorem first_meas (D : Finset (Grid d)) (i : Fin d) (h x : Grid d) :
    MeasurableSet (firstPair D i h x) :=
  (((measurable_pi_apply x).comp (nextMate_meas D 0)) (measurableSet_singleton _)).inter
    (((measurable_pi_apply (x+h)).comp (nextMate_meas D 0)) (measurableSet_singleton _))

theorem first_shift (D : Finset (Grid d)) (i : Fin d) (h x b : Grid d) :
    firstPair D i h (b+x) = shift b ⁻¹' firstPair D i h x := by
  ext ω
  simp only [firstPair, Set.mem_setOf_eq,Set.mem_preimage,add_assoc,nextMate_shift,add_right_inj]

abbrev SwitchField (d : ℕ) (H : Type) := Sample d × (Grid d → ℝ) × (Grid d → H) × (Grid d → ℝ)

abbrev indexLaw (H : Type) [Fintype H] [Nonempty H] [MeasurableSpace H] : Measure H :=
  (PMF.uniformOfFintype H).toMeasure

abbrev switchLaw (d : ℕ) (H : Type) [Fintype H] [Nonempty H] [MeasurableSpace H] :=
  (law d).prod ((iid uniformMark (Grid d)).prod ((iid (indexLaw H) (Grid d)).prod (iid uniformMark (Grid d))))

def trigger (D : Finset (Grid d)) (i : Fin d) (r : ℕ) (h : H → Grid d)
    (x : Grid d) (j : H) (t : ℝ) : Set (SwitchField d H) :=
  firstPair D i (h j) x ×ˢ start x r ×ˢ {f | f x = j} ×ˢ {f | f x ∈ Set.Ico 0 t}

omit [Fintype H] [Nonempty H] in
theorem trigger_meas (D : Finset (Grid d)) (i : Fin d) (r : ℕ) (h : H → Grid d)
    (x : Grid d) (j : H) (t : ℝ) : MeasurableSet (trigger D i r h x j t) := by
  have he : MeasurableSet {f : Grid d → H | f x = j} :=
    measurable_pi_apply x (X:=fun _ => H) (measurableSet_singleton j)
  have hf : MeasurableSet {f : Grid d → ℝ | f x ∈ Set.Ico 0 t} :=
    measurable_pi_apply x (X:=fun _ => ℝ) (measurableSet_Ico (a:=(0:ℝ)) (b:=t))
  exact (first_meas D i (h j) x).prod ((start_meas x r).prod (he.prod hf))

def weight (D : Finset (Grid d)) (i : Fin d) (r : ℕ) (h : H → Grid d) (j : H) :=
  (law d).real (firstPair D i (h j) 0) * (1/((2:ℝ)*r+1)^d) * (indexLaw H).real {j}

theorem weight_pos (D : Finset (Grid d)) (i : Fin d) (r : ℕ) (h : H → Grid d) (j : H)
    (h₀ : h j ≠ 0) (h₁ : h j ≠ unitVec i) (h₂ : h j ≠ -unitVec i) :
    0 < weight D i r h j := by
  refine mul_pos (mul_pos (first_positive D i (h j) h₀ h₁ h₂) (by positivity)) ?_
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [indexLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact PMF.mem_support_uniformOfFintype _

theorem trigger_mass (D : Finset (Grid d)) (i : Fin d) (r : ℕ) (h : H → Grid d)
    (x : Grid d) (j : H) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (switchLaw d H).real (trigger D i r h x j t) = weight D i r h j * t := by
  have hA : (law d).real (firstPair D i (h j) x) = (law d).real (firstPair D i (h j) 0) := by
    have he := first_shift D i (h j) 0 x
    rw [add_zero] at he
    rw [he,(sample_shift x).measureReal_preimage (first_meas _ _ _ _).nullMeasurableSet]
  have hu : MeasurePreserving (fun w : Grid d → ℝ => w x) (iid uniformMark (Grid d)) uniformMark :=
    ⟨measurable_pi_apply _,eval_law _ _⟩
  have hc : MeasurePreserving (fun w : Grid d → H => w x) (iid (indexLaw H) (Grid d)) (indexLaw H) :=
    ⟨measurable_pi_apply _,eval_law _ _⟩
  have hB : (iid (indexLaw H) (Grid d)).real {f | f x = j} = (indexLaw H).real {j} :=
    hc.measureReal_preimage (measurableSet_singleton _).nullMeasurableSet
  have hC : (iid uniformMark (Grid d)).real {f | f x ∈ Set.Ico 0 t} = t := by
    refine (hu.measureReal_preimage (s:=Set.Ico 0 t) measurableSet_Ico.nullMeasurableSet).trans ?_
    rw [uniformMark,measureReal_def,Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_self_of_subset_left (Set.Ico_subset_Ico_right ht.2),Real.volume_Ico,sub_zero,
      ENNReal.toReal_ofReal ht.1]
  rw [switchLaw,trigger,measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
    start_density,hA,hB,hC,weight]
  ring

theorem open_switch_law (D : Finset (Grid d)) (i : Fin d) (r : ℕ) (h : H → Grid d)
    (h₀ : ∀ j, h j ≠ 0) (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
    (p : stdSimplex ℝ (Option H)) (hp : 0 < p.val none) :
    ∃ U : Set (stdSimplex ℝ (Option H)), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
      (∀ j, 0 < q.val j) ∧ ∃ t : H → ℝ, (∀ j, t j ∈ Set.Ioo (0:ℝ) 1) ∧ ∀ x : Grid d,
        q.val none = p.val none - 4 * ∑ j, (switchLaw d H).real (trigger D i r h x j (t j)) ∧
        ∀ j, q.val (some j) = p.val (some j) + 4 * (switchLaw d H).real (trigger D i r h x j (t j)) := by
  obtain ⟨U,hU,hne,hr⟩ := switch_open p hp (weight D i r h)
    (fun j => weight_pos D i r h j (h₀ j) (h₁ j) (h₂ j))
  refine ⟨U,hU,hne,fun q hq => ?_⟩
  obtain ⟨hp',t,ht,hq₀,hq₁⟩ := hr q hq
  refine ⟨hp',t,ht,fun x => ?_⟩
  have he (j) := trigger_mass D i r h x j (Set.Ioo_subset_Icc_self (ht j))
  simp_rw [he]
  exact ⟨hq₀,fun j => (hq₁ j).trans (by ring)⟩

#print axioms first_meas
#print axioms first_shift
#print axioms SwitchField
#print axioms indexLaw
#print axioms switchLaw
#print axioms trigger
#print axioms trigger_meas
#print axioms weight
#print axioms weight_pos
#print axioms trigger_mass
#print axioms open_switch_law
end Paper1Tail.QuartetSwitch
end
