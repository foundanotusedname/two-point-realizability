import Pilot.Paper1Tail.QuartetIsolation

/-! Exact thinning on a separate iid field of uniform labels. The
threshold at a start is deterministic, including the null event case. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Request
variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem product_mass (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (E : Set X) (F : Set Y) :
    (μ.prod ν).real (E ×ˢ F) = μ.real E * ν.real F := by
  simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]

def thin (μ : Measure X) (x : I) (E : Set X) (u : ℝ) : Set (X × (I → ℝ)) :=
  E ×ˢ atSite x (Set.Ico 0 (u / μ.real E))

theorem thin_meas (μ : Measure X) (x : I) {E : Set X} (hE : MeasurableSet E) (u : ℝ) :
    MeasurableSet (thin μ x E u) := hE.prod ((measurable_pi_apply x) measurableSet_Ico)

theorem thin_prob (μ : Measure X) [IsProbabilityMeasure μ] (x : I) {E : Set X}
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ μ.real E) :
    (μ.prod (iid uniformMark I)).real (thin μ x E u) = u := by
  rw [thin,product_mass,site_prob x measurableSet_Ico]
  rcases eq_or_lt_of_le (show 0 ≤ μ.real E from measureReal_nonneg) with he|he
  · rw [← he,zero_mul]
    exact le_antisymm hu (hb.trans_eq he.symm)
  have hl := div_nonneg hu he.le
  have hh := (div_le_one he).mpr hb
  have h : uniformMark.real (Set.Ico 0 (u / μ.real E)) = u / μ.real E := by
    simpa only [zero_add] using interval_prob (a:=0) hl
      (Set.Ico_subset_Ico le_rfl (by simpa only [zero_add] using hh))
  rw [h,mul_div_cancel₀ _ he.ne']

theorem thin_mono {μ : Measure X} {x : I} {E : Set X} {u : ℝ} {ω : X × (I → ℝ)}
    (hw : ω ∈ thin μ x E u) : ω.1 ∈ E ∧ 0 < u := by
  have ht : 0 < u / μ.real E := lt_of_le_of_lt hw.2.1 hw.2.2
  exact ⟨hw.1,lt_of_not_ge fun hn => (not_le.mpr ht) (div_nonpos_of_nonpos_of_nonneg hn measureReal_nonneg)⟩

#print axioms product_mass
#print axioms thin_meas
#print axioms thin_prob
#print axioms thin_mono
end Paper1Tail.Request
end
