import Pilot.Paper2Full.VagueTests

/-! The vague topology is the initial topology of the signed continuous
compactly supported tests. The representative outside the locally finite
locus has no effect on any law considered below. -/
open MeasureTheory Set Filter Paper3.PoissonMarked
open scoped Topology Classical
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ}

abbrev SignedTest (d : ℕ) := {f : Space d → ℝ // Continuous f ∧ HasCompactSupport f}

def LocalConfig (d : ℕ) := {ξ : Measure (Space d) // IsLocallyFiniteMeasure ξ}

def signedCoordinates (ξ : LocalConfig d) (f : SignedTest d) : ℝ :=
  ∫ a, f.val a ∂ξ.val

instance (d : ℕ) : TopologicalSpace (LocalConfig d) :=
  TopologicalSpace.induced signedCoordinates inferInstance

def localize (ξ : Measure (Space d)) : LocalConfig d :=
  if h : IsLocallyFiniteMeasure ξ then ⟨ξ,h⟩ else ⟨0,by infer_instance⟩

theorem localize_val {ξ : Measure (Space d)} (h : IsLocallyFiniteMeasure ξ) :
    (localize ξ).val = ξ := by rw [localize,dif_pos h]

theorem vague_nonempty (d : ℕ) : ∃ ξ : LocalConfig d, signedCoordinates ξ = 0 := by
  refine ⟨⟨0,by infer_instance⟩,?_⟩
  funext f
  simp [signedCoordinates]

theorem continuous_coordinates (d : ℕ) :
    Continuous (fun ξ : LocalConfig d => coordinates ξ.val) := by
  have hc : Continuous (signedCoordinates (d:=d)) := continuous_induced_dom
  apply continuous_pi
  intro f
  let g : SignedTest d := ⟨f.val,f.property.1,f.property.2.1⟩
  have he : (fun ξ : LocalConfig d => coordinates ξ.val f) = fun ξ => signedCoordinates ξ g := by
    funext ξ
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f.property.2.2)
      f.property.1.measurable.aestronglyMeasurable).symm
  rw [he]
  exact (continuous_apply g).comp hc

theorem from_vague_laws {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Measure (Space d)} (hl : ∀ᵐ z ∂P, IsLocallyFiniteMeasure (Z z))
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] {Q : ∀ n, Measure (Ξ n)}
    {Y : ∀ n, Ξ n → Measure (Space d)}
    (hy : ∀ n, ∀ᵐ z ∂Q n, IsLocallyFiniteMeasure (Y n z))
    (hw : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ u, |F u| ≤ B) →
      Tendsto (fun n => ∫ y, F (localize (Y n y)) ∂Q n) atTop
        (𝓝 (∫ y, F (localize (Z y)) ∂P)))
    (F : (PositiveTest d → ℝ) → ℝ) (hF : Continuous F) (hb : ∃ B, ∀ u, |F u| ≤ B) :
    Tendsto (fun n => ∫ y, F (coordinates (Y n y)) ∂Q n) atTop
      (𝓝 (∫ y, F (coordinates (Z y)) ∂P)) := by
  obtain ⟨B,hB⟩ := hb
  have hh := hw (fun ξ => F (coordinates ξ.val)) (hF.comp (continuous_coordinates d))
    ⟨B,fun ξ => hB _⟩
  have he : (∫ y, F (coordinates (localize (Z y)).val) ∂P) = ∫ y, F (coordinates (Z y)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hl] with y h
    rw [localize_val h]
  rw [he] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [hy n] with y h
  rw [localize_val h]

#print axioms localize_val
#print axioms vague_nonempty
#print axioms continuous_coordinates
#print axioms from_vague_laws
end Paper2.WindowGNZ
end
