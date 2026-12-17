import Pilot.Paper1Tail.PlanarLocations

/-! The four chosen positions have a product law even when two or more
colors originated in the same bottom cell. -/
open MeasureTheory Finset Paper1Tail.Kernel
open scoped ENNReal Function Classical
noncomputable section
namespace Paper1Tail.Planar
variable {Q : Type}

abbrev Quad := Fin 4 → Plane

def positions4 (q : Fin 4 → Q) (z : Positions Q) : Quad := fun c => z (c,q c)

theorem positions4_meas (q : Fin 4 → Q) : Measurable (positions4 q) :=
  measurable_pi_lambda _ (fun c => measurable_pi_apply (c,q c))

variable (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))

def box4 (q : Fin 4 → Q) : Set Quad := Set.univ.pi (fun c => A (q c))

theorem box4_meas (hm : ∀ q, MeasurableSet (A q)) (q : Fin 4 → Q) : MeasurableSet (box4 A q) :=
  MeasurableSet.univ_pi (fun c => hm (q c))

theorem box4_cover (hc : ⋃ q, A q = Set.univ) : ⋃ q, box4 A q = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hex (c) : ∃ q, x c ∈ A q := Set.mem_iUnion.mp (by rw [hc]; trivial)
  choose q hq using hex
  exact Set.mem_iUnion.mpr ⟨q,fun c _ => hq c⟩

theorem box4_disjoint (hd : Pairwise (Disjoint on A)) : Pairwise (Disjoint on box4 A) := by
  intro q r he
  obtain ⟨c,hc⟩ := Function.ne_iff.mp he
  exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (hd hc)
    (hx c (Set.mem_univ c)) (hy c (Set.mem_univ c))

theorem positions4_law (q : Fin 4 → Q) :
    (∏ c, volume (A (q c))) • (locations A h).map (positions4 q) = volume.restrict (box4 A q) := by
  letI : ∀ k : Fin 4 × Q, IsProbabilityMeasure (cellLaw (A k.2)) := fun k => cell_prob (h k.2)
  let g (c : Fin 4) := (c,q c)
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  change _ = (Measure.pi (fun _ : Fin 4 => (volume : Measure Plane))).restrict (box4 A q)
  rw [box4,Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro D hD
  have he : positions4 q ⁻¹' Set.univ.pi D = Set.pi (↑(univ.image g)) (fun k => D k.1) := by
    ext z
    constructor
    · intro hz y hy
      obtain ⟨c,-,rfl⟩ := mem_image.mp hy
      exact hz c (Set.mem_univ c)
    · intro hz c _
      exact hz _ (mem_image_of_mem g (mem_univ c))
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (positions4_meas _) (MeasurableSet.univ_pi hD),he]
  unfold locations
  rw [Measure.infinitePi_pi _ (fun k _ => hD k.1),prod_image hg.injOn,← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  obtain ⟨h₀,h₁⟩ := ENNReal.toReal_pos_iff.mp (h (q c))
  change volume (A (q c)) * cellLaw (A (q c)) (D c) = _
  rw [cellLaw,Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h₀.ne' h₁.ne,one_mul]

theorem positions4_integral (q : Fin 4 → Q) {f : Quad → ℝ≥0∞} (hf : Measurable f) :
    (∏ c, volume (A (q c))) * (∫⁻ z, f (positions4 q z) ∂locations A h) = ∫⁻ x in box4 A q, f x := by
  rw [← positions4_law A h q,lintegral_smul_measure,smul_eq_mul,lintegral_map hf (positions4_meas _)]

#print axioms positions4_meas
#print axioms box4_meas
#print axioms box4_cover
#print axioms box4_disjoint
#print axioms positions4_law
#print axioms positions4_integral
end Paper1Tail.Planar
end
