import Pilot.Paper2.DistanceRigidity

/-!
# Joint generic perturbations of periodic templates

Paper 2, lines 164–168 and 643–649.  The complement of each real polynomial
zero set is open and dense by analytic uniqueness.  Baire's theorem lets us
avoid every nonzero rational polynomial at once, with the period columns and
all motif columns belonging to the same tuple.
-/

open Filter Topology Set

namespace Paper2

/-- A real polynomial vanishing on a nonempty open set is identically zero. -/
theorem real_poly_nonzero_dense {ι : Type} [Fintype ι] {P : MvPolynomial ι ℝ}
    (hP : P ≠ 0) : Dense {x : ι → ℝ | MvPolynomial.eval x P ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  by_contra h
  have hzero : (fun y : ι → ℝ => MvPolynomial.eval y P) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    by_contra hne
    exact h ⟨y, hy, hne⟩
  have hall := (AnalyticOnNhd.eval_mvPolynomial P).eq_of_eventuallyEq
    (fun _ _ => analyticAt_const) hzero
  apply hP
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  exact congrFun hall y

/-- Simultaneous algebraic independence for every coordinate of a finite tuple. -/
theorem independent_coordinates_dense {ι : Type} [Fintype ι] :
    Dense {x : ι → ℝ | AlgebraicIndependent ℚ x} := by
  haveI : Countable (MvPolynomial ι ℚ) := by
    change Countable ((ι →₀ ℕ) →₀ ℚ)
    infer_instance
  let liftQ := MvPolynomial.map (σ := ι) (algebraMap ℚ ℝ)
  have hinj : Function.Injective liftQ :=
    MvPolynomial.map_injective (f := algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  let U : {P : MvPolynomial ι ℚ // P ≠ 0} → Set (ι → ℝ) :=
    fun P => {x | MvPolynomial.eval x (liftQ P.val) ≠ 0}
  have ho : ∀ P, IsOpen (U P) := fun P =>
    isOpen_ne_fun (MvPolynomial.continuous_eval (liftQ P.val)) continuous_const
  have hd : ∀ P, Dense (U P) := fun P => real_poly_nonzero_dense
    (fun he => P.property (hinj (he.trans (map_zero liftQ).symm)))
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro x hx
  apply algebraicIndependent_iff.mpr
  intro P hP
  by_contra hn
  apply (mem_iInter.mp hx ⟨P, hn⟩ : MvPolynomial.eval x (liftQ P) ≠ 0)
  rw [show liftQ = MvPolynomial.map (σ := ι) (algebraMap ℚ ℝ) from rfl,
    ← MvPolynomial.eval₂_eq_eval_map]
  exact hP

/-- Every nonempty open set of real matrices contains a generic matrix. -/
theorem generic_dense {d p : Type} [Fintype d] [Fintype p] :
    Dense {V : Matrix d p ℝ | generic V} := by
  let mat : (d × p → ℝ) → Matrix d p ℝ := fun x => Matrix.of fun i j => x (i, j)
  have hmat : Continuous mat := continuous_matrix fun i j => continuous_apply (i, j)
  rw [dense_iff_inter_open]
  rintro U hU ⟨V, hV⟩
  have hne : (mat ⁻¹' U).Nonempty := ⟨fun ij => V ij.1 ij.2, hV⟩
  obtain ⟨x, hx, hxU⟩ := independent_coordinates_dense.exists_mem_open (hU.preimage hmat) hne
  exact ⟨mat x, hxU, hx⟩

/-- An arbitrary joint neighborhood may encode finitely many simultaneous constraints. -/
theorem generic_in_nhds {d p : Type} [Fintype d] [Fintype p]
    {V : Matrix d p ℝ} {U : Set (Matrix d p ℝ)} (hU : U ∈ 𝓝 V) :
    ∃ W ∈ U, generic W := by
  obtain ⟨O, hoU, ho, hv⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hw, hwO⟩ := generic_dense.exists_mem_open ho ⟨V, hv⟩
  exact ⟨W, hoU hwO, hw⟩

/-- Perturb both blocks in one step and obtain an invertible period basis. -/
theorem generic_periodic_perturbation {d p : Type} [Fintype d] [Fintype p] [DecidableEq d]
    {V : Matrix d (d ⊕ p) ℝ} {U : Set (Matrix d (d ⊕ p) ℝ)} (hU : U ∈ 𝓝 V) :
    ∃ W ∈ U, generic W ∧ IsUnit (W.submatrix id Sum.inl).det := by
  obtain ⟨W, hwU, hw⟩ := generic_in_nhds hU
  exact ⟨W, hwU, hw, prefix_invertible W hw⟩

#print axioms real_poly_nonzero_dense
#print axioms independent_coordinates_dense
#print axioms generic_dense
#print axioms generic_in_nhds
#print axioms generic_periodic_perturbation

end Paper2
