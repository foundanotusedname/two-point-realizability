import Pilot.Paper1Phase.RankPhaseLift
import Pilot.Paper1Closure.Reverse

/-! Replication preserves finite support and zero total covariance. The
pushforward of the entire lattice under a fixed phase has fibres of size m. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Finset
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ}

def liftedSupport (i : Fin d) (a : Fin m) (A : Finset (Grid d)) :=
  (A ×ˢ univ).map (splitGrid i a).symm.toEmbedding

theorem fixed_lift_support (i : Fin d) (a : Fin m) {A : Finset (Grid d)}
    (hs : ∀ x, x ∉ A → D x = 0) (x : Grid d) (hx : x ∉ liftedSupport i a A) :
    D (coarse i a x) = 0 := by
  apply hs
  intro he
  apply hx
  exact mem_map.mpr ⟨splitGrid i a x,mem_product.mpr ⟨he,mem_univ _⟩,(splitGrid i a).symm_apply_apply x⟩

theorem fixed_lift_zero (i : Fin d) (a : Fin m) {A : Finset (Grid d)}
    (hs : ∀ x, x ∉ A → D x = 0) (hz : (∑' x, D x) = 0) :
    HasSum (fun x => D (coarse i a x)) 0 := by
  have he : (∑ x ∈ liftedSupport i a A, D (coarse i a x)) = 0 := by
    unfold liftedSupport
    rw [sum_map,Finset.sum_product]
    have hh (p : Grid d × Fin m) : coarse i a ((splitGrid i a).symm.toEmbedding p) = p.1 :=
      congrArg Prod.fst ((splitGrid i a).apply_symm_apply p)
    simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
      ← tsum_eq_sum hs,hz,mul_zero]
  exact he ▸ hasSum_sum_of_ne_finset_zero (fixed_lift_support i a hs)

theorem lift_mass (i : Fin d) (m : ℕ) (hs : (Function.support D).Finite)
    (hz : (∑' x, D x) = 0) : (Function.support (liftKernel i m D)).Finite ∧
      HasSum (liftKernel i m D) 0 := by
  have ho (x) (hx : x ∉ hs.toFinset) : D x = 0 := by
    by_contra he; exact hx (hs.mem_toFinset.mpr he)
  constructor
  · apply (univ.biUnion (fun a : Fin m => liftedSupport i a hs.toFinset)).finite_toSet.subset
    intro x hx
    by_contra h
    apply hx
    unfold liftKernel
    rw [sum_eq_zero (fun a ha => fixed_lift_support i a ho x
      (fun hw => h (mem_biUnion.mpr ⟨a,ha,hw⟩))),mul_zero]
  · have h := hasSum_sum (s:=univ) (fun a (_ : a ∈ (univ : Finset (Fin m))) => fixed_lift_zero i a ho hz)
    simpa only [liftKernel,sum_const_zero,mul_zero] using h.mul_left ((m:ℝ)⁻¹)

theorem lift_hyperuniform (i : Fin d) (hm : 0 < m) (hD : FinitaryCovariance φ D) :
    (Function.support (liftKernel i m D)).Finite ∧ Hyperuniform φ (liftKernel i m D) := by
  obtain ⟨hs,hz⟩ := lift_mass i m hD.1 hD.2.2.1
  obtain ⟨μ,hμ⟩ := (finitary_hyperuniform hD).2.2
  exact ⟨hs,hz.summable,hz.tsum_eq,_,lift_binary i hm hμ⟩

#print axioms fixed_lift_support
#print axioms fixed_lift_zero
#print axioms lift_mass
#print axioms lift_hyperuniform
end Paper1.RankPhase
end
