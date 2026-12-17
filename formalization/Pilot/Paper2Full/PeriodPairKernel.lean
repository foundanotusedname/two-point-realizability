import Pilot.Paper2Full.PeriodPairSum
import Pilot.Paper2Full.PeriodDoubleIntegral
import Pilot.Paper2Full.PeriodCountTest
import Pilot.Paper2Full.PeriodCountingLaw

/-! A continuous representative on the vague configuration space for every compact pair test. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 4200000
variable {d : ℕ}

theorem coordinate_integral_window (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite)
    {K : Set (Fin d → ℝ)} (hk : IsCompact K)
    {g : Space d → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (hz : ∀ x, (EuclideanSpace.equiv (Fin d) ℝ) x ∉ K → g x = 0) :
    localIntegral (coordinateConfig X hx) g =
      ∑ x ∈ (hx K hk).toFinset, g ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by
  rw [coordinate_integral _ _ hc hs]
  apply one_test_sum
  intro x hn
  exact hz ((EuclideanSpace.equiv (Fin d) ℝ).symm x) (by rwa [ContinuousLinearEquiv.apply_symm_apply])

theorem pair_continuous_representative {f : (Fin 2 → Fin d → ℝ) → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ G : LocalConfig d → ℝ, Continuous G ∧
      ∀ (X : Set (Fin d → ℝ)) (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite),
        G (coordinateConfig X hx) = observable f X := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let K := ⋃ i : Fin 2, (fun y : Fin 2 → Fin d → ℝ => y i) '' tsupport f
  have hk : IsCompact K := isCompact_iUnion fun i => hs.image (continuous_apply i)
  have he : e ⁻¹' K = e.symm '' K := by
    ext x
    constructor
    · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      exact show e (e.symm y) ∈ K by rw [e.apply_symm_apply]; exact hy
  have ha : IsCompact (e ⁻¹' K) := by rw [he]; exact hk.image e.symm.continuous
  have hw (p : Fin 2 → Fin d → ℝ) (h : f p ≠ 0) (i : Fin 2) : p i ∈ K :=
    mem_iUnion.mpr ⟨i,p,subset_tsupport _ h,rfl⟩
  let g (x y : Space d) := f ![e x,e y]
  have hcont : Continuous g.uncurry := by
    refine hc.comp (show Continuous (fun p : Space d × Space d => ![e p.1,e p.2]) from ?_)
    apply continuous_pi
    intro i
    fin_cases i
    · exact e.continuous.comp continuous_fst
    · exact e.continuous.comp continuous_snd
  have hz (x y : Space d) (h : g x y ≠ 0) : x ∈ e ⁻¹' K ∧ y ∈ e ⁻¹' K :=
    ⟨hw ![e x,e y] h 0,hw ![e x,e y] h 1⟩
  refine ⟨doubleStatistic g,continuous_doubleStatistic hcont ha hz,?_⟩
  intro X hx
  let ξ := coordinateConfig X hx
  have hg (x : Space d) : Continuous (g x) := hcont.comp (continuous_const.prodMk continuous_id)
  have hgz (x y : Space d) (hy : e y ∉ K) : g x y = 0 :=
    Classical.byContradiction fun hn => hy (hz x y hn).2
  have houter : Continuous (fun x => localIntegral ξ (g x)) :=
    continuous_joint_integral (fun _ => ξ) continuous_const g hcont ha hgz
  have ho (x : Space d) (h : e x ∉ K) : localIntegral ξ (g x) = 0 := by
    have h0 : g x = 0 := funext fun y => Classical.byContradiction fun hn => h (hz x y hn).1
    simp [h0,localIntegral]
  have hd : Continuous (fun x => g x x) := hcont.comp (continuous_id.prodMk continuous_id)
  have hd0 (x : Space d) (h : e x ∉ K) : g x x = 0 := hgz x x h
  rw [doubleStatistic,coordinate_integral_window X hx hk houter (support_of_window ha ho) ho,
    coordinate_integral_window X hx hk hd (support_of_window ha hd0) hd0,observable_two_sum X (hx K hk) f hw]
  have hi (x : Fin d → ℝ) : localIntegral ξ (g (e.symm x)) =
      ∑ y ∈ (hx K hk).toFinset, f ![x,y] := by
    rw [show ξ = coordinateConfig X hx from rfl,
      coordinate_integral_window X hx hk (hg _) (support_of_window ha (hgz _)) (hgz _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    change g (e.symm x) (e.symm y) = f ![x,y]
    simp only [g,e.apply_symm_apply]
  apply congrArg₂ (· - ·)
  · exact Finset.sum_congr rfl fun x _ => hi x
  · exact Finset.sum_congr rfl fun x _ => by change g (e.symm x) (e.symm x) = _; simp only [g,e.apply_symm_apply]

#print axioms coordinate_integral_window
#print axioms pair_continuous_representative
end Paper2.Period
