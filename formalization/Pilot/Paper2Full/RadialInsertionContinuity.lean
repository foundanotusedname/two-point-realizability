import Mathlib.Analysis.SpecialFunctions.Exp
import Pilot.Paper2Full.RadialShiftInsert
import Pilot.Paper2Full.VagueLaw

/-! Fixed-site insertion in the vague topology. Every compactly supported
continuous coordinate sees one added value. Repulsive insertion rates are
exponentials of a single such coordinate for each fixed site. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.WindowGNZ
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2800000
variable {d : ℕ}

def withAtom (a : Space d) (ξ : LocalConfig d) : LocalConfig d := by
  refine ⟨ξ.val + Measure.dirac a,?_⟩
  haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
  constructor
  intro y
  obtain ⟨s,hs,hf⟩ := ξ.val.finiteAt_nhds y
  exact ⟨s,hs,by rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨hf,measure_lt_top _ _⟩⟩

theorem withAtom_coordinate (a : Space d) (ξ : LocalConfig d) (f : SignedTest d) :
    signedCoordinates (withAtom a ξ) f = signedCoordinates ξ f + f.val a := by
  haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
  have h : Integrable f.val ξ.val := f.property.1.integrable_of_hasCompactSupport f.property.2
  have h' : Integrable f.val (Measure.dirac a) := integrable_dirac
  change (∫ x, f.val x ∂(ξ.val + Measure.dirac a)) = (∫ x, f.val x ∂ξ.val) + f.val a
  rw [integral_add_measure h h',integral_dirac]

theorem withAtom_continuous (a : Space d) : Continuous (withAtom a) := by
  have he : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
  apply he.continuous_iff.mpr
  apply continuous_pi
  intro f
  change Continuous (fun ξ => signedCoordinates (withAtom a ξ) f)
  simp_rw [withAtom_coordinate]
  exact ((continuous_apply f).comp he.continuous).add continuous_const

theorem offset_support {v : Space d → ℝ} (hs : HasCompactSupport v) (a : Space d) :
    HasCompactSupport (fun y => v (a-y)) := by
  have hC : IsCompact (tsupport v) := hs
  have hf : Continuous (fun y : Space d => a-y) := continuous_const.sub continuous_id
  refine exists_compact_iff_hasCompactSupport.mp ⟨_,hC.image hf,?_⟩
  intro y hy
  by_contra hne
  exact hy ⟨a-y,subset_tsupport v (Function.mem_support.mpr hne),sub_sub_cancel a y⟩

theorem rateField_coordinate {v : Space d → ℝ} (hv : Continuous v) (hs : HasCompactSupport v)
    (hn : ∀ y, 0 ≤ v y) (a : Space d) (ξ : LocalConfig d) :
    rateField v ξ.val a = ENNReal.ofReal (Real.exp (-(∫ y, v (a-y) ∂ξ.val))) := by
  haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
  have hm : Continuous (fun y : Space d => v (a-y)) := hv.comp (continuous_const.sub continuous_id)
  have hi := hm.integrable_of_hasCompactSupport (μ:=ξ.val) (offset_support hs a)
  have hp : 0 ≤ ∫ y, v (a-y) ∂ξ.val := integral_nonneg fun y => hn _
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => hn (a-y))
  simp only [rateField,field,lintegral_zero,← he,factor,ENNReal.ofReal_ne_top,ENNReal.zero_ne_top,
    or_self,if_false,ENNReal.toReal_zero,ENNReal.toReal_ofReal hp,zero_sub]

theorem rateField_continuous {v : Space d → ℝ} (hv : Continuous v) (hs : HasCompactSupport v)
    (hn : ∀ y, 0 ≤ v y) (a : Space d) : Continuous (fun ξ : LocalConfig d => (rateField v ξ.val a).toReal) := by
  let f : SignedTest d := ⟨fun y => v (a-y),hv.comp (continuous_const.sub continuous_id),offset_support hs a⟩
  have he : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
  have hc : Continuous (fun ξ : LocalConfig d => signedCoordinates ξ f) := (continuous_apply f).comp he.continuous
  simp_rw [rateField_coordinate hv hs hn,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact Real.continuous_exp.comp hc.neg

#print axioms withAtom_coordinate
#print axioms withAtom_continuous
#print axioms offset_support
#print axioms rateField_coordinate
#print axioms rateField_continuous
end Paper2.Selection
end
