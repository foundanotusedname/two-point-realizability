import Pilot.Paper1Tail.QuartetSpinMoments
import Pilot.Paper1Tail.QuartetSpinCertificate
import Pilot.Paper1Boxes.Proposition

/-! Binary iid factor with the prescribed signed group correlation. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes
open Paper1.Boxes.Greedy Paper1.Boxes.Mixed
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {read : (Grid d → A) → Ω} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {move : Grid d → Ω → Ω} {r : Ω → ℕ}

theorem site_mean (hp : MeasurePreserving read (iid ν (Grid d)) μ)
    (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) :
    (∫ w, realBit (site read key sign) w ∂iid (ν.prod fair) (Grid d)) = 1/2 := by
  have h := separate_preserving hp
  have he : Measurable (fun z => output key sign z 0) :=
    (measurable_pi_apply _).comp (output_meas hk hm)
  have hi := integral_map (μ:=iid (ν.prod fair) (Grid d)) h.measurable.aemeasurable he.aestronglyMeasurable
  rw [h.map_eq] at hi
  simp only [real_site hs]
  exact hi.symm.trans (mean μ hk hm hs 0)

theorem site_kernel (hp : MeasurePreserving read (iid ν (Grid d)) μ)
    (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hr : ∀ b w, read (shift b w) = move b (read w))
    (hk' : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs' : ∀ ω b x, sign ω (b+x) = sign (move b ω) x) :
    kernel (ν.prod fair) (site read key sign) (1/2) =
      fun y => (∫ ω, signedPair key sign 0 y ω ∂μ) / 4 := by
  funext y
  have h := separate_preserving hp
  have he (x : Grid d) : Measurable (fun z => output key sign z x) :=
    (measurable_pi_apply _).comp (output_meas hk hm)
  have hi := integral_map (μ:=iid (ν.prod fair) (Grid d)) h.measurable.aemeasurable ((he 0).mul (he y)).aestronglyMeasurable
  rw [h.map_eq] at hi
  unfold kernel corr
  simp only [shifted_site hs hr hk' hs',real_site hs]
  exact (congrArg (fun a : ℝ => a - (1/2:ℝ)^2) hi.symm).trans (covariance μ hk hm hs 0 y)

theorem finitary (hp : MeasurePreserving read (iid ν (Grid d)) μ)
    (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hr : ∀ b w, read (shift b w) = move b (read w))
    (hk' : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs' : ∀ ω b x, sign ω (b+x) = sign (move b ω) x)
    (hl : ∀ᵐ a ∂iid ν (Grid d), key (read a) 0 ∈ box d (r (read a)) ∧
      ∀ a', (∀ i ∈ box d (r (read a)), a i = a' i) →
        r (read a) = r (read a') ∧ key (read a) 0 = key (read a') 0 ∧ sign (read a) 0 = sign (read a') 0)
    (hf : (Function.support (fun y => (∫ ω, signedPair key sign 0 y ω ∂μ) / 4)).Finite)
    (ht : HasSum (fun y => (∫ ω, signedPair key sign 0 y ω ∂μ) / 4) 0) :
    FinitaryCovariance (1/2) (fun y => (∫ ω, signedPair key sign 0 y ω ∂μ) / 4) :=
  finitary_of_readable hf ht (readable hp hk hm hl) (site_mean hp hk hm hs)
    (site_kernel hp hk hm hs hr hk' hs')

#print axioms site_mean
#print axioms site_kernel
#print axioms finitary
end Paper1Tail.QuartetSpin
end
