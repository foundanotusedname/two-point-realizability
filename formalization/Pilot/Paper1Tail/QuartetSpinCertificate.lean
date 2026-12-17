import Pilot.Paper1Tail.QuartetSpinInput

/-! The coding certificate extends to the bit once the representative is in the read box.
Adding the sign field preserves the full distribution of the radius. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes Paper1.Boxes.Greedy
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1300000
variable {d : ℕ} {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {read : (Grid d → A) → Ω} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {r : Ω → ℕ}

def radius (read : (Grid d → A) → Ω) (r : Ω → ℕ) (w : Labels d A) := r (separate read w).1

omit [IsProbabilityMeasure μ] in
theorem radius_preserving (hp : MeasurePreserving read (iid ν (Grid d)) μ) (hr : Measurable r) :
    MeasurePreserving (radius read r) (iid (ν.prod fair) (Grid d)) (μ.map r) :=
  (show MeasurePreserving r μ (μ.map r) from ⟨hr,rfl⟩).comp (forget_coins hp)

omit [IsProbabilityMeasure μ] in
theorem radius_tail (hp : MeasurePreserving read (iid ν (Grid d)) μ) (hr : Measurable r) (n : ℕ) :
    (iid (ν.prod fair) (Grid d)).real {w | n < radius read r w} = μ.real {ω | n < r ω} :=
  (forget_coins hp).measureReal_preimage (s:={ω | n < r ω})
    (measurableSet_lt measurable_const hr).nullMeasurableSet

omit [IsProbabilityMeasure μ] in
theorem radius_tail_real (hp : MeasurePreserving read (iid ν (Grid d)) μ) (hr : Measurable r) (s : ℝ) :
    (iid (ν.prod fair) (Grid d)).real {w | s < (radius read r w : ℝ)} = μ.real {ω | s < (r ω : ℝ)} :=
  (forget_coins hp).measureReal_preimage (s:={ω | s < (r ω : ℝ)})
    (measurableSet_lt measurable_const ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hr)).nullMeasurableSet

omit [MeasurableSpace Ω] in
theorem site_certificate
    (hl : ∀ᵐ a ∂iid ν (Grid d), key (read a) 0 ∈ box d (r (read a)) ∧
      ∀ a', (∀ i ∈ box d (r (read a)), a i = a' i) →
        r (read a) = r (read a') ∧ key (read a) 0 = key (read a') 0 ∧ sign (read a) 0 = sign (read a') 0) :
    ∀ᵐ w ∂iid (ν.prod fair) (Grid d), ∀ w', (∀ i ∈ box d (radius read r w), w i = w' i) →
      radius read r w = radius read r w' ∧ site read key sign w = site read key sign w' := by
  have hf : MeasurePreserving (fun w : Labels d A => fun x => (w x).1)
      (iid (ν.prod fair) (Grid d)) (iid ν (Grid d)) :=
    forget_coins (MeasurePreserving.id (iid ν (Grid d)))
  filter_upwards [hf.quasiMeasurePreserving.ae hl] with w hw
  intro w' h
  have hh : ∀ i ∈ box d (radius read r w), (w i).1 = (w' i).1 :=
    fun i hi => congrArg Prod.fst (h i hi)
  obtain ⟨hr,hk,hs⟩ := hw.2 (fun x => (w' x).1) hh
  have hg := congrArg Prod.snd (h _ hw.1)
  refine ⟨hr,?_⟩
  change key (separate read w).1 0 = key (separate read w').1 0 at hk
  change sign (separate read w).1 0 = sign (separate read w').1 0 at hs
  change (separate read w).2 (key (separate read w).1 0) =
    (separate read w').2 (key (separate read w).1 0) at hg
  unfold site output centered
  rw [hs,hg,hk]

omit [IsProbabilityMeasure μ] in
theorem readable (hp : MeasurePreserving read (iid ν (Grid d)) μ)
    (hk : Measurable key) (hm : Measurable sign)
    (hl : ∀ᵐ a ∂iid ν (Grid d), key (read a) 0 ∈ box d (r (read a)) ∧
      ∀ a', (∀ i ∈ box d (r (read a)), a i = a' i) →
        r (read a) = r (read a') ∧ key (read a) 0 = key (read a') 0 ∧ sign (read a) 0 = sign (read a') 0) :
    Readable (iid (ν.prod fair) (Grid d)) (site read key sign) := by
  refine ⟨fun b => site_meas hp hk hm (measurableSet_singleton b),?_⟩
  filter_upwards [site_certificate hl] with w hw
  exact ⟨box d (radius read r w),fun w' h => (hw w' h).2⟩

#print axioms radius_preserving
#print axioms radius_tail
#print axioms radius_tail_real
#print axioms site_certificate
#print axioms readable
end Paper1Tail.QuartetSpin
end
