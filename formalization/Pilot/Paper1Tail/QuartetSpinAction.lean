import Pilot.Paper1Tail.QuartetSpin

/-! Equivariance and stationarity under joint translation of the partition and signs. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.Greedy
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1500000
variable {d : ℕ} {Ω : Type} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {move : Grid d → Ω → Ω}

theorem output_shift (hk : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs : ∀ ω b x, sign ω (b+x) = sign (move b ω) x) (b : Grid d) (z : Ω × Coins d) :
    output key sign (move b z.1, shift b z.2) = shift b (output key sign z) := by
  funext x
  simp only [output,centered,shift,hk,hs]

theorem signedPair_shift (hk : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs : ∀ ω b x, sign ω (b+x) = sign (move b ω) x) (b x y : Grid d) (ω : Ω) :
    signedPair key sign (b+x) (b+y) ω = signedPair key sign x y (move b ω) := by
  simp only [signedPair,hk,hs,add_right_inj]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem stationary (hp : ∀ b, MeasurePreserving (move b) μ μ)
    (hk : Measurable key) (hm : Measurable sign)
    (hk' : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs' : ∀ ω b x, sign ω (b+x) = sign (move b ω) x) (b : Grid d) :
    MeasurePreserving (shift b) ((μ.prod (coins d)).map (output key sign))
      ((μ.prod (coins d)).map (output key sign)) := by
  have hc : MeasurePreserving (shift b) (coins d) (coins d) :=
    ⟨shift_meas _,injective_law fair (fun x => b+x) (fun _ _ e => add_left_cancel e)⟩
  have ht := (hp b).prod hc
  have he : shift b ∘ output key sign = output key sign ∘ Prod.map (move b) (shift b) :=
    funext fun z => (output_shift hk' hs' b z).symm
  refine ⟨shift_meas b,?_⟩
  rw [Measure.map_map (shift_meas b) (output_meas hk hm),he,
    ← Measure.map_map (output_meas hk hm) ht.measurable,ht.map_eq]

theorem coin_example (d : ℕ) :
    ∃ (key : Unit → Grid d → Grid d) (sign : Unit → Grid d → ℝ),
      Measurable key ∧ Measurable sign ∧ (∀ ω x, sign ω x = 1 ∨ sign ω x = -1) ∧
      (∀ ω b x, key ω (b+x) = b + key ω x) ∧ (∀ ω b x, sign ω (b+x) = sign ω x) ∧
      ∀ z x, output key sign z x = if z.2 x then 1 else 0 := by
  refine ⟨fun _ x => x,fun _ _ => 1,measurable_const,measurable_const,
    fun _ _ => Or.inl rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro z x
  cases h : z.2 x <;> norm_num [output,centered,spin,h]

#print axioms output_shift
#print axioms signedPair_shift
#print axioms stationary
#print axioms coin_example
end Paper1Tail.QuartetSpin
end
