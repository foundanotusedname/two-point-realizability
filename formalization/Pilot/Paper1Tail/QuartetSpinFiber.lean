import Pilot.Paper1Tail.QuartetSpinDifference
import Pilot.Paper1Tail.QuartetMass

/-! Sum the negative cross differences of one quartet over its middle
location. The two orientations are counted separately. -/
open Paper1Full.Resampling Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {A L : ℝ} {e h z : Grid d}

theorem option_sum {X : Type} {f : Option X → ℝ} {a : ℝ}
    (hs : HasSum (fun x => f (some x)) a) : HasSum f (f none + a) := by
  classical
  let g : Option X → ℝ := fun x => if x = none then 0 else f x
  have hg : HasSum g a := by
    have hi : Function.Injective (@some X) := fun _ _ h => Option.some.inj h
    apply (hi.hasSum_iff _).mp
    · simpa only [Function.comp_def,g,reduceCtorEq,if_false] using hs
    · rintro (_|x) h
      · simp [g]
      · exact (h ⟨x,rfl⟩).elim
  apply ((hasSum_ite_eq (none : Option X) (f none)).add hg).congr_fun
  rintro (_|x) <;> simp [g]

theorem sum_atom (w p : Grid d → ℝ) (r : Grid d → Grid d) (z a : Grid d)
    (hr : ∀ y, r y = z ↔ y = a) (hw : w a = p z) :
    HasSum (fun y => w y * atom (r y) z) (p z) := by
  have h := hasSum_single (f:=fun y => w y * atom (r y) z) a (by
    intro y hy
    change w y * atom (r y) z = 0
    rw [atom,if_neg (mt (hr y).mp hy),mul_zero])
  simpa only [atom,if_pos ((hr a).mpr rfl),mul_one,hw] using h

theorem sum_both (w : Grid d → ℝ) (r s : Grid d → Grid d) (z : Grid d)
    (hr : ∀ y t, r y = t ↔ y = s t) :
    HasSum (fun y => w y * both (r y) z) (w (s z) + w (s (-z))) := by
  have hp := sum_atom w (fun t => w (s t)) r z (s z) (fun y => hr y z) rfl
  have hn := sum_atom w (fun t => w (s (-t))) (fun y => -r y) z (s (-z))
    (fun y => (neg_eq_iff_eq_neg).trans (hr y (-z))) rfl
  exact (hp.add hn).congr_fun fun y => by rw [both,mul_add]

def crossWeight (e h u z : Grid d) : ℝ :=
  both h z + both e z - both u z - both (u+e) z - both (h-u) z - both (h-u-e) z

def incomingPair (A L : ℝ) (e h z : Grid d) : ℝ :=
  2 * (weight A L e h z + weight A L e h (z-e))

theorem weight_row (A L : ℝ) (he : ‖e‖ ≤ 1) (h : Grid d) : Summable (weight A L e h) :=
  summable_of_ne_finset_zero (s:=mesh 0 (‖h‖+1))
    (fun _ hy => Classical.byContradiction fun hn => hy (support_mesh he hn))

theorem cross_sum (A L : ℝ) (he : ‖e‖ ≤ 1) (h z : Grid d) :
    HasSum (fun u => weight A L e h u * crossWeight e h u z)
      (outgoing A L e h * (both h z + both e z) - incomingPair A L e h z -
        incomingPair A L e h (-z)) := by
  let w := weight A L e h
  have ha := sum_both w id id z (fun _ _ => Iff.rfl)
  have hb := sum_both w (fun y => y+e) (fun t => t-e) z (fun y t => eq_sub_iff_add_eq.symm)
  have hc := sum_both w (fun y => h-y) (fun t => h-t) z (fun y t => by rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm])
  have hd := sum_both w (fun y => h-y-e) (fun t => h-e-t) z (fun y t => by
    change h-y-e = t ↔ y = h-e-t
    rw [show h-y-e = h-e-y by abel]; rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm])
  have hw (t : Grid d) : w (h-t) = w (t-e) := by
    rw [show h-t = h-e-(t-e) by abel]
    exact weight_symm _ _ _ _ _
  have hv (t : Grid d) : w (h-e-t) = w t := weight_symm _ _ _ _ _
  have h₀ : HasSum w (outgoing A L e h) := (weight_row A L he h).hasSum
  have hh := ((((h₀.mul_right (both h z + both e z)).sub ha).sub hb).sub hc).sub hd
  simp only [id_eq,hw,hv] at hh
  unfold incomingPair
  convert hh.congr_fun (g:=fun u => weight A L e h u * crossWeight e h u z)
    (fun u => by dsimp [w,crossWeight]; ring) using 1
  dsimp [w]
  ring

#print axioms option_sum
#print axioms sum_atom
#print axioms sum_both
#print axioms weight_row
#print axioms cross_sum
end Paper1Tail.QuartetSpin
end
