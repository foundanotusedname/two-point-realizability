import Pilot.Paper1Boxes.ArrowFlow
import Pilot.Paper1Boxes.CellRead

/-! Independent marks for arrows and maximal separated centers yield a single
factor on the lattice. The entire input law is the product of a fixed site law. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.Balance
  Paper1.Boxes.ShellGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.OldGroups
set_option maxHeartbeats 1500000
variable {d q s : ℕ} {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem iid_push {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : A → B} (hg : MeasurePreserving g μ ν) (d : ℕ) :
    MeasurePreserving (fun w => g ∘ w) (iid μ (Grid d)) (iid ν (Grid d)) := by
  exact Paper1Full.RiskSummability.iid_action μ ν (fun _ : Grid d => g) (fun _ => hg)

theorem pull {μ : Measure (Grid d → A)} {ν : Measure (Grid d → B)} {g : A → B}
    (hg : MeasurePreserving (fun w => g ∘ w) μ ν) {f : (Grid d → B) → C} (hf : Readable ν f) :
    Readable μ (fun w => f (g ∘ w)) := by
  refine ⟨fun c => hg.measurable (hf.1 c),?_⟩
  filter_upwards [hg.quasiMeasurePreserving.ae hf.2] with w hw
  obtain ⟨S,hS⟩ := hw
  exact ⟨S,fun w' h => hS (g ∘ w') (fun i hi => congrArg g (h i hi))⟩

abbrev Label := Bool × (ℕ → Bool)

def siteLaw : Measure Label := fair.prod (iid fair ℕ)

instance site_prob : IsProbabilityMeasure siteLaw := by unfold siteLaw; infer_instance

theorem arrows (d : ℕ) : MeasurePreserving (fun w => Prod.fst ∘ w)
    (iid siteLaw (Grid d)) (Arrow.law d) := by
  apply iid_push (g:=Prod.fst) (ν:=fair)
  exact ⟨measurable_fst,by rw [siteLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem tapes (d : ℕ) : MeasurePreserving (fun w => Prod.snd ∘ w)
    (iid siteLaw (Grid d)) (tapeLaw d) := by
  apply iid_push (g:=Prod.snd) (ν:=iid fair ℕ)
  exact ⟨measurable_snd,by rw [siteLaw,Measure.map_snd_prod,measure_univ,one_smul]⟩

theorem read_centers (r : ℕ) (x : Grid d) : Readable (tapeLaw d)
    (fun w => decide (centers (square d r) w x)) := by
  constructor
  · intro b
    cases b
    · have he : {w : Tape d | decide (centers (square d r) w x) = false} =
          {w : Tape d | centers (square d r) w x}ᶜ := by ext w; simp
      rw [he]
      exact (centers_meas (square d r) x).compl
    · simpa using centers_meas (square d r) x
  · filter_upwards [maximal_finitary (square_zero d r) (fun _ => square_neg)] with w hw
    obtain ⟨S,hS⟩ := hw.2.2 x
    exact ⟨S,fun w' h => by simp only [hS w' h]⟩

def rule (q s : ℕ) (u v : Grid d) (w : Grid d → Label) :=
  old (4*s) (Prod.snd ∘ w) (Arrow.flow q u v (Prod.fst ∘ w))

theorem rule_shift (q s : ℕ) (u v z : Grid d) (w : Grid d → Label) (x : Grid d) :
    rule q s u v w (z+x) = rule q s u v (fun t => w (z+t)) x := by
  have he : rollFlow z (Arrow.flow q u v (Prod.fst ∘ w)) =
      Arrow.flow q u v (Arrow.translate z (Prod.fst ∘ w)) :=
    funext fun a => funext fun b => (Arrow.flow_shift _ _ _ _ _ a b).symm
  unfold rule
  rw [old_shift,he]
  rfl

theorem rule_read [NeZero q] {u v : Grid d} (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (hne : u ≠ v) (x : Grid d) : Readable (iid siteLaw (Grid d)) (fun w => rule q s u v w x) := by
  exact read_old (W:=fun w => Prod.snd ∘ w) (F:=fun w => Arrow.flow q u v (Prod.fst ∘ w))
    (r:=4*s) (fun z => pull (tapes d) (read_centers _ z))
    (fun y z => pull (arrows d) (Arrow.flow_read q L hu hv hne y z)) x

theorem rule_full [NeZero q] (hd : 2 ≤ d) (hs : q ≤ s*s) {u v : Grid d} (L : Grid d →+ ℤ)
    (hu : L u = 1) (hv : L v = 1) (hne : u ≠ v) (ha : u ∈ square d 1) (hb : v ∈ square d 1) :
    ∀ᵐ w ∂iid siteLaw (Grid d), FullGroups q (6*(4*s)+2) (absGroup (rule q s u v w)) := by
  filter_upwards [(tapes d).quasiMeasurePreserving.ae (cells_ae hd hs),
    (arrows d).quasiMeasurePreserving.ae (Arrow.flow_ae q L hu hv hne ha hb)] with w hw hf
  exact old_full hd hs hw.1 hf

#print axioms iid_push
#print axioms pull
#print axioms Label
#print axioms siteLaw
#print axioms site_prob
#print axioms arrows
#print axioms tapes
#print axioms read_centers
#print axioms rule
#print axioms rule_shift
#print axioms rule_read
#print axioms rule_full
end Paper1.Boxes.OldGroups
end
