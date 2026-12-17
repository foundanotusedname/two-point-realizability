import Pilot.Paper1Boxes.Rooted
import Pilot.Paper1Full.AnchorDensity
import Pilot.Paper1Full.RiskSummability

/-! Paper 1, lines 1176–1183. On an iid field of atomless real marks,
each site selects the minimum in a centered window and proposes its box
in the grid based at that site. A box is accepted by unanimous choice.
All deterministic identities include ties, resolved by relative indices. -/
open MeasureTheory Finset Filter Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability
noncomputable section
namespace Paper1.Boxes.CoreLabels
set_option maxHeartbeats 1000000
variable {d n a : ℕ}

abbrev Marks (d : ℕ) := Grid d → ℝ
abbrev Tag (d n : ℕ) := Option (Unit × Site d n)
abbrev coord (i : Site d n) : Grid d := coreSites d n () i

def pick (a : ℕ) (x : Grid d) (ω : Marks d) : Grid d :=
  anchor (l:=2*a+1) (by omega) (x + fun _ => (a:ℤ)) ω

theorem pick_meas (a : ℕ) (x : Grid d) : Measurable (pick a x) :=
  anchor_meas _ _

theorem pick_shift (a : ℕ) (x z : Grid d) (ω : Marks d) :
    pick a (z+x) ω = z + pick a x (shift z ω) := by
  unfold pick
  rw [add_assoc,anchor_shift]

theorem pick_mem (a : ℕ) (x : Grid d) (ω : Marks d) : pick a x ω - x ∈ box d a := by
  have h := displacement_mem (l:=2*a+1) (by omega) (x + fun _ => (a:ℤ)) ω
  rw [cube_mem] at h
  rw [box_mem]
  intro i
  specialize h i
  change 0 ≤ x i + (a:ℤ) - pick a x ω i ∧ x i + (a:ℤ) - pick a x ω i < ((2*a+1:ℕ):ℤ) at h
  simp only [Pi.sub_apply]
  omega

theorem pick_min (x y : Grid d) (hy : y-x ∈ box d a) (ω : Marks d) :
    ω (pick a x ω) ≤ ω y := by
  apply anchor_min
  rw [cube_mem]
  intro i
  have ht := (box_mem _).mp hy i
  simp only [Pi.sub_apply,Pi.add_apply] at ht ⊢
  omega

theorem pick_local (x : Grid d) (ω ω' : Marks d)
    (h : ∀ y, y-x ∈ box d a → ω y = ω' y) : pick a x ω = pick a x ω' := by
  apply anchor_local
  intro u hu
  apply h
  rw [box_mem]
  intro i
  have ht := (cube_mem _ _).mp hu i
  simp only [Pi.sub_apply,Pi.add_apply]
  omega

def pos (hn : 0 < n) (x : Grid d) : Site d n := fun i =>
  ⟨(x i % (n:ℤ)).toNat,by have := Int.emod_lt_of_pos (x i) (by omega : 0 < (n:ℤ)); omega⟩

theorem coord_pos (hn : 0 < n) (x : Grid d) (k : Fin d) :
    coord (pos hn x) k = x k % (n:ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (n:ℤ) ≠ 0))

theorem coord_inj : Function.Injective (coord (d:=d) (n:=n)) := by
  intro i j h
  funext k
  apply Fin.ext
  exact Int.ofNat_injective (congrFun h k)

theorem pos_move (hn : 0 < n) {x : Grid d} {i : Site d n} (h : pos hn x = i) (j : Site d n) :
    pos hn (x + (coord j - coord i)) = j := by
  apply coord_inj
  funext k
  have ht := coord_pos hn x k
  rw [h] at ht
  rw [coord_pos,Pi.add_apply,← Int.emod_add_emod,← ht,Pi.sub_apply,add_sub_cancel]
  exact Int.emod_eq_of_lt (Int.ofNat_nonneg _) (by change ((j k).val:ℤ) < n; omega)

theorem delta_mem (i j : Site d n) : coord j - coord i ∈ box d n := by
  rw [box_mem]
  intro k
  change -(n:ℤ) ≤ ((j k).val:ℤ) - (i k).val ∧ ((j k).val:ℤ) - (i k).val ≤ n
  omega

def proposal (a : ℕ) (hn : 0 < n) (ω : Marks d) := pos hn (-pick a 0 ω)

def agrees (a : ℕ) (i : Site d n) (ω : Marks d) :=
  ∀ j : Site d n, pick a (coord j - coord i) ω = pick a 0 ω

def label (a : ℕ) (hn : 0 < n) (ω : Marks d) : Tag d n := by
  classical
  exact if agrees a (proposal a hn ω) ω then some ((),proposal a hn ω) else none

theorem label_eq (a : ℕ) (hn : 0 < n) (i : Site d n) (ω : Marks d) :
    label a hn ω = some ((),i) ↔ proposal a hn ω = i ∧ agrees a i ω := by
  classical
  unfold label
  by_cases h : proposal a hn ω = i
  · simp [h]
  · simp [h]

theorem tag_meas (a : ℕ) (hn : 0 < n) (w : Unit) (i : Site d n) :
    MeasurableSet {ω : Marks d | label a hn ω = some (w,i)} := by
  cases w
  simp_rw [label_eq]
  have hm : Measurable (proposal (d:=d) a hn) :=
    (measurable_of_countable (pos hn)).comp (pick_meas a 0).neg
  apply MeasurableSet.inter (hm (measurableSet_singleton i))
  change MeasurableSet {ω : Marks d | ∀ j : Site d n, pick a (coord j - coord i) ω = pick a 0 ω}
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_eq_fun (pick_meas _ _) (pick_meas _ _)

theorem discrete_meas {Ω S : Type} [MeasurableSpace Ω] [Countable S] (f : Ω → Option S)
    (h : ∀ i, MeasurableSet {ω | f ω = some i}) : @Measurable _ _ inferInstance ⊤ f := by
  have hm (i : Option S) : MeasurableSet {ω | f ω = i} := by
    cases i with
    | some j => exact h j
    | none =>
      rw [show {ω | f ω = none} = (⋃ j, {ω | f ω = some j})ᶜ by ext ω; cases e : f ω <;> simp [e]]
      exact (MeasurableSet.iUnion h).compl
  intro s _
  rw [show f ⁻¹' s = ⋃ i : s, {ω | f ω = i.val} by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_setOf_eq]
    exact ⟨fun hx => ⟨⟨_,hx⟩,rfl⟩,fun ⟨i,hi⟩ => hi.symm ▸ i.property⟩]
  exact MeasurableSet.iUnion fun i => hm i.val

theorem label_meas (a d : ℕ) (hn : 0 < n) :
    @Measurable _ _ inferInstance ⊤ (label (d:=d) a hn) :=
  discrete_meas _ fun i => tag_meas a hn i.1 i.2

theorem label_move (hn : 0 < n) {ω : Marks d} {i : Site d n}
    (h : label a hn ω = some ((),i)) (j : Site d n) :
    label a hn (shift (coord j - coord i) ω) = some ((),j) := by
  obtain ⟨hp,ha⟩ := (label_eq _ _ _ _).mp h
  apply (label_eq _ _ _ _).mpr
  have he := pick_shift a 0 (coord j - coord i) ω
  rw [add_zero,ha j] at he
  constructor
  · unfold proposal
    rw [show -pick a 0 (shift (coord j - coord i) ω) = -pick a 0 ω + (coord j - coord i) by
      rw [he]; abel]
    exact pos_move hn hp j
  · intro k
    apply add_left_cancel (a:=coord j - coord i)
    rw [← pick_shift,← he,show coord j - coord i + (coord k - coord j) = coord k - coord i by abel]
    exact ha k

theorem reroot (a : ℕ) (hn : 0 < n) (μ : Measure (Marks d)) :
    Reroot (label a hn) (coreSites d n) shift μ := by
  intro w i j
  cases w
  refine Eventually.of_forall fun ω => ⟨fun h => label_move hn h j,fun h => ?_⟩
  have ht := label_move hn h i
  have hω : shift (coord i - coord j) (shift (coord j - coord i) ω) = ω := by
    funext x
    unfold shift
    rw [show coord j - coord i + (coord i - coord j + x) = x by abel]
  exact (congrArg (label a hn) hω).symm.trans ht

theorem label_local (hn : 0 < n) (ω ω' : Marks d)
    (h : ∀ y ∈ box d (a+n), ω y = ω' y) : label a hn ω = label a hn ω' := by
  have hp (x : Grid d) (hx : x ∈ box d n) : pick a x ω = pick a x ω' := by
    apply pick_local
    intro y hy
    apply h
    rw [box_mem]
    intro i
    have h1 := (box_mem _).mp hx i
    have h2 := (box_mem _).mp hy i
    simp only [Pi.sub_apply] at h2
    omega
  have h0 := hp 0 (by simp [box_mem])
  have hi : proposal a hn ω = proposal a hn ω' := by unfold proposal; rw [h0]
  have hh (i : Site d n) : agrees a i ω = agrees a i ω' := by
    unfold agrees
    simp_rw [hp _ (delta_mem i _),h0]
  have he : agrees a (proposal a hn ω) ω ↔ agrees a (proposal a hn ω') ω' := by rw [hh,hi]
  by_cases h1 : agrees a (proposal a hn ω) ω
  · rw [label,if_pos h1,label,if_pos (he.mp h1),hi]
  · rw [label,if_neg h1,label,if_neg (mt he.mpr h1)]

def field (a : ℕ) (hn : 0 < n) (ω : Marks d) (x : Grid d) : Tag d n :=
  label a hn (shift x ω)

theorem field_shift (a : ℕ) (hn : 0 < n) (ω : Marks d) (x z : Grid d) :
    field a hn (shift z ω) x = field a hn ω (z+x) := by
  unfold field
  congr 1
  funext y
  simp only [shift,add_assoc]

theorem field_move (hn : 0 < n) {ω : Marks d} {x : Grid d} {i : Site d n}
    (hx : field a hn ω x = some ((),i)) (j : Site d n) :
    field a hn ω (x-coord i+coord j) = some ((),j) := by
  rw [show x-coord i+coord j = x+(coord j-coord i) by abel,← field_shift]
  exact label_move hn hx j

/-- Two accepted cubes that intersect have identical lower corners. -/
theorem intersect_eq (hn : 0 < n) {ω : Marks d} {x y : Grid d} {i j : Site d n}
    (hx : field a hn ω x = some ((),i)) (hy : field a hn ω y = some ((),j))
    (k l : Site d n) (he : x-coord i+coord k = y-coord j+coord l) :
    x-coord i = y-coord j := by
  have hk := field_move hn hx k
  rw [he,field_move hn hy l] at hk
  have hkl : l = k := (Prod.mk.inj (Option.some.inj hk)).2
  rw [hkl] at he
  exact add_right_cancel he

theorem label_decoder (a d : ℕ) (hn : 0 < n) :
    ∃ f : (box d (a+n) → ℝ) → Tag d n, @Measurable _ _ inferInstance ⊤ f ∧
      ∀ (ω : Marks d) (x : Grid d), field a hn ω x = f (fun j => ω (x+j.val)) := by
  classical
  let extend (v : box d (a+n) → ℝ) (j : Grid d) := if hj : j ∈ box d (a+n) then v ⟨j,hj⟩ else 0
  have hm : Measurable extend := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j ∈ box d (a+n)
    · simp only [extend,dif_pos hj]; exact measurable_pi_apply _
    · simp only [extend,dif_neg hj]; exact measurable_const
  refine ⟨label a hn ∘ extend,(label_meas a d hn).comp hm,?_⟩
  intro ω x
  apply label_local hn
  intro y hy
  simp [extend,hy,shift]

/-- A unique minimum deep inside the large cube belongs to all the windows
examined by the proposal, and wins each of them. -/
theorem inner_event (hn : 0 < n) (ha : n ≤ a) {ω : Marks d} (hi : Function.Injective ω)
    {z : Grid d} (hz : z ∈ box d (a-n)) (hw : ω ∈ minimum (box d (a+n)) z) :
    label a hn ω ≠ none := by
  have he (x : Grid d) (hx : x ∈ box d n) : pick a x ω = z := by
    have h1 : z-x ∈ box d a := by
      rw [box_mem]
      intro i
      have := (box_mem _).mp hx i
      have := (box_mem _).mp hz i
      simp only [Pi.sub_apply]
      omega
    have h2 : pick a x ω ∈ box d (a+n) := by
      rw [box_mem]
      intro i
      have h := (box_mem _).mp (pick_mem a x ω) i
      have := (box_mem _).mp hx i
      simp only [Pi.sub_apply] at h
      omega
    exact hi (le_antisymm (pick_min x z h1 ω) (hw _ h2))
  have ht : agrees a (proposal a hn ω) ω := fun j =>
    (he _ (delta_mem _ j)).trans (he _ (by simp [box_mem])).symm
  simp [label,ht]

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem preserving (x : Grid d) :
    MeasurePreserving (shift x) (iid ν (Grid d)) (iid ν (Grid d)) :=
  ⟨shift_meas _,injective_law ν _ (fun _ _ h => add_left_cancel h)⟩

theorem mass_eq (d a : ℕ) (hn : 0 < n) :
    shapeMass (iid ν (Grid d)) (label a hn) () = (iid ν (Grid d)).real {ω | label a hn ω ≠ none} := by
  simpa using part_total (μ:=iid ν (Grid d)) (tag_meas a hn)

theorem position_mass (a : ℕ) (hn : 0 < n) (i : Site d n) :
    partMass (iid ν (Grid d)) (label a hn) () i =
      (iid ν (Grid d)).real {ω | label a hn ω ≠ none} / (n:ℝ)^d := by
  rw [position_formula (preserving ν) (tag_meas a hn) (reroot a hn _),mass_eq]
  simp [Site,Fintype.card_fun]

variable [NoAtoms ν]

theorem distinct_marks (d : ℕ) : ∀ᵐ ω ∂iid ν (Grid d), Function.Injective ω := by
  have h : ∀ᵐ ω ∂iid ν (Grid d), ∀ i j, ω i = ω j → i = j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [labels_ne ν h] with ω hw using fun he => False.elim (hw he)
  filter_upwards [h] with ω hw using fun _ _ he => hw _ _ he

theorem coverage (d : ℕ) (hn : 0 < n) (ha : n ≤ a) :
    ((((2*(a-n)+1 : ℕ):ℝ) / ((2*(a+n)+1 : ℕ):ℝ))^d) ≤
      (iid ν (Grid d)).real {ω | label a hn ω ≠ none} := by
  let s := box d (a-n)
  let t := box d (a+n)
  have hst : s ⊆ t := box_mono (by omega)
  have hdis : Set.Pairwise (s : Set (Grid d)) (fun i j =>
      AEDisjoint (iid ν (Grid d)) (minimum t i) (minimum t j)) := by
    intro i hi j hj hij
    have hn' := labels_ne ν hij
    rw [ae_iff] at hn'
    apply measure_mono_null _ hn'
    intro ω hw
    exact not_not.mpr (le_antisymm (hw.1 _ (hst hj)) (hw.2 _ (hst hi)))
  have he : (iid ν (Grid d)).real (⋃ z ∈ s, minimum t z) =
      (((2*(a-n)+1 : ℕ):ℝ) / ((2*(a+n)+1 : ℕ):ℝ))^d := by
    rw [measureReal_biUnion_finset₀ hdis (fun z _ => (minimum_meas t z).nullMeasurableSet)]
    calc
      _ = ∑ _z ∈ s, (1:ℝ)/t.card := sum_congr rfl fun _ hz => minimum_probability ν t (hst hz)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_pow]
        simp only [s,t,box_card,Nat.cast_pow]
  rw [← he]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [distinct_marks ν d] with ω hω hw
  obtain ⟨z,hz,hm⟩ := Set.mem_iUnion₂.mp hw
  exact inner_event hn ha hω hz hm

section Inner
variable {l b M : ℕ}

/-- The j-th site of the i-th small box in the inner cube, at depth b.
In the application l = M n + 2b and b = q + D_q. -/
def embed (h : b + M*n ≤ l) (i : Site d M) (j : Site d n) : Site d l := fun k =>
  ⟨b+(i k).val*n+(j k).val,by
    have hi := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (i k).isLt)
    rw [Nat.succ_mul] at hi
    omega⟩

theorem embed_inj (h : b + M*n ≤ l) :
    Function.Injective (fun p : Site d M × Site d n => embed h p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have hpt (k : Fin d) : i k = i' k ∧ j k = j' k := by
    have he' := congrArg Fin.val (congrFun he k)
    change b+(i k).val*n+(j k).val = b+(i' k).val*n+(j' k).val at he'
    have hi : (i k).val = (i' k).val := by
      rcases lt_trichotomy (i k).val (i' k).val with hlt|heq|hgt
      · have hh := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hh
        omega
      · exact heq
      · have hh := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at hh
        omega
    rw [hi] at he'
    exact ⟨Fin.ext hi,Fin.ext (Nat.add_left_cancel he')⟩
  exact Prod.ext (funext fun k => (hpt k).1) (funext fun k => (hpt k).2)

theorem embed_delta (h : b + M*n ≤ l) (i : Site d M) (j k : Site d n) :
    coord (embed h i k) - coord (embed h i j) = coord k - coord j := by
  funext r
  simp [coord,coreSites,embed]

def trim (h : b + M*n ≤ l) (L : Tag d l) : Tag d n := by
  classical
  exact if ht : ∃ p : Site d M × Site d n, L = some ((),embed h p.1 p.2) then
    some ((),ht.choose.2) else none

theorem trim_eq (h : b + M*n ≤ l) (L : Tag d l) (j : Site d n) :
    trim h L = some ((),j) ↔ ∃ i : Site d M, L = some ((),embed h i j) := by
  classical
  unfold trim
  split_ifs with ht
  · constructor
    · intro he
      have hj : ht.choose.2 = j := (Prod.mk.inj (Option.some.inj he)).2
      exact ⟨ht.choose.1,by rw [← hj]; exact ht.choose_spec⟩
    · rintro ⟨i,hi⟩
      have he : ht.choose = (i,j) := embed_inj h (Prod.mk.inj
        (Option.some.inj (ht.choose_spec.symm.trans hi))).2
      rw [he]
  · constructor
    · intro e; contradiction
    · rintro ⟨i,hi⟩
      exact False.elim (ht ⟨(i,j),hi⟩)

def inner (a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) (ω : Marks d) := trim h (label a hl ω)

theorem inner_meas (a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) (w : Unit) (j : Site d n) :
    MeasurableSet {ω : Marks d | inner a hl h ω = some (w,j)} := by
  cases w
  simp_rw [inner,trim_eq,Set.setOf_exists]
  exact MeasurableSet.iUnion fun _ => tag_meas _ _ _ _

theorem inner_discrete (d a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) :
    @Measurable _ _ inferInstance ⊤ (inner (d:=d) a hl h) :=
  discrete_meas _ fun i => inner_meas a hl h i.1 i.2

theorem inner_reroot (a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) (μ : Measure (Marks d)) :
    Reroot (inner a hl h) (coreSites d n) shift μ := by
  intro w i j
  cases w
  have hr := ae_all_iff.mpr (fun k : Site d M => reroot a hl μ () (embed h k i) (embed h k j))
  filter_upwards [hr] with ω hω
  simp only [inner,trim_eq]
  apply exists_congr
  intro k
  have ht := hω k
  rw [show coreSites d l () (embed h k j) - coreSites d l () (embed h k i) =
      coreSites d n () j - coreSites d n () i from embed_delta h k i j] at ht
  exact ht

theorem inner_local (hl : 0 < l) (h : b + M*n ≤ l) (ω ω' : Marks d)
    (he : ∀ y ∈ box d (a+l), ω y = ω' y) : inner a hl h ω = inner a hl h ω' :=
  congrArg (trim h) (label_local hl ω ω' he)

theorem inner_decoder (d a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) :
    ∃ f : (box d (a+l) → ℝ) → Tag d n, @Measurable _ _ inferInstance ⊤ f ∧
      ∀ (ω : Marks d) (x : Grid d), inner a hl h (shift x ω) = f (fun j => ω (x+j.val)) := by
  obtain ⟨f,hf,he⟩ := label_decoder a d hl
  have ht : @Measurable _ _ ⊤ ⊤ (trim (d:=d) h) := fun _ _ => trivial
  exact ⟨trim h ∘ f,ht.comp hf,fun ω x => congrArg (trim h) (he ω x)⟩

theorem inner_shift (a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) (ω : Marks d) (x z : Grid d) :
    inner a hl h (shift x (shift z ω)) = inner a hl h (shift (z+x) ω) :=
  congrArg (trim h) (field_shift a hl ω x z)

omit [NoAtoms ν] in
theorem inner_mass (d a : ℕ) (hl : 0 < l) (h : b + M*n ≤ l) :
    (iid ν (Grid d)).real {ω | inner a hl h ω ≠ none} =
      (((M*n : ℕ):ℝ) / l)^d * (iid ν (Grid d)).real {ω | label a hl ω ≠ none} := by
  let E (p : Site d M × Site d n) := {ω : Marks d | label a hl ω = some ((),embed h p.1 p.2)}
  have he : {ω : Marks d | inner a hl h ω ≠ none} = ⋃ p ∈ univ, E p := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,mem_univ,exists_true_left]
    constructor
    · intro hn
      obtain ⟨⟨w,j⟩,hj⟩ := Option.ne_none_iff_exists'.mp hn
      cases w
      obtain ⟨i,hi⟩ := (trim_eq h (label a hl ω) j).mp hj
      exact ⟨(i,j),hi⟩
    · rintro ⟨⟨i,j⟩,hij⟩ hn
      have hs : inner a hl h ω = some ((),j) := (trim_eq h _ j).mpr ⟨i,hij⟩
      rw [hn] at hs
      contradiction
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Site d M × Site d n))) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (embed_inj h
      (Prod.mk.inj (Option.some.inj ((show label a hl _ = some ((),embed h i.1 i.2) from hi).symm.trans hj))).2)
  rw [he,measureReal_biUnion_finset hd (fun p _ => tag_meas a hl () _)]
  have hm (p : Site d M × Site d n) : (iid ν (Grid d)).real (E p) =
      (iid ν (Grid d)).real {ω | label a hl ω ≠ none} / (l:ℝ)^d :=
    position_mass ν a hl (embed h p.1 p.2)
  simp_rw [hm]
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Site,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    div_pow,mul_pow,div_eq_mul_inv]
  ring

end Inner

/-- In a grid with prescribed margin b, the first parameter M may always
be taken divisible by q. The exterior probability is strictly below any
given tolerance. The labels are the explicit local function above. -/
theorem high_coverage (d b : ℕ) {q : ℕ} (hq : 0 < q) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M a : ℕ, 0 < M ∧ q ∣ M*n ∧ M*n+2*b < a ∧
      ∃ hl : 0 < M*n+2*b,
      (iid ν (Grid d)).real {ω | inner a hl (b:=b) (M:=M) (n:=n) (by omega) ω = none} < ε := by
  have hk : Tendsto (fun k : ℕ => q*k*n+2*b) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    exact (Nat.le_mul_of_pos_left k hq).trans
      ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_add_right _ _))
  have ht : Tendsto (fun k : ℕ => (((q*k*n : ℕ):ℝ) / ((q*k*n+2*b : ℕ):ℝ))^d)
      atTop (nhds 1) := by
    simpa only [Function.comp_def,Nat.add_sub_cancel,one_pow] using
      ((coordinate_ratio (2*b)).comp hk).pow d
  obtain ⟨k,hk0,hk1⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))).exists
  let M := q*k
  have hM : 0 < M := Nat.mul_pos hq hk0
  let l := M*n+2*b
  have hl : 0 < l := Nat.add_pos_left (Nat.mul_pos hM hn) _
  have hh : b + M*n ≤ l := by unfold l; omega
  let c := (((M*n : ℕ):ℝ) / (l:ℝ))^d
  have hc : 1-ε < c := hk1
  have h0 : 0 ≤ c := by unfold c; positivity
  have hd : Tendsto (fun a : ℕ => 2*(a+l)+1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro a
    change a ≤ 2*(a+l)+1
    omega
  have ht' : Tendsto (fun a : ℕ => c * (((2*(a-l)+1 : ℕ):ℝ) / ((2*(a+l)+1 : ℕ):ℝ))^d)
      atTop (nhds c) := by
    have hv := (((coordinate_ratio (4*l)).comp hd).pow d).const_mul c
    rw [one_pow,mul_one] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_ge_atTop l] with a ha
    simp only [Function.comp_apply,show 2*(a+l)+1-4*l = 2*(a-l)+1 by omega]
  obtain ⟨a,ha,ha'⟩ := ((eventually_gt_atTop l).and (ht'.eventually (lt_mem_nhds hc))).exists
  refine ⟨M,a,hM,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,ha,hl,?_⟩
  have hc' : 1-ε < (iid ν (Grid d)).real {ω | inner a hl hh ω ≠ none} := by
    rw [inner_mass]
    exact lt_of_lt_of_le ha' (mul_le_mul_of_nonneg_left (coverage ν d hl ha.le) h0)
  have hm : MeasurableSet {ω : Marks d | inner a hl hh ω ≠ none} := by
    change MeasurableSet ((inner (d:=d) a hl hh) ⁻¹' {z | z ≠ none})
    apply inner_discrete d a hl hh
    trivial
  change (iid ν (Grid d)).real {ω | inner a hl hh ω = none} < ε
  rw [show {ω : Marks d | inner a hl hh ω = none} = {ω | inner a hl hh ω ≠ none}ᶜ by ext; simp,
    measureReal_compl hm,measureReal_univ_eq_one]
  linarith only [hc']

/-- The explicit uniform product measure and an actual finite-window rule
for the core part of the rooted correction theorem. -/
theorem uniform_cores (d b : ℕ) {q : ℕ} (hq : 0 < q) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M a : ℕ) (B : Marks d → Tag d n), 0 < M ∧ q ∣ M*n ∧ M*n+2*b < a ∧
      (∀ w i, MeasurableSet {ω | B ω = some (w,i)}) ∧
      Reroot B (coreSites d n) shift (iid uniformMark (Grid d)) ∧
      (iid uniformMark (Grid d)).real {ω | B ω = none} < ε ∧
      ∃ f : (box d (a+(M*n+2*b)) → ℝ) → Tag d n, @Measurable _ _ inferInstance ⊤ f ∧
        ∀ (ω : Marks d) (x : Grid d), B (shift x ω) = f (fun j => ω (x+j.val)) := by
  obtain ⟨M,a,hM,hqM,ha,hl,hmiss⟩ := high_coverage uniformMark d b hq hn hε
  have hh : b + M*n ≤ M*n+2*b := by omega
  exact ⟨M,a,inner a hl hh,hM,hqM,ha,inner_meas a hl hh,inner_reroot a hl hh _,hmiss,
    inner_decoder d a hl hh⟩

#print axioms Marks
#print axioms Tag
#print axioms coord
#print axioms pick
#print axioms pick_meas
#print axioms pick_shift
#print axioms pick_mem
#print axioms pick_min
#print axioms pick_local
#print axioms pos
#print axioms coord_pos
#print axioms coord_inj
#print axioms pos_move
#print axioms delta_mem
#print axioms proposal
#print axioms agrees
#print axioms label
#print axioms label_eq
#print axioms tag_meas
#print axioms discrete_meas
#print axioms label_meas
#print axioms label_move
#print axioms reroot
#print axioms label_local
#print axioms field
#print axioms field_shift
#print axioms field_move
#print axioms intersect_eq
#print axioms label_decoder
#print axioms inner_event
#print axioms preserving
#print axioms mass_eq
#print axioms position_mass
#print axioms distinct_marks
#print axioms coverage
#print axioms embed
#print axioms embed_inj
#print axioms embed_delta
#print axioms trim
#print axioms trim_eq
#print axioms inner
#print axioms inner_meas
#print axioms inner_discrete
#print axioms inner_reroot
#print axioms inner_local
#print axioms inner_decoder
#print axioms inner_shift
#print axioms inner_mass
#print axioms high_coverage
#print axioms uniform_cores
end Paper1.Boxes.CoreLabels
end
