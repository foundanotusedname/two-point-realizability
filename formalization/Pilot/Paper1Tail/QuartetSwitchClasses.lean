import Pilot.Paper1Tail.QuartetSwitchMatching

/-! Pointwise event identities for the unoriented displacement classes.
Only triggered vertices move, and their original direction is horizontal. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
  {x y u v : Grid d} {j : H} {b : Corner} {ω : SwitchField d H}
set_option maxHeartbeats 1800000

def sameDir (u v : Grid d) := u = v ∨ u = -v

theorem dir_symm (he : sameDir u v) : sameDir v u :=
  he.elim (fun e => Or.inl e.symm) (fun e => Or.inr (by rw [e,neg_neg]))

theorem dir_trans {z : Grid d} (he : sameDir u v) (hf : sameDir v z) : sameDir u z := by
  rcases he with rfl|e
  · exact hf
  · rw [e]
    rcases hf with rfl|f
    · exact Or.inr rfl
    · rw [f,neg_neg]
      exact Or.inl rfl

theorem along_dir (i : Fin d) (u x : Grid d) (b : Corner) :
    sameDir (partner i u x b (along b) - x) (unitVec i) := by
  rcases b with ⟨b,c⟩
  cases c
  · left
    simp [partner,vertex,along]
    abel
  · right
    simp [partner,vertex,along]
    abel

theorem across_dir (i : Fin d) (u x : Grid d) (b : Corner) :
    sameDir (partner i u x b (across b) - x) u := by
  rcases b with ⟨b,c⟩
  cases b
  · left
    simp [partner,vertex,across]
  · right
    simp [partner,vertex,across]
    abel

def oldClass (H : Type) (D : Finset (Grid d)) (x u : Grid d) :=
  {ω : SwitchField d H | ∃ y, ω.1 ∈ edge D x y ∧ sameDir (y - x) u}

def newClass (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ) (x u : Grid d) :=
  {ω : SwitchField d H | ∃ y, ω ∈ rewired D i m h t x y ∧ sameDir (y - x) u}

theorem old_horizontal : involved D i m h t x ⊆ oldClass H D x (unitVec i) := by
  intro ω ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hj
  exact ⟨_,old_of_touch hb,along_dir _ _ _ _⟩

theorem old_disjoint (hu : ¬sameDir u (unitVec i)) :
    Disjoint (oldClass H D x u) (involved D i m h t x) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨y,hy,he⟩ hw
  obtain ⟨z,hz,hf⟩ := old_horizontal hw
  rw [edge_unique D hy hz] at he
  exact hu (dir_trans (dir_symm he) hf)

theorem new_iff : ω ∈ newClass D i m h t x u ↔
    (ω ∈ oldClass H D x u ∧ ω ∉ involved D i m h t x) ∨
    ∃ j, ω ∈ changed D i m h t x j ∧ sameDir (h j) u := by
  constructor
  · rintro ⟨y,⟨ha,hb⟩|⟨j,b,ha,rfl⟩,he⟩
    · exact Or.inl ⟨⟨_,hb,he⟩,ha⟩
    · exact Or.inr ⟨j,Set.mem_iUnion.mpr ⟨b,ha⟩,dir_trans (dir_symm (across_dir _ _ _ _)) he⟩
  · rintro (⟨⟨y,hy,he⟩,ha⟩|⟨j,hj,hv⟩)
    · exact ⟨y,Or.inl ⟨ha,hy⟩,he⟩
    · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hj
      exact ⟨_,Or.inr ⟨j,b,hb,rfl⟩,dir_trans (across_dir _ _ _ _) hv⟩

theorem horizontal_eq (he : ∀ j, ¬sameDir (h j) (unitVec i)) :
    newClass D i m h t x (unitVec i) = oldClass H D x (unitVec i) \ involved D i m h t x := by
  ext ω
  rw [new_iff]
  exact ⟨fun a => a.elim id (fun ⟨j,_,hj⟩ => (he j hj).elim),Or.inl⟩

theorem transversal_eq (j : H) (he : ¬sameDir (h j) (unitVec i))
    (hd : ∀ k, sameDir (h k) (h j) → k = j) :
    newClass D i m h t x (h j) = oldClass H D x (h j) ∪ changed D i m h t x j := by
  ext ω
  rw [new_iff]
  constructor
  · rintro (⟨ha,_⟩|⟨k,hk,he'⟩)
    · exact Or.inl ha
    · rw [hd k he'] at hk
      exact Or.inr hk
  · rintro (ha|hb)
    · exact Or.inl ⟨ha,fun hw => Set.disjoint_left.mp (old_disjoint he) ha hw⟩
    · exact Or.inr ⟨j,hb,Or.inl rfl⟩

theorem outside_eq (he : ¬sameDir u (unitVec i)) (hd : ∀ j, ¬sameDir (h j) u) :
    newClass D i m h t x u = oldClass H D x u := by
  ext ω
  rw [new_iff]
  exact ⟨fun a => a.elim And.left (fun ⟨j,_,hj⟩ => (hd j hj).elim),
    fun ha => Or.inl ⟨ha,fun hw => Set.disjoint_left.mp (old_disjoint he) ha hw⟩⟩

theorem rewired_irrefl (h₀ : ∀ j, h j ≠ 0) : ω ∉ rewired D i m h t x x := by
  rintro (⟨_,he⟩|⟨j,b,_,he⟩)
  · exact he.1 rfl
  · have hd := across_dir i (h j) x b
    rw [← he,sub_self] at hd
    exact h₀ j ((dir_symm hd).elim id (by simp))

#print axioms sameDir
#print axioms dir_symm
#print axioms dir_trans
#print axioms along_dir
#print axioms across_dir
#print axioms oldClass
#print axioms newClass
#print axioms old_horizontal
#print axioms old_disjoint
#print axioms new_iff
#print axioms horizontal_eq
#print axioms transversal_eq
#print axioms outside_eq
#print axioms rewired_irrefl
end Paper1Tail.QuartetSwitch
end
