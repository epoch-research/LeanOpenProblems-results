import FormalConjecturesUtil

/-! A finite, labelled edge-set model for working with partitions. Edges are always
written with the smaller endpoint first. Paths and cycles are vertex lists, with the
first vertex repeated at the end for a cycle. -/
namespace EG

abbrev VS := Finset ℕ
abbrev Edge := ℕ × ℕ
abbrev ES := Finset Edge

def ed (x y : ℕ) : Edge := (min x y, max x y)
theorem ed_comm (x y : ℕ) : ed x y = ed y x := by simp [ed, min_comm, max_comm]
@[simp] theorem ed_fst (x y : ℕ) : (ed x y).1 = min x y := rfl
@[simp] theorem ed_snd (x y : ℕ) : (ed x y).2 = max x y := rfl

def On (E : ES) (S : VS) := ∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S

def nb (E : ES) (S : VS) (x : ℕ) : VS := S.filter (fun y => ed x y ∈ E)
def ind (E : ES) (S : VS) : ES := E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

def pel (p : List ℕ) : List Edge := List.zipWith ed p p.tail
def pe (p : List ℕ) : ES := (pel p).toFinset
def Path (p : List ℕ) : Prop := p.Nodup ∧ 2 ≤ p.length
def Cycle (p : List ℕ) : Prop := ∃ (x : ℕ) (t : List ℕ), p = x :: (t ++ [x]) ∧
    (x :: t).Nodup ∧ 3 ≤ (x :: t).length

def Part {α : Type*} (F : Finset α) (g : α → ES) (E : ES) : Prop :=
  (F : Set α).PairwiseDisjoint g ∧ F.biUnion g = E

def Piece (P : ES) : Prop := P.card = 1 ∨ ∃ p, Cycle p ∧ P = pe p

def Cov (E : ES) (k : ℕ) : Prop := ∃ D : Finset ES, Part D id E ∧
    (∀ P ∈ D, Piece P) ∧ D.card ≤ k

lemma On.mono {E F : ES} {S T : VS} (h : On E S) (he : F ⊆ E) (hv : S ⊆ T) : On F T := by
  intro e hfe
  obtain ⟨h1,h2,h3⟩ := h e (he hfe)
  exact ⟨h1, hv h2, hv h3⟩

lemma On.ed {E : ES} {S : VS} (h : On E S) {x y : ℕ} (hxy : ed x y ∈ E) :
    x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨hlt, h1, h2⟩ := h _ hxy
  change min x y < max x y at hlt
  change min x y ∈ S at h1
  change max x y ∈ S at h2
  grind

lemma Cov.mono {E : ES} {a b : ℕ} (h : Cov E a) (hab : a ≤ b) : Cov E b := by
  obtain ⟨D, hp, hD, hk⟩ := h
  exact ⟨D,hp,hD,hk.trans hab⟩

lemma Cov.empty : Cov ∅ 0 := ⟨∅,by simp [Part],by simp,by simp⟩

lemma Cov.one {P : ES} (hP : Piece P) : Cov P 1 := by
  classical
  exact ⟨{P}, by simp [Part], by simpa using hP, by simp⟩

lemma Part.subset {α : Type*} {F : Finset α} {g : α → ES} {E : ES} (hp : Part F g E)
    {i : α} (hi : i ∈ F) : g i ⊆ E := by
  rw [← hp.2]; exact Finset.subset_biUnion_of_mem g hi

lemma Cov.union {E F : ES} {k l : ℕ} (hE : Cov E k) (hF : Cov F l) (hd : Disjoint E F) :
    Cov (E ∪ F) (k+l) := by
  classical
  obtain ⟨D,pD,hD,kD⟩ := hE
  obtain ⟨A,pA,hA,kA⟩ := hF
  refine ⟨D ∪ A, ⟨?_, ?_⟩, ?_, (Finset.card_union_le D A).trans (Nat.add_le_add kD kA)⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with h'|h'
    · exact pD.1 h h' hxy
    · exact hd.mono (pD.subset h) (pA.subset h')
    · exact hd.symm.mono (pA.subset h) (pD.subset h')
    · exact pA.1 h h' hxy
  · rw [Finset.union_biUnion, pA.2, pD.2]
  · intro P h; exact (Finset.mem_union.mp h).elim (hD P) (hA P)

lemma Cov.singles (E : ES) : Cov E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact .empty
  | @insert a S ha ih =>
    have h := ih.union (Cov.one (P := {a}) (Or.inl (by simp))) (by simpa [Finset.disjoint_singleton_right] using ha)
    simpa [Finset.card_insert_of_notMem ha] using h

end EG
