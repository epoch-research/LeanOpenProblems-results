import Submission.E713.WordPath

/-! # The labels of a recorded cycle

The witness pair is chosen from the common-neighbor set itself, not anew for
each trajectory. Each gate's data depend only on its two endpoint states.
-/
namespace E713.Word
open Finset SimpleGraph Round
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Steiner V)

def Cert := ∀ ⦃a b c : V⦄, D.op a b = some c → GoodTriple G a b c

abbrev LocalSlot := Option (Fin 2)
abbrev Slot := Fin 4 ⊕ (Fin 4 × LocalSlot)
/-- Only states and witnesses have small fixed-root fibers. -/
abbrev Off := Fin 4 ⊕ (Fin 4 × Fin 2)

def offSlot : Off → Slot
  | .inl i => .inl i
  | .inr (i,k) => .inr (i,some k)

private def choosePair (s : Finset V) (h : 2 ≤ s.card) : Fin 2 ↪ s :=
  (Function.Embedding.nonempty_of_card_le (by simpa using h)).some

def witness (a b : V) (k : Fin 2) : V :=
  if h : 2 ≤ (mates G a b).card then (choosePair _ h k).val else a

lemma witness_spec (hs : Cert G D) {a b z : V} (hz : D.op a b = some z) :
    Function.Injective (witness G a b) ∧ ∀ k, G.Adj (witness G a b k) a ∧
      G.Adj (witness G a b k) b ∧ G.Adj (witness G a b k) z := by
  have ht := hs hz
  have h : 2 ≤ (mates G a b).card := by rw [ht.three]; decide
  simp only [witness,dif_pos h]
  refine ⟨fun i j e ↦ (choosePair _ h).injective (Subtype.ext (by simpa [witness,h] using e)),?_⟩
  intro k; have hm := (choosePair _ h k).property
  obtain ⟨ha,hb⟩ := mem_inter.mp hm
  exact ⟨((G.mem_neighborFinset ..).mp ha).symm, ((G.mem_neighborFinset ..).mp hb).symm,
    (ht.see _ hm).symm⟩

def entry (a b : V) : LocalSlot → V
  | none => D.row a b
  | some k => witness G a b k

def label (x : States V) : Slot → V
  | .inl i => x i
  | .inr (i,k) => entry G D (x i) (x (i+1)) k

def Clean (x : States V) := Valid D x ∧ Function.Injective (label G D x)

def Good (p : Sample V) := Clean G D (walk D p.1 p.2) ∧ roots D (walk D p.1 p.2) = p.1

lemma good_encode {x : States V} (hx : Clean G D x) : Good G D (encode D x) := by
  change Clean G D (walk D (roots D x) (x 0)) ∧ roots D (walk D (roots D x) (x 0)) = _
  rw [walk_encode D hx.1]; exact ⟨hx,rfl⟩

lemma root_label (x : States V) (i : Fin 3) :
    label G D x (.inr (i.castSucc,none)) = roots D x i := by fin_cases i <;> rfl

lemma entry_inj (hs : Cert G D) {a b : V} (hd : D.Defined (a,b)) : Function.Injective (entry G D a b) := by
  obtain ⟨z,hz⟩ := hd
  obtain ⟨inj,see⟩ := witness_spec G D hs hz
  rintro (_|k) (_|l) e
  · rfl
  · exact ((see l).2.2.ne ((D.row_of_eq hz).symm.trans e).symm).elim
  · exact ((see k).2.2.ne (e.trans (D.row_of_eq hz))).elim
  · exact congrArg some (inj e)

lemma entry_away (hs : Cert G D) {a b : V} (hd : D.Defined (a,b)) (k : LocalSlot) :
    entry G D a b k ≠ a ∧ entry G D a b k ≠ b := by
  obtain ⟨z,hz⟩ := hd
  cases k with
  | none => change D.row a b ≠ a ∧ D.row a b ≠ b; rw [D.row_of_eq hz]; exact ⟨(hs hz).ac.symm,(hs hz).bc.symm⟩
  | some k => have hh := (witness_spec G D hs hz).2 k; exact ⟨hh.1.ne,hh.2.1.ne⟩

/-- A prescribed gate label and other endpoint confine either endpoint to
one state (if the label is a color) or a neighborhood (if a witness). -/
def envelope (b z : V) := insert (D.row b z) (G.neighborFinset z)

lemma entry_hit (hs : Cert G D) {a b : V} (hd : D.Defined (a,b)) (k : LocalSlot) :
    a ∈ envelope G D b (entry G D a b k) ∧ b ∈ envelope G D a (entry G D a b k) := by
  obtain ⟨z,hz⟩ := hd
  cases k with
  | none =>
    simp only [entry,D.row_of_eq hz,envelope,mem_insert]
    exact ⟨Or.inl (D.row_of_eq (D.rev ((D.symm _ _).trans hz))).symm, Or.inl (D.row_of_eq (D.rev hz)).symm⟩
  | some k =>
    have hh := (witness_spec G D hs hz).2 k
    exact ⟨mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hh.1),mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hh.2.1)⟩

end
end E713.Word
