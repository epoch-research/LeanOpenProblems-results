import Submission.StarWindowAtomFinite
import Submission.StarWindowBernoulliBadRow

/-!
# Constructing the selected--selected reservations

A demand is an ORIGINAL directed selected--selected edge. Its two possible
rows (internal and retained-cross) are disjoint. Finite greedy choice reserves
a distinct nonselected spoke at every incidence, and the reverse incidence is
an extra conflict: the two outer ports of a length-three atom are different.
The only construction premises are literal row containment and cardinality.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section

namespace StarWindowAtom
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (S : Finset V)

def selectedNeighbors (v : V) : Finset V := G.neighborFinset v ∩ S

@[simp] lemma mem_selectedNeighbors (v w : V) :
    w ∈ selectedNeighbors G S v ↔ G.Adj v w ∧ w ∈ S := by simp [selectedNeighbors]

/-- Every directed selected--selected edge, before any reservations. -/
def demands : Finset (V × V) := Finset.univ.filter fun d =>
  d.1 ∈ S ∧ d.2 ∈ S ∧ G.Adj d.1 d.2

@[simp] lemma mem_demands (d : V × V) :
    d ∈ demands G S ↔ d.1 ∈ S ∧ d.2 ∈ S ∧ G.Adj d.1 d.2 := by simp [demands]

/-- Demand groups have the SAME center and the SAME (internal/cross) row. -/
def demandGroup (useCross : V → V → Bool) (v : V) (b : Bool) : Finset V :=
  (selectedNeighbors G S v).filter fun w => useCross v w = b

/-- The complete output reservation table. -/
structure Reservations (useCross : V → V → Bool) (row : V → Bool → Finset V) where
  port : V → V → V
  member : ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v, port v w ∈ row v (useCross v w)
  unselected : ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v, port v w ∉ S
  adjacent : ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v, G.Adj v (port v w)
  injective : ∀ v ∈ S, Set.InjOn (port v) (selectedNeighbors G S v)
  opposite : ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v, port v w ≠ port w v

/-- The extra reverse-incidence conflict costs only ONE row entry. -/
lemma reservation_conflict_card (useCross : V → V → Bool) {d : V × V}
    (hd : d ∈ demands G S) :
    ((demands G S).filter fun e => d ≠ e ∧
      ((d.1 = e.1 ∧ useCross d.1 d.2 = useCross e.1 e.2) ∨ d = (e.2, e.1))).card ≤
      (demandGroup G S useCross d.1 (useCross d.1 d.2)).card := by
  let K := demandGroup G S useCross d.1 (useCross d.1 d.2)
  let A := K.image (fun w => (d.1, w))
  have hd' := (mem_demands G S d).mp hd
  have hmem : d ∈ A := Finset.mem_image.mpr ⟨d.2, by
    simp [K, demandGroup, mem_selectedNeighbors, hd'.2.1, hd'.2.2], Prod.eta d⟩
  have hcard : A.card = K.card := Finset.card_image_of_injective _ (by
    intro x y h; exact (Prod.mk.inj h).2)
  have hsub : ((demands G S).filter fun e => d ≠ e ∧
      ((d.1 = e.1 ∧ useCross d.1 d.2 = useCross e.1 e.2) ∨ d = (e.2, e.1))) ⊆
        A.erase d ∪ {(d.2, d.1)} := by
    intro e he
    obtain ⟨heD, hne, h | h⟩ := Finset.mem_filter.mp he
    · apply Finset.mem_union_left
      apply Finset.mem_erase.mpr
      refine ⟨Ne.symm hne, ?_⟩
      have he' := (mem_demands G S e).mp heD
      apply Finset.mem_image.mpr
      refine ⟨e.2, ?_, ?_⟩
      · simp only [K, demandGroup, Finset.mem_filter, mem_selectedNeighbors]
        exact ⟨⟨h.1.symm ▸ he'.2.2, he'.2.1⟩, by simpa only [h.1] using h.2.symm⟩
      · exact Prod.ext h.1 rfl
    · apply Finset.mem_union_right
      simp only [Finset.mem_singleton]
      exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
  calc
    _ ≤ (A.erase d ∪ {(d.2, d.1)}).card := Finset.card_le_card hsub
    _ ≤ (A.erase d).card + 1 := by simpa using Finset.card_union_le (A.erase d) {(d.2, d.1)}
    _ = K.card := by rw [Finset.card_erase_of_mem hmem, hcard]; have := Finset.card_pos.mpr ⟨d, hmem⟩; omega

/-- Construct all reservations at once by finite greedy assignment. The row
slack is checked only at groups that actually make a request. -/
theorem exists_reservations [Nonempty V] (useCross : V → V → Bool)
    (row : V → Bool → Finset V)
    (hrow : ∀ v ∈ S, ∀ b, row v b ⊆ G.neighborFinset v \ S)
    (hdis : ∀ v ∈ S, Disjoint (row v false) (row v true))
    (hroom : ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v,
      (demandGroup G S useCross v (useCross v w)).card < (row v (useCross v w)).card) :
    Nonempty (Reservations G S useCross row) := by
  let C (d e : V × V) := d ≠ e ∧
    ((d.1 = e.1 ∧ useCross d.1 d.2 = useCross e.1 e.2) ∨ d = (e.2, e.1))
  have hsym : Symmetric C := by
    intro d e h
    refine ⟨Ne.symm h.1, ?_⟩
    rcases h.2 with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · right
      exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
  obtain ⟨f, hf, hproper⟩ := finite_greedy_choices (demands G S)
    (fun d => row d.1 (useCross d.1 d.2)) C hsym (fun _ h => h.1 rfl) (by
      intro d hd
      have hd' := (mem_demands G S d).mp hd
      simpa only [C] using (reservation_conflict_card G S useCross hd).trans_lt
        (hroom d.1 hd'.1 d.2 ((mem_selectedNeighbors G S _ _).mpr ⟨hd'.2.2, hd'.2.1⟩)))
  have hdem {v w : V} (hv : v ∈ S) (hw : w ∈ selectedNeighbors G S v) :
      (v, w) ∈ demands G S := by
    have hw' := (mem_selectedNeighbors G S v w).mp hw
    exact (mem_demands G S _).mpr ⟨hv, hw'.2, hw'.1⟩
  refine ⟨{
    port := fun v w => f (v, w)
    member := fun v hv w hw => hf (v, w) (hdem hv hw)
    unselected := ?_
    adjacent := ?_
    injective := ?_
    opposite := ?_
  }⟩
  · intro v hv w hw
    exact (Finset.mem_sdiff.mp (hrow v hv _ (hf (v, w) (hdem hv hw)))).2
  · intro v hv w hw
    exact (G.mem_neighborFinset _ _).mp
      (Finset.mem_sdiff.mp (hrow v hv _ (hf (v, w) (hdem hv hw)))).1
  · intro v hv w hw z hz heq
    change f (v, w) = f (v, z) at heq
    by_contra hn
    by_cases hb : useCross v w = useCross v z
    · exact hproper (v, w) (hdem hv hw) (v, z) (hdem hv hz)
        ⟨by simpa using hn, Or.inl ⟨rfl, hb⟩⟩ heq
    · have hwrow := hf (v, w) (hdem hv hw)
      have hzrow := hf (v, z) (hdem hv hz)
      dsimp only at hwrow hzrow
      rw [heq] at hwrow
      cases hwc : useCross v w <;> cases hzc : useCross v z <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false]
      · exact Finset.disjoint_left.mp (hdis v hv) hwrow hzrow
      · exact Finset.disjoint_left.mp (hdis v hv) hzrow hwrow
  · intro v hv w hw
    have hw' := (mem_selectedNeighbors G S v w).mp hw
    exact hproper (v, w) (hdem hv hw) (w, v)
      (hdem hw'.2 ((mem_selectedNeighbors G S _ _).mpr ⟨hw'.1.symm, hv⟩))
      ⟨by intro he; exact hw'.1.ne (Prod.mk.inj he).1, Or.inr rfl⟩

end StarWindowAtom
