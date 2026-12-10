import FormalConjecturesUtil

/-!
# Alternating junctions in two complete reservoirs

This file supplies the intermediate junctions used to concatenate many heavy
paths. The two external endpoints can be shared between different chains; all
intermediate vertices are distinct globally and avoid a prescribed finite set.
-/

namespace Erdos571.AlternatingReservoir8

open Function Finset

variable {E V : Type*} {k : ℕ}

/-- `k` internal junctions and two external endpoints. -/
def sequence (a b : E → V) (u : E × Fin k → V) : E → Fin (k + 2) → V :=
  fun e => Fin.cases (a e) (Fin.snoc (fun i => u (e, i)) (b e))

@[simp] theorem sequence_first (a b : E → V) (u : E × Fin k → V) (e : E) :
    sequence a b u e 0 = a e := by simp [sequence]

@[simp] theorem sequence_last (a b : E → V) (u : E × Fin k → V) (e : E) :
    sequence a b u e (Fin.last (k+1)) = b e := by
  change Fin.cases (a e) (Fin.snoc (fun i => u (e,i)) (b e)) (Fin.last k).succ = b e
  rw [Fin.cases_succ, Fin.snoc_last]

@[simp] theorem sequence_internal (a b : E → V) (u : E × Fin k → V)
    (e : E) (i : Fin k) : sequence a b u e i.succ.castSucc = u (e, i) := by
  rw [show i.succ.castSucc = i.castSucc.succ by rfl]
  simp [sequence]

/-- Side 1 is the first reservoir, and side 0 the second. The last vertex
always has side 0. -/
def side (k : ℕ) (i : Fin (k+2)) : ℕ := (k+1+i.val) % 2

lemma side_lt (i : Fin (k+2)) : side k i < 2 := Nat.mod_lt _ (by decide)

lemma side_last : side k (Fin.last (k+1)) = 0 := by
  simp only [side, Fin.val_last]
  omega

lemma side_step_ne (i : Fin (k+1)) : side k i.castSucc ≠ side k i.succ := by
  simp only [side, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Choose a separate fresh vertex for each label in two disjoint reservoirs.
The Boolean side request may depend arbitrarily on the label. -/
theorem exists_fresh_selection [Fintype E] [DecidableEq V]
    (X Y Z : Finset V) (hXY : Disjoint X Y) (s : E → Bool)
    (hX : Fintype.card E + Z.card ≤ X.card)
    (hY : Fintype.card E + Z.card ≤ Y.card) :
    ∃ u : E ↪ V,
      (∀ e, (s e = true → u e ∈ X) ∧ (s e = false → u e ∈ Y)) ∧
      ∀ e, u e ∉ Z := by
  classical
  have hX' : Fintype.card E ≤ Fintype.card ↥(X \ Z) := by
    simp only [Fintype.card_coe]
    have h := Finset.card_le_card_sdiff_add_card (s := X) (t := Z)
    omega
  have hY' : Fintype.card E ≤ Fintype.card ↥(Y \ Z) := by
    simp only [Fintype.card_coe]
    have h := Finset.card_le_card_sdiff_add_card (s := Y) (t := Z)
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hX'
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hY'
  let u : E → V := fun e => if s e then (f e).val else (g e).val
  have huX (e : E) (hs : s e = true) : u e ∈ X ∧ u e ∉ Z := by
    simpa [u, hs] using (Finset.mem_sdiff.mp (f e).property)
  have huY (e : E) (hs : s e = false) : u e ∈ Y ∧ u e ∉ Z := by
    simpa [u, hs] using (Finset.mem_sdiff.mp (g e).property)
  have hinj : Injective u := by
    intro e e' heq
    cases he : s e <;> cases he' : s e'
    · apply g.injective
      apply Subtype.ext
      simpa [u, he, he'] using heq
    · exact False.elim (Finset.disjoint_left.mp hXY (huX e' he').1 (heq ▸ (huY e he).1))
    · exact False.elim (Finset.disjoint_left.mp hXY (huX e he).1 (heq.symm ▸ (huY e' he').1))
    · apply f.injective
      apply Subtype.ext
      simpa [u, he, he'] using heq
  refine ⟨⟨u, hinj⟩, ?_, ?_⟩
  · intro e
    exact ⟨fun hs => (huX e hs).1, fun hs => (huY e hs).1⟩
  · intro e
    cases hs : s e
    · exact (huY e hs).2
    · exact (huX e hs).2

/-- A family of alternating chains, globally disjoint away from the two
external endpoints, with every internal junction outside `Z`. -/
theorem exists_alternating_sequences [Fintype E] [DecidableEq V]
    (X Y Z : Finset V) (hXY : Disjoint X Y)
    (R : V → V → Prop) (hRsymm : Std.Symm R)
    (hcomplete : ∀ x ∈ X, ∀ y ∈ Y, R x y)
    (a b : E → V)
    (ha : ∀ e, (side k 0 = 1 → a e ∈ X) ∧ (side k 0 = 0 → a e ∈ Y))
    (hb : ∀ e, b e ∈ Y)
    (hX : Fintype.card E * k + Z.card ≤ X.card)
    (hY : Fintype.card E * k + Z.card ≤ Y.card) :
    ∃ q : E → Fin (k+2) → V,
      (∀ e, q e 0 = a e) ∧
      (∀ e, q e (Fin.last (k+1)) = b e) ∧
      Injective (fun z : E × Fin k => q z.1 z.2.succ.castSucc) ∧
      (∀ e (i : Fin k), q e i.succ.castSucc ∉ Z) ∧
      (∀ e i, (side k i = 1 → q e i ∈ X) ∧ (side k i = 0 → q e i ∈ Y)) ∧
      (∀ e (i : Fin (k+1)), R (q e i.castSucc) (q e i.succ)) := by
  classical
  let request : E × Fin k → Bool := fun z => decide (side k z.2.succ.castSucc = 1)
  have hcX : Fintype.card (E × Fin k) + Z.card ≤ X.card := by simpa using hX
  have hcY : Fintype.card (E × Fin k) + Z.card ≤ Y.card := by simpa using hY
  obtain ⟨u, hu, huZ⟩ := exists_fresh_selection X Y Z hXY request hcX hcY
  let q := sequence a b u
  have hmid (e : E) (i : Fin k) :
      (side k i.succ.castSucc = 1 → q e i.succ.castSucc ∈ X) ∧
      (side k i.succ.castSucc = 0 → q e i.succ.castSucc ∈ Y) := by
    simp only [q, sequence_internal]
    constructor
    · intro hi
      exact (hu (e,i)).1 (by
        change decide (side k i.succ.castSucc = 1) = true
        rw [hi]
        rfl)
    · intro hi
      exact (hu (e,i)).2 (by
        change decide (side k i.succ.castSucc = 1) = false
        rw [hi]
        rfl)
  have hside (e : E) (i : Fin (k+2)) :
      (side k i = 1 → q e i ∈ X) ∧ (side k i = 0 → q e i ∈ Y) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [q] using ha e
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [q, side_last, Fin.succ_last] using hb e
      · exact hmid e _
  refine ⟨q, ?_, ?_, ?_, ?_, hside, ?_⟩
  · intro e; simp [q]
  · intro e; simp [q]
  · simpa only [q, sequence_internal] using u.injective
  · intro e i
    simpa only [q, sequence_internal] using huZ (e,i)
  · intro e i
    have hi := side_lt (k := k) i.castSucc
    have hj := side_lt (k := k) i.succ
    have hne := side_step_ne i
    by_cases h1 : side k i.castSucc = 1
    · have h0 : side k i.succ = 0 := by omega
      exact hcomplete _ ((hside e i.castSucc).1 h1) _ ((hside e i.succ).2 h0)
    · have h0 : side k i.castSucc = 0 := by omega
      have h1' : side k i.succ = 1 := by omega
      exact hRsymm.symm _ _ (hcomplete _ ((hside e i.succ).1 h1') _ ((hside e i.castSucc).2 h0))

end Erdos571.AlternatingReservoir8
