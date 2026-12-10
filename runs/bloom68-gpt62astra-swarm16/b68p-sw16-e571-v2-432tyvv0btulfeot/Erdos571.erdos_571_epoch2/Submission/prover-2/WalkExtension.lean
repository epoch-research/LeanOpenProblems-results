import FormalConjecturesUtil

/-! # Segments and extensions of walk words -/

namespace Erdos571.LowSeg

/-- A walk of length `k`, represented by its consecutive vertices. -/
abbrev W {V : Type*} (G : SimpleGraph V) (k : ℕ) :=
  {p : Fin (k + 1) → V // ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)}

/-- A walk word with prescribed endpoints. -/
abbrev PW {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) :=
  {p : Fin (k + 1) → V // p 0 = u ∧ p (Fin.last k) = v ∧
    ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)}

/-- Walks with just their initial vertex prescribed. -/
abbrev Start {V : Type*} (G : SimpleGraph V) (a : ℕ) (x : V) :=
  {p : W G a // p.val 0 = x}

variable {V : Type*} (G : SimpleGraph V) {k : ℕ}

/-- Include the positions of `[i,j]` into the full word. -/
def segmentIndex (i j : Fin (k + 1)) (hij : i ≤ j) (t : Fin (j.val - i.val + 1)) : Fin (k + 1) :=
  ⟨i.val + t.val, by omega⟩

@[simp] theorem segmentIndex_zero (i j : Fin (k + 1)) (hij : i ≤ j) :
    segmentIndex i j hij 0 = i := Fin.ext (Nat.add_zero _)

@[simp] theorem segmentIndex_last (i j : Fin (k + 1)) (hij : i ≤ j) :
    segmentIndex i j hij (Fin.last _) = j := by
  apply Fin.ext
  change i.val + (j.val - i.val) = j.val
  omega

theorem segmentIndex_injective (i j : Fin (k + 1)) (hij : i ≤ j) :
    Function.Injective (segmentIndex i j hij) := fun _ _ h ↦
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Restrict a word to a closed interval of positions, keeping both endpoints. -/
def segment (p : W G k) (i j : Fin (k + 1)) (hij : i ≤ j) :
    PW G (j.val - i.val) (p.val i) (p.val j) :=
  ⟨fun t ↦ p.val (segmentIndex i j hij t), by simp, by simp,
    fun t ↦ p.property ⟨i.val + t.val, by omega⟩⟩

@[simp] theorem segment_apply (p : W G k) (i j : Fin (k + 1)) (hij : i ≤ j)
    (t : Fin (j.val - i.val + 1)) :
    (segment G p i j hij).val t = p.val (segmentIndex i j hij t) := rfl

theorem segment_injective (p : W G k) (i j : Fin (k + 1)) (hij : i ≤ j)
    (hp : Function.Injective p.val) : Function.Injective (segment G p i j hij).val :=
  hp.comp (segmentIndex_injective i j hij)

/-- Reverse a walk, using symmetry of adjacency. -/
def reverse (p : W G k) : W G k :=
  ⟨fun t ↦ p.val t.rev, fun t ↦ by
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.property t.rev).symm⟩

@[simp] theorem reverse_apply (p : W G k) (t : Fin (k + 1)) :
    (reverse G p).val t = p.val t.rev := rfl

@[simp] theorem reverse_reverse (p : W G k) : reverse G (reverse G p) = p := by
  apply Subtype.ext
  funext t
  simp

/-- Read the prefix backwards, so that its known endpoint becomes the start. -/
def reversePrefix (p : W G k) (i : Fin (k + 1)) : Start G i.val (p.val i) :=
  let pref : W G i.val :=
    ⟨fun t ↦ p.val ⟨t.val, by omega⟩, fun t ↦ p.property ⟨t.val, by omega⟩⟩
  ⟨reverse G pref, by rw [reverse_apply, Fin.rev_zero]; rfl⟩

@[simp] theorem reversePrefix_apply (p : W G k) (i : Fin (k + 1)) (t : Fin (i.val + 1)) :
    (reversePrefix G p i).val.val t = p.val ⟨i.val - t.val, by omega⟩ := by
  apply congrArg p.val
  apply Fin.ext
  change i.val + 1 - (t.val + 1) = i.val - t.val
  omega

/-- The suffix beginning at `j`, as a word with known start. -/
def suffix (p : W G k) (j : Fin (k + 1)) : Start G (k - j.val) (p.val j) :=
  let q := segment G p j (Fin.last k) (Fin.le_last j)
  ⟨⟨q.val, q.property.2.2⟩, q.property.1⟩

@[simp] theorem suffix_apply (p : W G k) (j : Fin (k + 1)) (t : Fin (k - j.val + 1)) :
    (suffix G p j).val.val t = p.val ⟨j.val + t.val, by omega⟩ := rfl

/-- Split a walk at two marked vertices. Both outer parts point away from the marks. -/
def segmentPieces (i j : Fin (k + 1)) (hij : i ≤ j) (x y : V)
    (p : {p : W G k // p.val i = x ∧ p.val j = y}) :
    PW G (j.val - i.val) x y × Start G i.val x × Start G (k - j.val) y :=
  let m := segment G p.val i j hij
  let l := reversePrefix G p.val i
  let r := suffix G p.val j
  (⟨m.val, m.property.1.trans p.property.1, m.property.2.1.trans p.property.2,
    m.property.2.2⟩, ⟨l.val, l.property.trans p.property.1⟩, ⟨r.val, r.property.trans p.property.2⟩)

/-- Each position can be read back from at least one of the three pieces. -/
theorem segmentPieces_injective (i j : Fin (k + 1)) (hij : i ≤ j) (x y : V) :
    Function.Injective (segmentPieces G i j hij x y) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  funext r
  by_cases hri : r.val ≤ i.val
  · let t : Fin (i.val + 1) := ⟨i.val - r.val, by omega⟩
    have ht : (⟨i.val - t.val, by omega⟩ : Fin (k + 1)) = r := Fin.ext (by dsimp [t]; omega)
    simpa only [segmentPieces, reversePrefix_apply, ht] using
      congrArg (fun z ↦ z.2.1.val.val t) h
  by_cases hrj : r.val ≤ j.val
  · let t : Fin (j.val - i.val + 1) := ⟨r.val - i.val, by omega⟩
    have ht : segmentIndex i j hij t = r := by
      apply Fin.ext
      change i.val + (r.val - i.val) = r.val
      omega
    simpa only [segmentPieces, segment_apply, ht] using congrArg (fun z ↦ z.1.val t) h
  · let t : Fin (k - j.val + 1) := ⟨r.val - j.val, by omega⟩
    have ht : (⟨j.val + t.val, by omega⟩ : Fin (k + 1)) = r := Fin.ext (by dsimp [t]; omega)
    simpa only [segmentPieces, suffix_apply, ht] using congrArg (fun z ↦ z.2.2.val.val t) h

/-- Remove the first step, recording the neighbor that starts the remaining word. -/
private def nextAndTail {a : ℕ} {x : V} (p : Start G (a + 1) x) :
    (u : G.neighborSet x) × Start G a u.val := by
  let v := p.val.val (0 : Fin (a + 1)).succ
  refine ⟨⟨v, ?_⟩, ⟨⟨fun t ↦ p.val.val t.succ, ?_⟩, rfl⟩⟩
  · change G.Adj x (p.val.val (0 : Fin (a + 1)).succ)
    simpa only [Fin.castSucc_zero, p.property] using p.val.property (0 : Fin (a + 1))
  · intro t
    exact p.val.property t.succ

private theorem nextAndTail_injective {a : ℕ} {x : V} :
    Function.Injective (nextAndTail G (a := a) (x := x)) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  funext t
  cases t using Fin.cases with
  | zero => exact p.property.trans q.property.symm
  | succ t => exact congrArg (fun z ↦ z.2.val.val t) h

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- With one vertex fixed at the start there are at most `D` choices for each step. -/
theorem card_raw_start_le (a D : ℕ) (hmax : ∀ v, G.degree v ≤ D) (x : V) :
    Fintype.card (Start G a x) ≤ D ^ a := by
  induction a generalizing x with
  | zero =>
    let f : Start G 0 x → Unit := fun _ ↦ ()
    have hf : Function.Injective f := by
      intro p q _
      apply Subtype.ext
      apply Subtype.ext
      funext t
      rw [show t = 0 from Fin.ext (by omega)]
      exact p.property.trans q.property.symm
    simpa only [Fintype.card_unit, pow_zero] using Fintype.card_le_of_injective f hf
  | succ a ih =>
    calc
      Fintype.card (Start G (a + 1) x)
          ≤ Fintype.card ((u : G.neighborSet x) × Start G a u.val) :=
        Fintype.card_le_of_injective _ (nextAndTail_injective G)
      _ = ∑ u : G.neighborSet x, Fintype.card (Start G a u.val) := Fintype.card_sigma
      _ ≤ ∑ _u : G.neighborSet x, D ^ a := Finset.sum_le_sum fun u _ ↦ ih u.val
      _ = G.degree x * D ^ a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
          SimpleGraph.card_neighborSet_eq_degree]
      _ ≤ D * D ^ a := Nat.mul_le_mul_right _ (hmax x)
      _ = D ^ (a + 1) := (pow_succ' D a).symm

/-- The same one-sided count for a prescribed *last* vertex, by reversing the word. -/
theorem card_raw_end_le (a D : ℕ) (hmax : ∀ v, G.degree v ≤ D) (x : V) :
    Fintype.card {p : W G a // p.val (Fin.last a) = x} ≤ D ^ a := by
  let f (p : {p : W G a // p.val (Fin.last a) = x}) : Start G a x :=
    ⟨reverse G p.val, by simpa only [reverse_apply, Fin.rev_zero] using p.property⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    simpa only [f, reverse_reverse] using congrArg (fun r : Start G a x ↦ reverse G r.val) h
  exact (Fintype.card_le_of_injective f hf).trans (card_raw_start_le G a D hmax x)

/-- Count the fixed-endpoint segments between `i` and `j`; for each such segment
there are at most `D` choices per step outside it. -/
theorem card_raw_segment_ends_le (k D : ℕ) (i j : Fin (k + 1)) (hij : i < j)
    (hmax : ∀ v, G.degree v ≤ D) (x y : V) :
    Fintype.card {p : W G k // p.val i = x ∧ p.val j = y} ≤
      Fintype.card (PW G (j.val - i.val) x y) * D ^ (k - (j.val - i.val)) := by
  calc
    _ ≤ Fintype.card (PW G (j.val - i.val) x y × Start G i.val x × Start G (k - j.val) y) :=
      Fintype.card_le_of_injective _ (segmentPieces_injective G i j hij.le x y)
    _ ≤ Fintype.card (PW G (j.val - i.val) x y) * (D ^ i.val * D ^ (k - j.val)) := by
      simp only [Fintype.card_prod]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_raw_start_le G _ D hmax x)
        (card_raw_start_le G _ D hmax y))
    _ = _ := by rw [← pow_add, show i.val + (k - j.val) = k - (j.val - i.val) by omega]

end Erdos571.LowSeg
