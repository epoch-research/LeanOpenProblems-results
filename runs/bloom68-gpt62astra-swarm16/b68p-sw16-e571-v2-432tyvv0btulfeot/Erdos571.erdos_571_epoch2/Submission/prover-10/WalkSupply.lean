import FormalConjecturesUtil

/-! # Greedy supply of injective walk words -/

namespace Erdos571.Low

/-- A walk of `k` edges, recorded as its `k + 1` consecutive vertices. -/
abbrev Raw {V : Type*} (G : SimpleGraph V) (k : ℕ) :=
  {p : Fin (k + 1) → V // ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)}

/-- A walk word with its first and last vertices prescribed. -/
abbrev Fixed {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y : V) :=
  {p : Fin (k + 1) → V // p 0 = x ∧ p (Fin.last k) = y ∧
    ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)}

variable {V : Type*} (G : SimpleGraph V)

private abbrev InjRaw (j : ℕ) := {p : Raw G j // Function.Injective p.val}

private def extend {j : ℕ} (p : InjRaw G j) (v : V)
    (ha : G.Adj (p.1.1 (Fin.last j)) v) (hv : v ∉ Set.range p.1.1) : InjRaw G (j + 1) := by
  refine ⟨⟨Fin.snoc p.1.1 v, ?_⟩, Fin.snoc_injective_of_injective p.2 hv⟩
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using ha
  | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using p.1.2 i

open Finset

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

open scoped Classical in
/-- The possible extensions of distinct words are disjoint, and at most `j + 1`
vertices are forbidden when extending a word of `j` edges. -/
private theorem card_step (j d : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card (InjRaw G j) * (d - (j + 1)) ≤ Fintype.card (InjRaw G (j + 1)) := by
  let seen (p : InjRaw G j) := univ.image p.1.1
  let fresh (p : InjRaw G j) := G.neighborFinset (p.1.1 (Fin.last j)) \ seen p
  have enough (p : InjRaw G j) : d - (j + 1) ≤ (fresh p).card := by
    have hs : (seen p).card ≤ j + 1 := by
      simpa only [seen, card_univ, Fintype.card_fin] using
        (card_image_le (s := univ) (f := p.1.1))
    have hd : d ≤ (G.neighborFinset (p.1.1 (Fin.last j))).card := hmin _
    exact (tsub_le_tsub hd hs).trans (le_card_sdiff _ _)
  let grow (z : (p : InjRaw G j) × ↥(fresh p)) : InjRaw G (j + 1) :=
    extend G z.1 z.2.1 ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp z.2.2).1) (by
      rintro ⟨i, hi⟩
      exact (mem_sdiff.mp z.2.2).2 (mem_image.mpr ⟨i, mem_univ i, hi⟩))
  have hg : Function.Injective grow := by
    rintro ⟨p, v⟩ ⟨q, w⟩ h
    have hw : (Fin.snoc p.1.1 v.1 : Fin (j + 1 + 1) → V) = Fin.snoc q.1.1 w.1 :=
      congrArg (fun r : InjRaw G (j + 1) ↦ r.1.1) h
    obtain ⟨hp, hv⟩ := Fin.snoc_inj.mp hw
    have he : p = q := Subtype.ext (Subtype.ext hp)
    subst q
    have hvw : v = w := Subtype.ext hv
    subst w
    rfl
  calc
    _ = ∑ _p : InjRaw G j, (d - (j + 1)) := by simp
    _ ≤ ∑ p : InjRaw G j, (fresh p).card := sum_le_sum fun p _ ↦ enough p
    _ = Fintype.card ((p : InjRaw G j) × ↥(fresh p)) := by simp
    _ ≤ _ := Fintype.card_le_of_injective grow hg

open scoped Classical in
/-- A graph of minimum degree at least `d` has at least `|V| * (d - k)^k`
injective walk words of length `k`. -/
theorem card_raw_inj_ge (k d : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card V * (d - k) ^ k ≤ Fintype.card {p : Raw G k // Function.Injective p.val} := by
  induction k with
  | zero =>
    let singleton (v : V) : InjRaw G 0 :=
      ⟨⟨fun _ ↦ v, fun i ↦ Fin.elim0 i⟩, fun i j _ ↦ @Subsingleton.elim (Fin 1) _ i j⟩
    have hi : Function.Injective singleton := fun _ _ h ↦
      congrArg (fun p : InjRaw G 0 ↦ p.1.1 0) h
    simpa only [pow_zero, mul_one] using Fintype.card_le_of_injective singleton hi
  | succ k ih =>
    have hd : d - (k + 1) ≤ d - k := Nat.sub_le_sub_left (Nat.le_succ k) d
    calc
      _ = (Fintype.card V * (d - (k + 1)) ^ k) * (d - (k + 1)) := by
        rw [pow_succ, Nat.mul_assoc]
      _ ≤ Fintype.card (InjRaw G k) * (d - (k + 1)) := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd k)).trans ih)
      _ ≤ _ := card_step G k d hmin

end Erdos571.Low
