import FormalConjecturesUtil

/-! Cardinal induction on trees starting at an edge. -/

namespace Queue548
open SimpleGraph

universe u

open scoped Classical in
/-- A tree on `m` vertices is obtained from a single edge by `m-2` additions of a leaf.
Hence an arrangement count which loses at most `loss` per addition meets this lower bound. -/
theorem tree_leaf_bound (score : ∀ {A : Type u} [Fintype A], SimpleGraph A → ℕ)
    (base loss : ℕ)
    (hbase : ∀ {A : Type u} [Fintype A] (T : SimpleGraph A), T.IsTree →
      Fintype.card A = 2 → base ≤ score T)
    (hstep : ∀ {A : Type u} [Fintype A] (T : SimpleGraph A),
      T.IsTree → 3 ≤ Fintype.card A → ∀ v : A, T.degree v = 1 →
      score (T.induce ({v}ᶜ : Set A)) ≤ score T + loss)
    {A : Type u} [Fintype A] (T : SimpleGraph A) (hT : T.IsTree) (hA : 2 ≤ Fintype.card A) :
    base ≤ score T + (Fintype.card A - 2) * loss := by
  classical
  suffices h : ∀ m, ∀ (B : Type u) [Fintype B] (S : SimpleGraph B), S.IsTree →
      Fintype.card B = m → 2 ≤ m → base ≤ score S + (m-2)*loss by
    exact h _ A T hT rfl hA
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => _
  intro B hB S hS hm h2
  by_cases h : m = 2
  · simpa [h] using hbase S hS (hm.trans h)
  have h3 : 3 ≤ m := by omega
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := hS.exists_vert_degree_one_of_nontrivial
  let C : Set B := {v}ᶜ
  have hC : Fintype.card C = m-1 := by
    dsimp [C]
    rw [Fintype.card_compl_set]
    simp [hm]
  have hsmall : (S.induce C).IsTree :=
    ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hv, hS.isAcyclic.induce C⟩
  have hi := ih (m-1) (by omega) C (S.induce C) hsmall hC (by omega)
  have hs : score (S.induce C) ≤ score S + loss := hstep S hS (by omega) v hv
  have he : m - 2 = (m - 1 - 2) + 1 := by omega
  calc base ≤ score (S.induce C) + (m-1-2)*loss := hi
       _ ≤ (score S + loss) + (m-1-2)*loss := Nat.add_le_add_right hs _
       _ = score S + (m-2)*loss := by rw [he, Nat.add_mul]; omega

/-- Convert the edge hypothesis of the problem into the strict count surplus. -/
theorem seed_gt_losses {n k e : ℕ} (hk : 0 < k) (hn : 0 < n)
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (e : ℚ)) :
    (k - 1) * n.factorial < 2 * e * (n - 1).factorial := by
  have h : (k - 1) * n < 2 * e := by
    have h' : ((k - 1 : ℕ) : ℚ) * n < 2 * (e : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
    exact_mod_cast h'
  have hF : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  rw [hF, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos _)

/-- The degenerate (`k = 0`) instance needs no counting. -/
theorem singleton_copy {n : ℕ} (hn : 1 ≤ n) (T : SimpleGraph (Fin 1))
    (G : SimpleGraph (Fin n)) : T.IsContained G := by
  have y : Fin n := ⟨0, by omega⟩
  refine ⟨⟨⟨fun _ ↦ y, ?_⟩, ?_⟩⟩
  · intro a b hab
    exact (hab.ne (Subsingleton.elim _ _)).elim
  · intro a b _
    exact Subsingleton.elim _ _

end Queue548
