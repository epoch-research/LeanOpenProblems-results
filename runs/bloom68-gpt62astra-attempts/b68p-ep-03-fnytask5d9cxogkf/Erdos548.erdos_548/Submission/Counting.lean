import Submission.Slots
import Submission.LeafExtension
import Submission.Transport
import Submission.BaseCounts
import Submission.ConfigFinite

/-! # Counting configurations on a tree

With one free list and a designated root there are at most `n!` configurations: from the
singleton root, each leaf addition retains exactly the configurations that pass its test.

With two free lists, start instead at an edge. On extending at `p`, the successful
configurations still correspond to those on the larger tree. The failed configurations inject
into the *single*-list count on the old tree rooted at `p`, hence cost at most `n!`.
There are `|S|-2` leaf additions following the initial edge. Starting with
`(# darts) * (n-1)!` configurations, some must remain if `# darts > (|S|-2)*n`.
-/

namespace Erdos548.Count

variable {R V : Type*} [Fintype R] [Fintype V] [Inhabited V] [DecidableEq R]
variable (T : SimpleGraph R) (G : SimpleGraph V)

/-- A one-free-list configuration grown from a root is encoded by a permutation of the host. -/
theorem single_bound (r : R) (S : Finset R) (ht : TreeOn T S) (hr : r ∈ S) :
    Nat.card (Config T G S (slots T S (some r)) false) ≤ (Fintype.card V).factorial := by
  refine rooted_induction T r (fun A ↦ Nat.card (Config T G A (slots T A (some r)) false) ≤
    (Fintype.card V).factorial) ?_ ?_ S ht hr
  · rw [slots_singleton, card_singleton]
  · intro A p x hA hrA hp hx hl ih
    have hnew : some r ≠ some x := fun e ↦ hx ((Option.some.inj e) ▸ hrA)
    have hold : some r = some p ∨ 0 < degIn T A p := by
      rcases eq_or_ne r p with e | hne
      · exact Or.inl (congrArg some e)
      · exact Or.inr (degIn_pos T hA (Finset.one_lt_card_iff.mpr ⟨r, p, hrA, hp, hne⟩) hp)
    rw [slots_insert T (some r) hp hx hl hnew hold,
      ← Nat.card_congr (leafEquiv T G A (slots T A (some r)) false p x hp hx
        (slots_notMem T _ hx) hl)]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ih

/-- A single extension of a nontrivial tree in the two-list count costs at most `n!`. -/
theorem extension_loss {S : Finset R} {p x : R} (ht : TreeOn T S) (hs : 2 ≤ S.card)
    (hp : p ∈ S) (hx : x ∉ S) (hl : ∀ v ∈ S, T.Adj x v ↔ v = p) :
    Nat.card (Config T G S (slots T S none) true) ≤
      Nat.card (Config T G (insert x S) (slots T (insert x S) none) true) +
        (Fintype.card V).factorial := by
  classical
  have hpos := degIn_pos T ht hs hp
  have he := leafEquiv T G S (slots T S none) true p x hp hx (slots_notMem T none hx) hl
  have fail := Finite.card_le_of_embedding (stopEmbedding T G S (slots T S none) p)
  rw [← slots_root T hp hpos] at fail
  have partition := Nat.card_congr (Equiv.sumCompl (fun c : Config T G S (slots T S none) true ↦
    Hit c p))
  rw [Nat.card_sum] at partition
  rw [slots_insert T none hp hx hl (by simp) (Or.inr hpos), ← partition]
  exact Nat.add_le_add (Nat.card_congr he).le (fail.trans (single_bound T G p S ht hp))

/-- Starting at an edge, the cumulative two-list loss is at most `(|S|-2)*n!`. -/
theorem double_bound (r : R) (S : Finset R) (ht : TreeOn T S) (hr : r ∈ S) (hs : 2 ≤ S.card) :
    Nat.card G.Dart * (Fintype.card V - 1).factorial ≤ Nat.card (Config T G S (slots T S none) true) +
      (S.card - 2) * (Fintype.card V).factorial := by
  refine rooted_induction T r (fun A ↦ 2 ≤ A.card →
    Nat.card G.Dart * (Fintype.card V - 1).factorial ≤ Nat.card (Config T G A (slots T A none) true)
      + (A.card - 2) * (Fintype.card V).factorial) ?_ ?_ S ht hr hs
  · simp
  · intro A p x hA _ hp hx hl ih _
    by_cases hA2 : 2 ≤ A.card
    · have old := ih hA2
      have loss := extension_loss T G hA hA2 hp hx hl
      rw [Finset.card_insert_of_notMem hx, show A.card + 1 - 2 = (A.card - 2) + 1 by omega,
        Nat.add_mul, Nat.one_mul]
      omega
    · have e : A = {p} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hp, fun v hv ↦ Finset.card_le_one_iff.mp (by omega) hv hp⟩
      subst A
      have ha := (hl p hp).mpr rfl
      rw [slots_edge T p x ha, card_edge T G p x ha.ne ha]
      exact Nat.le_add_right _ _

/-- The strict dart threshold guarantees that a full configuration survives. -/
theorem contained_of_dart_bound (ht : T.IsTree) (hR : 2 ≤ Fintype.card R)
    (h : (Fintype.card R - 2) * Fintype.card V < Nat.card G.Dart) : T.IsContained G := by
  obtain ⟨r⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have bound := double_bound T G r Finset.univ (treeOn_univ T ht) (Finset.mem_univ _) (by simpa)
  simp only [Finset.card_univ] at bound
  have strict := Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos (Fintype.card V - 1))
  rw [Nat.mul_assoc, Nat.mul_factorial_pred (Nat.ne_of_gt Fintype.card_pos)] at strict
  have hpos : 0 < Nat.card (Config T G Finset.univ (slots T Finset.univ none) true) := by omega
  obtain ⟨c⟩ := Finite.card_pos_iff.mp hpos
  exact contained_of_config T G c

end Erdos548.Count
