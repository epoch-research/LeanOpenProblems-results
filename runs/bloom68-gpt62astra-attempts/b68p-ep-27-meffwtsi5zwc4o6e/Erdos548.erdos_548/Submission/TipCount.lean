import Submission.TipBase
import Submission.TipFinite
import Submission.TipSuccess
import Submission.TipFail
import Submission.TipRoot

/-!
# Counting leaf-scan records

Start from a single edge. On growing a leaf at `r`, each successful record
extends to a distinct record, and each failed record encodes a distinct word
permuting the entire host: reroot the current tree at `r` and distribute the
skipped lists among its child slots. Thus each leaf addition costs at most `n!`
of the initial `2m (n-1)!` records.
-/
namespace Erdos548.Tip
open SimpleGraph Finset

theorem record_bound {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V)
    [DecidableRel T.Adj] (G : SimpleGraph W) (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    2 * G.edgeSet.ncard * (Fintype.card W - 1).factorial ≤
      (Fintype.card V - 2) * (Fintype.card W).factorial + Nat.card (Rec T G) := by
  classical
  by_cases h₂ : Fintype.card V = 2
  · simpa only [h₂, Nat.sub_self, Nat.zero_mul, Nat.zero_add] using base_bound T G h₂
  have h₃ : 3 ≤ Fintype.card V := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨v, _, _, hv, _⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨p, hp, hun⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let S : Set V := {v}ᶜ
  let r : S := ⟨p, hp.ne.symm⟩
  have hr (x : V) : T.Adj v x ↔ x = r.val := ⟨hun x, fun he => he ▸ hp⟩
  have hS : (T.induce S).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce S⟩
  have hs : Fintype.card S = Fintype.card V - 1 := by
    dsimp only [S]; rw [Fintype.card_compl_set, Set.card_singleton]
  have hS₂ : 2 ≤ Fintype.card S := by omega
  have ih := record_bound (T.induce S) G hS hS₂
  obtain ⟨rt⟩ := exists_rooting (T.induce S) hS hS₂ r
  have hf := fail_bound G r rt
  let e := successEmbedding T G v r hr hT h₃
  have hg := Nat.card_le_card_of_injective e e.injective
  have hc : Nat.card (Rec (T.induce S) G) =
      Nat.card {a : Rec (T.induce S) G // Failed r a} +
      Nat.card {a : Rec (T.induce S) G // ¬ Failed r a} :=
    (Nat.card_congr (Equiv.sumCompl (Failed (G := G) r))).symm.trans Nat.card_sum
  have hstep : Nat.card (Rec (T.induce S) G) ≤ (Fintype.card W).factorial + Nat.card (Rec T G) := by
    rw [hc]
    exact Nat.add_le_add hf hg
  have hinc : Fintype.card V - 2 = (Fintype.card S - 2) + 1 := by omega
  rw [hinc, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  exact ih.trans (Nat.add_le_add_left hstep _)
termination_by Fintype.card V
decreasing_by classical exact Fintype.card_subtype_lt (x := v) (by simp)

/-- The count is positive at strict average degree greater than `|V(T)| - 2`. -/
theorem contained_of_density {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V)
    (G : SimpleGraph W) (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (h : (Fintype.card V - 2) * Fintype.card W < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  have hb := record_bound T G hT hV
  have hw : Fintype.card W = (Fintype.card W - 1) + 1 := by omega
  have hh : (Fintype.card W).factorial = Fintype.card W * (Fintype.card W - 1).factorial := by
    calc
      _ = ((Fintype.card W - 1) + 1).factorial := congrArg Nat.factorial hw
      _ = _ := by rw [Nat.factorial_succ, ← hw]
  rw [hh, ← Nat.mul_assoc] at hb
  have hpos := Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos (Fintype.card W - 1))
  have hne : Nonempty (Rec T G) := by
    by_contra! hn
    have : IsEmpty (Rec T G) := hn
    simp only [Nat.card_of_isEmpty, Nat.add_zero] at hb
    exact (Nat.not_lt_of_ge hb) hpos
  obtain ⟨a⟩ := hne
  exact ⟨a.f⟩

end Erdos548.Tip
