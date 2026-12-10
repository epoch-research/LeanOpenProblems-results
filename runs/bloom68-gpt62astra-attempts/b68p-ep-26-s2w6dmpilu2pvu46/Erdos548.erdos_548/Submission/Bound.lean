import Submission.Counts
import Submission.Pred
import Submission.TreeCut

/-!
# Bounds for the counts of failed rooted copies

At a prescribed dart the open interval between its ends is the interior word.
To join the components of a cut tree edge, we allocate disjoint segments of
this word. The stopped-prefix count bounds the failures by the two one-sided
counts. To pass from an edge root to a vertex root, each tail and order costs
at most one extra failure.
-/
namespace ES548
open SimpleGraph

private lemma edge_extends {V W : Type*} (G : SimpleGraph V) (T : SimpleGraph W) (u v : W)
    (a c : V) (i s : List V) (h : EdgeOK G T u v a c i) : RootOK G T u a (i ++ c :: s) := by
  obtain ⟨f, hu, _, hmem⟩ := h
  refine ⟨f, hu, fun x => ?_⟩
  rcases hmem x with hx | hx | hx
  · exact Or.inl hx
  · exact Or.inr (List.mem_append_right i (List.mem_cons.mpr (Or.inl hx)))
  · exact Or.inr (List.mem_append_left _ hx)

private lemma singleton_ok {V W : Type*} [Subsingleton W] (G : SimpleGraph V)
    (T : SimpleGraph W) (u : W) (a : V) (i : List V) : RootOK G T u a i := by
  let f : T →g G := ⟨fun _ => a, fun {x y} hxy => (hxy.ne (Subsingleton.elim x y)).elim⟩
  exact ⟨f.toCopy (Function.injective_of_subsingleton _), rfl, fun _ => Or.inl rfl⟩

universe w

/-- The edge-rooted and vertex-rooted failure budgets, with `m` counting tree vertices. -/
theorem rooted_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    ∀ {W : Type w} [Fintype W], Fintype.card W = m → ∀ (T : SimpleGraph W), T.IsTree →
      (∀ u v : W, T.Adj u v → bad G (EdgeOK G T u v) ≤ (m - 2) * budget V) ∧
      (∀ u : W, bad G (fun a _ i => RootOK G T u a i) ≤ (m - 1) * budget V) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ hm T hT
    have edge (u v : W) (huv : T.Adj u v) : bad G (EdgeOK G T u v) ≤ (m - 2) * budget V := by
      obtain ⟨S, hu, hv, hl, hr, cross⟩ := treeCut T hT huv
      let A := Fintype.card S
      let B := Fintype.card (Sᶜ : Set W)
      have ha : 0 < A := Fintype.card_pos_iff.mpr ⟨⟨u,hu⟩⟩
      have hb : 0 < B := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
      have hab : A + B = m := by
        simpa only [A, B, Fintype.card_sum, hm] using Fintype.card_congr (Equiv.Set.sumCompl S)
      have ihL := (ih A (by omega) (W := S) rfl (T.induce S) hl).2 ⟨u,hu⟩
      have ihR := (ih B (by omega) (W := (Sᶜ : Set W)) rfl (T.induce Sᶜ) hr).2 ⟨v,hv⟩
      calc
        _ ≤ _ := bad_split G (EdgeOK G T u v) (RootOK G (T.induce S) ⟨u,hu⟩)
          (RootOK G (T.induce Sᶜ) ⟨v,hv⟩) (by
            intro a b hab p s o hs
            exact glue G T hu hv cross hab hs)
        _ ≤ (A - 1) * budget V + (B - 1) * budget V := Nat.add_le_add ihL ihR
        _ = _ := by rw [← Nat.add_mul, show A - 1 + (B - 1) = m - 2 by omega]
    refine ⟨edge, fun u => ?_⟩
    rcases subsingleton_or_nontrivial W with hs | hn
    · rw [bad_all G _ (fun a _ i => singleton_ok G T u a i)]
      exact Nat.zero_le _
    · obtain ⟨v, hv⟩ := hT.connected.preconnected.exists_adj_of_nontrivial u
      have hm2 : 1 < m := hm ▸ Fintype.one_lt_card
      calc
        _ ≤ _ := bad_pred G (EdgeOK G T u v) (RootOK G T u) (edge_extends G T u v)
        _ ≤ (m - 2) * budget V + budget V := Nat.add_le_add_right (edge u v hv) _
        _ = _ := by rw [← Nat.succ_mul, show (m - 2).succ = m - 1 by omega]

/-- If there is no copy, all dart/order pairs fail the edge-rooted test. -/
theorem edge_bound_of_free {V W : Type*} [Fintype V] [Fintype W] [Nontrivial W]
    (G : SimpleGraph V) (T : SimpleGraph W) (hT : T.IsTree) (hfree : ¬ T.IsContained G) :
    2 * G.edgeSet.ncard ≤ (Fintype.card W - 2) * Fintype.card V := by
  classical
  let u : W := Classical.arbitrary W
  obtain ⟨v, hv⟩ := hT.connected.preconnected.exists_adj_of_nontrivial u
  have bound := ((rooted_bounds G (Fintype.card W) rfl T hT).1 u v hv)
  have none (a b : V) (i : List V) : ¬ EdgeOK G T u v a b i :=
    fun ⟨f, _⟩ => hfree ⟨f⟩
  rw [bad_none G _ none, budget, ← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.factorial_pos _)

end ES548
