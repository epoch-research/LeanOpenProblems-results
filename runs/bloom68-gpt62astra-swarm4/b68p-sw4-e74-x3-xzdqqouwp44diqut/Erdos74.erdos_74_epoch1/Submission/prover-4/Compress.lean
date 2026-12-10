import Submission.Cert

/-!
Given a small certificate that a graph is not bipartite, we can branch on the
first edge of that certificate to be deleted. Iteration gives a small
certificate that even `k` deleted edges do not suffice.
-/

namespace Erdos74
open SimpleGraph
universe u
variable {V : Type u}

/-- Maximum number of vertices in the certificate tree. -/
def witnessBound : ℕ → ℕ → ℕ → ℕ
  | m, r, 0 => certBound m r
  | m, r, k+1 => certBound m r + certBound m r * certBound m r * witnessBound (m+2) r k

private theorem good_few {G : SimpleGraph V} {U : Set V} {c : V → Bool}
    (h : GoodOn G U c) (k : ℕ) : FewOn G U k :=
  ⟨c, ∅, by simp, fun _ _ hv hw ha he => False.elim (h hv hw ha he)⟩

private theorem good_of_few_zero {G : SimpleGraph V} {U : Set V}
    (h : FewOn G U 0) : ∃ c, GoodOn G U c := by
  obtain ⟨c, bad, hcard, hf⟩ := h
  have hb := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst bad
  exact ⟨c, fun _ _ hv hw ha he => Finset.notMem_empty _ (hf hv hw ha he)⟩

private theorem small_cert (k m r : ℕ) (G : SimpleGraph V) (U : Set V) (X : Finset V)
    (hm : X.card ≤ m) (hdom : U ⊆ ballN G X r) (h : ¬ FewOn G U k) :
    ∃ W : Finset V, W.card ≤ witnessBound m r k ∧ ¬ FewOn G (W : Set V) k := by
  classical
  induction k generalizing m G X with
  | zero =>
    obtain ⟨T, hT, hn⟩ := nonbip_cert X hm hdom (by rintro ⟨c, hc⟩; exact h (good_few hc 0))
    exact ⟨T, hT, fun hf => hn (good_of_few_zero hf)⟩
  | succ k ih =>
    obtain ⟨T, hT, hn⟩ := nonbip_cert X hm hdom (by rintro ⟨c, hc⟩; exact h (good_few hc (k+1)))
    let H (p : V × V) := G.deleteEdges {s(p.1,p.2)}
    have hnext (p : V × V) : ¬ FewOn (H p) U k := by
      rintro ⟨c, bad, hcard, hf⟩
      apply h
      refine ⟨c, insert s(p.1,p.2) bad, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro v w hv hw ha heq
      by_cases he : s(v,w) = s(p.1,p.2)
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem (hf hv hw (deleteEdges_adj.mpr ⟨ha, he⟩) heq)
    have hrec (p : V × V) := ih (m := m+2) (G := H p) (X := insert p.1 (insert p.2 X))
      (by have := Finset.card_insert_le p.2 X; have := Finset.card_insert_le p.1 (insert p.2 X); omega)
      (hdom.trans (ballN_del_single X r p.1 p.2)) (hnext p)
    choose W hW hnW using hrec
    let Q := T ×ˢ T
    let S := T ∪ Q.biUnion W
    have hST : T ⊆ S := Finset.subset_union_left
    have hSW (p : V × V) (hp : p ∈ Q) : W p ⊆ S :=
      fun _ hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hw⟩)
    refine ⟨S, ?_, ?_⟩
    · have hQ : Q.card ≤ certBound m r * certBound m r := by simpa [Q] using Nat.mul_le_mul hT hT
      have hUnion := Finset.card_biUnion_le_card_mul Q W _ fun p _ => hW p
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add hT (hUnion.trans (Nat.mul_le_mul_right _ hQ)))
    · rintro ⟨c, bad, hcard, hf⟩
      have hex : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b ∧ c a = c b := by
        by_contra! hnone
        exact hn ⟨c, fun _ _ ha hb hab => hnone _ ha _ hb hab⟩
      obtain ⟨a, ha, b, hb, hab, heq⟩ := hex
      have hp : (a,b) ∈ Q := Finset.mem_product.mpr ⟨ha, hb⟩
      have he : s(a,b) ∈ bad := hf (hST ha) (hST hb) hab heq
      apply hnW (a,b)
      refine ⟨c, bad.erase s(a,b), ?_, ?_⟩
      · rw [Finset.card_erase_of_mem he]; omega
      · intro v w hv hw hadj heq'
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hadj
        exact Finset.mem_erase.mpr ⟨hne, hf (hSW _ hp hv) (hSW _ hp hw) hadj heq'⟩

/-- A uniform bound on every sufficiently small set gives an exceptional set
of at most `2*k` vertices throughout the whole ball. -/
theorem compress {G : SimpleGraph V} {m r k : ℕ} (X : Finset V) (hm : X.card ≤ m)
    (hsmall : ∀ S : Finset V, S.card ≤ witnessBound m r k → FewOn G (S : Set V) k) :
    ∃ D' : Finset V, D'.card ≤ 2*k ∧ ∃ c : V → Bool, GoodOn G (ballN G X r \ (D' : Set V)) c := by
  apply fewOn_outside
  by_contra hb
  obtain ⟨W, hw, hn⟩ := small_cert k m r G _ X hm (fun _ h => h) hb
  exact hn (hsmall W hw)

end Erdos74
