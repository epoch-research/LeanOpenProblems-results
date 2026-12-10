import Submission.RetirePeel

/-! # Moving eligible sets and retirement witnesses off an induced core -/

namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical
universe u

/-- Lifts a dense retirement with quantification over a set of eligible vertices
of an induced core.  Preconditions retain the number of eligible endpoints,
whereas the bounded number of neighbors of `S` pays for the bipartite piece. -/
theorem local_peel_from_dense
    (c : {T : Type u} → [Fintype T] → SimpleGraph T → ℕ)
    (hsplit : ∀ {T : Type u} [Fintype T] {K H : SimpleGraph T}, K ≤ H →
      c H ≤ c K + c (H \ K))
    (hmap : ∀ {T P : Type u} [Fintype T] [Fintype P] (K : SimpleGraph T) (f : T ↪ P),
      c (K.map f) = c K)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (S Q B : Finset V)
    (hSB : S ⊆ B) (hQB : Q ⊆ B)
    (hE : B.card ≤ 4 * (S ∩ Q).card) (hN : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ B)
    (d j b : ℕ)
    (dense : ∀ A : Finset (Q : Set V), Q.card ≤ 10 * A.card →
      ∃ X ⊆ A, Q.card ≤ d * X.card ∧
        ∃ J : SimpleGraph (Q : Set V), J ≤ G.induce (Q : Set V) ∧
          (∀ {v w}, v ∈ X → w ∈ X → (G.induce (Q : Set V)).Adj v w → J.Adj v w) ∧
          c J ≤ j * Q.card)
    (hb : ∀ (T : SimpleGraph (B : Set V)) (col : B → Bool),
      (∀ {v w}, T.Adj v w → col v ≠ col w) → c T ≤ b * B.card) :
    ∃ X ⊆ S, B.card ≤ (4 * d) * X.card ∧ ∃ H : SimpleGraph ((X : Set V)ᶜ : Set V),
      H ≤ G.induce (X : Set V)ᶜ ∧ c G ≤ c H + (j + b) * B.card := by
  classical
  let A := S.subtype (fun v ↦ v ∈ Q)
  have hac : A.card = (S ∩ Q).card := by
    rw [show A.card = (S.filter fun v ↦ v ∈ Q).card from Finset.card_subtype ..]
    congr 1
  have hqb := Finset.card_le_card hQB
  obtain ⟨Y, hYA, hmany, J, hJ, hcov, hcost⟩ := dense A (by rw [hac]; omega)
  let f : (Q : Set V) ↪ V := Function.Embedding.subtype _
  let X := Y.map f
  have hm {v : (Q : Set V)} : v.val ∈ X ↔ v ∈ Y := Finset.mem_map' f
  have hxs : X ⊆ S := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_subtype.mp (hYA hw))
  have hxq : X ⊆ Q := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  obtain ⟨H, hl, hc⟩ := retire_core_smaller c hsplit hmap G X Q B hxq (hxs.trans hSB)
    (fun v hv ↦ hN v (hxs hv)) J hJ (fun hv hw ha ↦ hcov (hm.mp hv) (hm.mp hw) ha) b hb
  refine ⟨X, hxs, ?_, H, hl, ?_⟩
  · rw [Finset.card_map, mul_assoc]
    exact hE.trans (Nat.mul_le_mul_left 4 ((Finset.card_le_card Finset.inter_subset_right).trans hmany))
  · rw [Nat.add_mul]
    have := Nat.mul_le_mul_left j hqb
    omega

/-- Vertex-retirement in a small Pósa block can pay for all of the block's
internal edges with singletons. -/
theorem local_peel_small
    (c : {T : Type u} → [Fintype T] → SimpleGraph T → ℕ)
    (hsplit : ∀ {T : Type u} [Fintype T] {K H : SimpleGraph T}, K ≤ H →
      c H ≤ c K + c (H \ K))
    (hmap : ∀ {T P : Type u} [Fintype T] [Fintype P] (K : SimpleGraph T) (f : T ↪ P),
      c (K.map f) = c K)
    (hcard : ∀ {T : Type u} [Fintype T] (K : SimpleGraph T), c K ≤ K.edgeFinset.card)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (S B : Finset V)
    (hSB : S ⊆ B) (hN : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ B) :
    ∃ H : SimpleGraph ((S : Set V)ᶜ : Set V), H ≤ G.induce (S : Set V)ᶜ ∧
      c G ≤ c H + B.card^2 := by
  classical
  -- Everything incident to S is contained in the induced graph on B. No
  -- bipartite oracle is needed for small blocks.
  let K := (G.induce (B : Set V)).spanningCoe
  have hK : K ≤ G := G.spanningCoe_induce_le _
  have hT : (G \ K).support ⊆ (S : Set V)ᶜ := by
    intro v ⟨w, ha⟩ hv
    exact ha.2 ⟨ha.1.ne, ⟨v, hSB hv⟩,⟨w, hN v hv w ha.1⟩, ha.1, rfl, rfl⟩
  let H := (G \ K).induce (S : Set V)ᶜ
  refine ⟨H, fun v w ha ↦ ha.1, ?_⟩
  have hh : c (G \ K) = c H := (congrArg _ ((G \ K).spanningCoe_induce_eq_self _ |>.2 hT)).symm.trans (hmap _ _)
  have hkc : c K = c (G.induce (B : Set V)) := hmap _ _
  have hk := hcard (G.induce (B : Set V))
  have hnum : (G.induce (B : Set V)).edgeFinset.card ≤ B.card^2 := by
    calc
      _ ≤ (Fintype.card (B : Set V)).choose 2 := (G.induce _).card_edgeFinset_le_card_choose_two
      _ ≤ _ := by simpa using (Nat.choose_le_pow B.card 2)
  have h := hsplit hK
  rw [hh, hkc] at h
  exact h.trans ((Nat.add_le_add_right (hk.trans hnum) _).trans_eq (Nat.add_comm _ _))

end Erdos184Aux
