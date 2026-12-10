import Submission.Upper.Anchored.Fixed

/-! # The heavy-pair configuration, for every quotient and remainder

This is the target-specific embedding lemma. It is stated directly for an
arbitrary finite properly two-coloured old graph; taking the old graph complete
bipartite gives manuscript Lemma 3. The unified ranked-tree layout includes all
four cases, including remainder zero. No embedding principle is assumed.
-/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths

variable {V W : Type*} [Fintype V] [Fintype W] {J : SimpleGraph V}
    {c : J.Coloring (Fin 2)} {G : SimpleGraph W} [DecidableRel G.Adj]
    {m ell Q h : ℕ}

/-- A generous branching constant, uniform over `ell ≤ m` and every remainder. -/
noncomputable def branching (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m : ℕ) : ℕ :=
  2 * m + Fintype.card V + Fintype.card (OrientedEdge J c) * m + 1

/-- A direct, injective all-length heavy-configuration embedding. The X and Y
choices and all rich-path lifts are performed with finite greedy lemmas. -/
theorem heavy_configuration_contains_Bm (he : 2 ≤ ell) (hem : ell ≤ m)
    (hQ : branching J c m ≤ Q) (v z : W) (X Y : Finset W)
    (hz : z ∈ X) (hX : ∀ x ∈ X, G.Adj v x)
    (hXY : Disjoint Y (insert v X))
    (hXcard : Fintype.card (BmVertex J c m) + 1 ≤ X.card)
    (hYcard : Fintype.card (BmVertex J c m) + Q ≤ Y.card)
    (hrich : ∀ x ∈ X, ∀ y ∈ Y, Rich G ell h x y)
    (T : RootedTreeEmbedding G Q ell z (Y : Set W))
    (havoid : ∀ w, T.vertex w ∉ insert v (X.erase z))
    (hh : Fintype.card (BmVertex J c m) + Fintype.card (OrientedEdge J c) * m < h) :
    Bm J c m ⊑ G := by
  let q := m / ell
  let r := m % ell
  have hlpos : 0 < ell := by omega
  have hr : r < ell := Nat.mod_lt _ hlpos
  have hq : 1 ≤ q := Nat.div_pos hem hlpos
  have hm : m = q * ell + r := by
    have hm' := Nat.mod_add_div m ell
    dsimp [q, r]
    nlinarith
  have hm0 : 1 ≤ m := by omega
  have hql : q * ell ≤ m := by omega
  have hsmall : Fintype.card (TailTree J c ell r) < Q := by
    have ht := TailTree.card_le (J := J) (c := c) hem hr
    dsimp [branching] at hQ
    omega
  obtain ⟨t, hti, htroot, htrange, htleaves, htadj⟩ := embed_ranked_in_tree T
    (TailTree.root hr) (TailTree.parent he hr) TailTree.depth
    (TailTree.depth_root hr) (TailTree.depth_zero hr) (TailTree.parent_depth he hr)
    (TailTree.depth_le hr) hsmall
  have htavoid (a : TailTree J c ell r) : t a ∉ insert v (X.erase z) := by
    obtain ⟨w, hw⟩ := htrange a
    simpa only [hw] using havoid w
  obtain ⟨x, hxrange⟩ := Function.Embedding.exists_of_card_le_finset
    (α := BmVertex J c m) (s := X.erase z) (by rw [Finset.card_erase_of_mem hz]; omega)
  have hx (a : BmVertex J c m) : x a ∈ X.erase z := hxrange ⟨a, rfl⟩
  let Z : Finset W := Finset.univ.image t
  have hZ : Z.card < Q := by
    simpa only [Z, Finset.card_image_of_injective _ hti, Finset.card_univ] using hsmall
  have hYfresh : Fintype.card (BmVertex J c m) ≤ (Y \ Z).card := by
    have hb := Finset.le_card_sdiff Z Y
    omega
  obtain ⟨y, hyrange⟩ := Function.Embedding.exists_of_card_le_finset hYfresh
  have hy (a : BmVertex J c m) : y a ∈ Y \ Z := hyrange ⟨a, rfl⟩
  have hxX (a : BmVertex J c m) : x a ∈ X := (Finset.mem_erase.mp (hx a)).2
  have hyY (a : BmVertex J c m) : y a ∈ Y := (Finset.mem_sdiff.mp (hy a)).1
  have htZ (a : TailTree J c ell r) : t a ∈ Z := Finset.mem_image_of_mem t (Finset.mem_univ a)
  have hvx (a : BmVertex J c m) : v ≠ x a := (hX (x a) (hxX a)).ne
  have hvi (a : TailTree J c ell r) : v ≠ t a := by
    intro hvt
    exact htavoid a (Finset.mem_insert.mpr (Or.inl hvt.symm))
  have hvy (a : BmVertex J c m) : v ≠ y a := by
    intro hvy
    exact Finset.disjoint_left.mp hXY (hyY a) (Finset.mem_insert.mpr (Or.inl hvy.symm))
  have htx (a : TailTree J c ell r) (b : BmVertex J c m) : t a ≠ x b := by
    intro hab
    exact htavoid a (Finset.mem_insert_of_mem (hab.symm ▸ hx b))
  have hty (a : TailTree J c ell r) (b : BmVertex J c m) : t a ≠ y b := by
    intro hab
    exact (Finset.mem_sdiff.mp (hy b)).2 (hab ▸ htZ a)
  have hxy (a b : BmVertex J c m) : x a ≠ y b := by
    intro hab
    exact Finset.disjoint_left.mp hXY (hyY b) (Finset.mem_insert_of_mem (hab ▸ hxX a))
  let D : LinkLayout (Bm J c m) ell (OrientedEdge J c × Fin q) := Blocks.layout hm0 hql hlpos
  let f : D.fixed → W := fun a => Blocks.evaluate v t x y (Blocks.place he hr hm a.val)
  have hfi : Function.Injective f :=
    (Blocks.evaluate_injective v t x y hti x.injective y.injective hvi hvx hvy htx hty hxy).comp
      ((Blocks.place_injective he hr hm).comp Subtype.val_injective)
  apply D.isContained f hfi
  · intro a b hab
    exact Blocks.fixed_edge_image he hr hm hq v t x y htadj
      (fun a => (hX (x a) (hxX a)).symm) a.val b.val a.property b.property hab
  · intro ej
    have hs := Blocks.multiple_side he hr hm hq v t x y X Y hxX hyY htleaves
      ej.1 ej.2.val (by omega)
    have ht := Blocks.multiple_side he hr hm hq v t x y X Y hxX hyY htleaves
      ej.1 (ej.2.val + 1) (by omega)
    dsimp only at hs ht
    change Rich G ell h
      (Blocks.evaluate v t x y (Blocks.place he hr hm (Blocks.link hm0 hql ej 0)))
      (Blocks.evaluate v t x y (Blocks.place he hr hm (Blocks.link hm0 hql ej (Fin.last ell))))
    have hstart : Blocks.link hm0 hql ej 0 =
        pathVertex ej.1 ⟨ej.2.val * ell, by
          have hmul := Nat.mul_le_mul_right ell (show ej.2.val ≤ q by omega); omega⟩ := by
      unfold Blocks.link
      congr 1
    have hfinish : Blocks.link hm0 hql ej (Fin.last ell) =
        pathVertex ej.1 ⟨(ej.2.val + 1) * ell, by
          have hmul := Nat.mul_le_mul_right ell (show ej.2.val + 1 ≤ q by omega); omega⟩ := by
      unfold Blocks.link
      congr 1 <;> simp [Nat.add_mul]
    rw [hstart, hfinish]
    by_cases ho : (q - ej.2.val) % 2 = 1
    · exact hrich _ (hs.1 ho) _ (ht.2 (by omega))
    · exact (hrich _ (ht.1 (by omega)) _ (hs.2 ho)).symm
  · have hfixed : D.fixed.card ≤ Fintype.card (BmVertex J c m) := Finset.card_le_univ _
    have hblock : q * (ell - 1) ≤ m :=
      (Nat.mul_le_mul_left q (Nat.sub_le ell 1)).trans hql
    have hprod : Fintype.card (OrientedEdge J c × Fin q) * (ell - 1) ≤
        Fintype.card (OrientedEdge J c) * m := by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using
        Nat.mul_le_mul_left (Fintype.card (OrientedEdge J c)) hblock
    omega

end Erdos571Proof.Anchored
