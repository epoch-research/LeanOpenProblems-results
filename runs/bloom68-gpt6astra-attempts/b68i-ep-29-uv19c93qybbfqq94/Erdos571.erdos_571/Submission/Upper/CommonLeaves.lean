import Submission.Upper.DenseLeaves

/-!
# A common-leaf tree for many rows

This is the incidence-counting and pigeonhole part of audit §1.4. A complete
`D`-ary tree whose leaves have large column degree contains a complete
`b`-ary subtree whose leaves are all related to many of the same rows. The
rows on the selected tree are removed explicitly. All constants are given in
a division-free finite inequality, suitable for later asymptotic specialization.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper

open Finset Function SimpleGraph CompleteTree

/-- The forbidden-subtree leaf threshold. -/
def leafThreshold (b D h : ℕ) : ℕ := h * (b - 1) * D ^ (h - 1)

/-- Rich columns in an already embedded complete tree supply a common-leaf
subtree and a row set disjoint from the **entire** selected tree. -/
theorem common_subtree_of_dense_columns {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b D h : ℕ) (hb : 1 ≤ b)
    (φ : (CompleteTree.graph D h).Copy G) (X : Finset V)
    (R : V → V → Prop) [DecidableRel R] (q : ℕ)
    (hcol : ∀ w : Fin h → Fin D, q ≤ (X.filter (fun x => R x (φ (leaf D h w)))).card)
    (hlarge : X.card * leafThreshold b D h < q * D ^ h) :
    ∃ (f : (CompleteTree.graph b h).Copy G) (X' : Finset V),
      X' ⊆ X ∧ (∀ x ∈ X', ∀ t, x ≠ f t) ∧
      (∀ x ∈ X', ∀ w, R x (f (leaf b h w))) ∧
      (∀ t, ∃ s, f t = φ s) ∧
      (∀ w, ∃ z, f (leaf b h w) = φ (leaf D h z)) ∧
      f (root b h) = φ (root D h) ∧
      q * D ^ h ≤ X.card * leafThreshold b D h +
        D ^ h * (size D h ^ size b h) * (X'.card + size b h) := by
  classical
  let Y : Finset (Fin h → Fin D) := univ
  let P : V → (Fin h → Fin D) → Prop := fun x w => R x (φ (leaf D h w))
  let A := X.filter (fun x => leafThreshold b D h < (Y.filter (P x)).card)
  have hY : Y.card = D ^ h := by simp [Y]
  have hmass : q * D ^ h ≤ X.card * leafThreshold b D h + A.card * D ^ h := by
    calc
      q * D ^ h = ∑ _w ∈ Y, q := by simp [hY, mul_comm]
      _ ≤ ∑ w ∈ Y, (X.filter (fun x => P x w)).card := sum_le_sum fun w _ => hcol w
      _ = ∑ x ∈ X, (Y.filter (P x)).card := (sum_row_eq_sum_column X Y P).symm
      _ ≤ X.card * leafThreshold b D h + A.card * Y.card :=
        sum_rows_le_threshold X Y P (leafThreshold b D h)
      _ = _ := by rw [hY]
  have hA : A.Nonempty := by
    by_contra hn
    have he : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp only [he, card_empty, zero_mul, add_zero] at hmass
    exact (not_lt_of_ge hmass) hlarge
  have htrees (a : A) : ∃ f : RootedEmbedding b D h,
      ∀ w : Fin h → Fin b, ∃ z ∈ Y.filter (P a.val),
        f.vertex (leaf b h w) = leaf D h z := by
    apply exists_embedding_of_dense b D h hb
    exact (mem_filter.mp a.property).2
  choose F hF using htrees
  let code (a : A) : Node b h → Node D h := (F a).vertex
  obtain ⟨a, ha⟩ := hA
  have : Nonempty A := ⟨⟨a, ha⟩⟩
  obtain ⟨a₀, _, hfiber⟩ := exists_large_fiber (univ : Finset A) code univ_nonempty
  let B := (univ : Finset A).filter (fun a => code a = code a₀)
  have hAB : A.card ≤ (size D h ^ size b h) * B.card := by
    simpa only [card_univ, Fintype.card_coe, Fintype.card_fun, card_node] using hfiber
  let X₀ : Finset V := B.image (fun a : A => a.val)
  have hX₀ : X₀.card = B.card := card_image_of_injective _ Subtype.val_injective
  let f := φ.comp (F a₀).toCopy
  let U := (univ : Finset (Node b h)).image f
  let X' := X₀ \ U
  have hU : U.card = size b h := by
    calc
      U.card = (univ : Finset (Node b h)).card :=
        card_image_of_injective _ (show Injective (fun t => f t) from f.injective)
      _ = size b h := by simp
  have hBbound : B.card ≤ X'.card + size b h := by
    have hi : (X₀ ∩ U).card ≤ U.card := card_le_card inter_subset_right
    have hc := card_sdiff_add_card_inter X₀ U
    change X'.card + (X₀ ∩ U).card = X₀.card at hc
    rw [hX₀] at hc
    rw [hU] at hi
    omega
  have hXX : X' ⊆ X := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    exact (mem_filter.mp a.property).1
  have hrel : ∀ x ∈ X', ∀ w, R x (f (leaf b h w)) := by
    intro x hx w
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    have he := congrFun (mem_filter.mp ha).2 (leaf b h w)
    obtain ⟨z, hz, hz'⟩ := hF a w
    change R a.val (φ ((F a₀).vertex (leaf b h w)))
    change (F a).vertex (leaf b h w) = (F a₀).vertex (leaf b h w) at he
    rw [← he, hz']
    exact (mem_filter.mp hz).2
  refine ⟨f, X', hXX, ?_, hrel, ?_, ?_, ?_, ?_⟩
  · intro x hx t he
    apply (mem_sdiff.mp hx).2
    exact mem_image.mpr ⟨t, mem_univ _, he.symm⟩
  · intro t
    exact ⟨(F a₀).vertex t, rfl⟩
  · intro w
    obtain ⟨z, _, he⟩ := hF a₀ w
    exact ⟨z, congrArg φ he⟩
  · exact congrArg φ (F a₀).root_eq
  · calc
      q * D ^ h ≤ X.card * leafThreshold b D h + A.card * D ^ h := hmass
      _ ≤ X.card * leafThreshold b D h +
          ((size D h ^ size b h) * B.card) * D ^ h :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hAB) _
      _ ≤ X.card * leafThreshold b D h +
          ((size D h ^ size b h) * (X'.card + size b h)) * D ^ h := by
        gcongr
      _ = _ := by ring

end Erdos571.Upper
