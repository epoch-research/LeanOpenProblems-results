import Submission.W3Base

/-! # Padding a finite partial Latin relation

A label slice is a matching: both projections of its entries are injective.
Extend the resulting bijection between the two images to a permutation, but
flag only the original entries. No completion to a full Latin square is needed.
-/

namespace Erdos713.W3

variable {A B C X : Type*} {T : A → B → C → Prop}

/-- Any two coordinates of an entry determine its third coordinate. -/
structure PartialLatin (T : A → B → C → Prop) : Prop where
  row : ∀ ⦃i i' j k⦄, T i j k → T i' j k → i = i'
  col : ∀ ⦃i j j' k⦄, T i j k → T i j' k → j = j'
  label : ∀ ⦃i j k k'⦄, T i j k → T i j k' → k = k'

/-- Embed a finite sort into any `Fin q` large enough to hold it. -/
private noncomputable def embedFin (A : Type*) [Fintype A] {q : ℕ}
    (h : Fintype.card A ≤ q) : A ↪ Fin q :=
  (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h)

/-- Extend one label's partial bijection. `exists_extending_pair` matches the
ranges of two injections and extends across their complements. -/
private theorem extend_slice [Finite A] [Finite B] (hT : PartialLatin T)
    (ix : A ↪ X) (iy : B ↪ X) (k : C) :
    ∃ σ : Equiv.Perm X, ∀ i j, T i j k → σ (ix i) = iy j := by
  let E := {ij : A × B // T ij.1 ij.2 k}
  let l (p : E) := ix p.val.1
  let r (p : E) := iy p.val.2
  have hl : Function.Injective l := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ heq
    have hi : i = i' := ix.injective heq
    subst i'
    exact Subtype.ext (Prod.ext rfl (hT.col h h'))
  have hr : Function.Injective r := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ heq
    have hj : j = j' := iy.injective heq
    subst j'
    exact Subtype.ext (Prod.ext (hT.row h h') rfl)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair l r hl hr
  exact ⟨σ, fun i j h => hσ ⟨(i, j), h⟩⟩

/-- The flag is the image of the projection of entries onto (row, label). -/
private def active (ix : A ↪ X) (iz : C ↪ X) (T : A → B → C → Prop) (a x : X) : Prop :=
  ∃ i j k, ix i = x ∧ iz k = a ∧ T i j k

/-- Number of satisfying triples, with no choice of a decider in the interface. -/
noncomputable def tripleCount (T : A → B → C → Prop) : ℕ :=
  Nat.card {p : A × B × C // T p.1 p.2.1 p.2.2}

theorem tripleCount_eq_cnt [Fintype A] [Fintype B] [Fintype C] (T : A → B → C → Prop) :
    tripleCount T = cnt (fun p : A × B × C => T p.1 p.2.1 p.2.2) := by
  classical
  unfold tripleCount cnt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Entries correspond bijectively to flagged (row, label) pairs. -/
private theorem count_active (hT : PartialLatin T) (ix : A ↪ X) (iz : C ↪ X) :
    tripleCount T = Nat.card {p : X × X // active ix iz T p.2 p.1} := by
  let E := {p : A × B × C // T p.1 p.2.1 p.2.2}
  let proj (p : E) : {p : X × X // active ix iz T p.2 p.1} :=
    ⟨(ix p.val.1, iz p.val.2.2), p.val.1, p.val.2.1, p.val.2.2, rfl, rfl, p.property⟩
  apply Nat.card_eq_of_bijective proj
  constructor
  · rintro ⟨⟨i, j, k⟩, h⟩ ⟨⟨i', j', k'⟩, h'⟩ heq
    have hp := congrArg Subtype.val heq
    have hi : i = i' := ix.injective (congrArg Prod.fst hp)
    have hk : k = k' := iz.injective (congrArg Prod.snd hp)
    subst i'; subst k'
    exact Subtype.ext (Prod.ext rfl (Prod.ext (hT.col h h') rfl))
  · rintro ⟨⟨x, a⟩, i, j, k, hx, ha, h⟩
    exact ⟨⟨(i, j, k), h⟩, Subtype.ext (Prod.ext hx ha)⟩

private theorem miss_add_active [Fintype X] (ok : X → X → Prop) :
    miss ok + Nat.card {p : X × X // ok p.2 p.1} = Fintype.card X ^ 2 := by
  classical
  have hm : miss ok = cnt (fun p : X × X => ¬ ok p.2 p.1) := by
    simp only [miss, cnt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hm, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.add_comm]
  unfold cnt
  calc
    _ = (Finset.univ : Finset (X × X)).card :=
      @Finset.card_filter_add_card_filter_not _ _ (fun p : X × X => ok p.2 p.1)
        _ (fun _ => Classical.propDecidable _)
    _ = _ := by simp [pow_two]

/-- A faithful permutation-flag representation of `T` on `Fin q`. -/
structure Padding (T : A → B → C → Prop) (q : ℕ) where
  ix : A ↪ Fin q
  iy : B ↪ Fin q
  iz : C ↪ Fin q
  f : Fin q → Equiv.Perm (Fin q)
  ok : Fin q → Fin q → Prop
  latin : Latin f ok
  table_iff : ∀ x y a, table f ok x y a ↔
    ∃ i j k, ix i = x ∧ iy j = y ∧ iz k = a ∧ T i j k
  miss_add : miss ok + tripleCount T = q ^ 2

/-- Complete the partial matchings using given embeddings of the three sorts.
Labels outside `iz` are assigned the identity and carry no active flags. -/
noncomputable def PartialLatin.padWith (hT : PartialLatin T) {q : ℕ}
    (ix : A ↪ Fin q) (iy : B ↪ Fin q) (iz : C ↪ Fin q) : Padding T q := by
  classical
  letI : Finite A := Finite.of_injective ix ix.injective
  letI : Finite B := Finite.of_injective iy iy.injective
  let σ (k : C) := (extend_slice hT ix iy k).choose
  let f := Function.extend iz σ (fun _ => Equiv.refl (Fin q))
  have hit (i j k) (h : T i j k) : f (iz k) (ix i) = iy j := by
    simpa only [f, iz.injective.extend_apply, σ] using (extend_slice hT ix iy k).choose_spec i j h
  refine ⟨ix, iy, iz, f, active ix iz T, ?_, ?_, ?_⟩
  · intro x a b ha hb heq
    obtain ⟨i, j, k, rfl, rfl, ht⟩ := ha
    obtain ⟨i', j', k', hi, rfl, ht'⟩ := hb
    have hi' : i' = i := ix.injective hi
    subst i'
    rw [hit i j k ht, hit i j' k' ht'] at heq
    have hj : j = j' := iy.injective heq
    subst j'
    exact congrArg iz (hT.label ht ht')
  · intro x y a
    constructor
    · rintro ⟨⟨i, j, k, rfl, rfl, ht⟩, hy⟩
      exact ⟨i, j, k, rfl, (hit i j k ht).symm.trans hy, rfl, ht⟩
    · rintro ⟨i, j, k, rfl, rfl, rfl, ht⟩
      exact ⟨⟨i, j, k, rfl, rfl, ht⟩, hit i j k ht⟩
  · rw [count_active hT ix iz]
    simpa only [Fintype.card_fin] using miss_add_active (active ix iz T)

/-- Pad into any common upper bound on the three cardinalities. -/
noncomputable def PartialLatin.pad [Fintype A] [Fintype B] [Fintype C]
    (hT : PartialLatin T) {q : ℕ} (hA : Fintype.card A ≤ q) (hB : Fintype.card B ≤ q)
    (hC : Fintype.card C ≤ q) : Padding T q :=
  hT.padWith (embedFin A hA) (embedFin B hB) (embedFin C hC)

/-- The smallest common size that admits embeddings of all three sorts. -/
noncomputable def PartialLatin.padMax [Fintype A] [Fintype B] [Fintype C]
    (hT : PartialLatin T) : Padding T (max (Fintype.card A) (max (Fintype.card B) (Fintype.card C))) :=
  hT.pad (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

namespace Padding

variable {q : ℕ} (P : Padding T q)

/-- In particular, restriction to the original three sorts recovers `T`. -/
@[simp] theorem table_embed (i : A) (j : B) (k : C) :
    table P.f P.ok (P.ix i) (P.iy j) (P.iz k) ↔ T i j k := by
  rw [P.table_iff]
  constructor
  · rintro ⟨i', j', k', hi, hj, hk, h⟩
    simpa only [P.ix.injective hi, P.iy.injective hj, P.iz.injective hk] using h
  · exact fun h => ⟨i, j, k, rfl, rfl, rfl, h⟩

private def embedSwap (s : Swap A B C) : Swap (Fin q) (Fin q) (Fin q) :=
  ⟨P.ix s.x₀, P.ix s.x₁, P.ix s.x₂, P.iy s.y₀, P.iy s.y₁, P.iy s.y₂,
    P.iz s.a, P.iz s.d, P.iz s.e, P.iz s.b⟩

private theorem embed_good (s : Swap A B C) :
    ((P.embedSwap s).Proper ∧ (P.embedSwap s).In (table P.f P.ok)) ↔ s.Proper ∧ s.In T := by
  simp [Swap.Proper, Swap.In, embedSwap]

private theorem embed_disjoint (s t : Swap A B C) :
    (Disjoint (P.embedSwap s).xset (P.embedSwap t).xset ∧
      Disjoint (P.embedSwap s).yset (P.embedSwap t).yset ∧
      Disjoint (P.embedSwap s).dset (P.embedSwap t).dset) ↔
    Disjoint s.xset t.xset ∧ Disjoint s.yset t.yset ∧ Disjoint s.dset t.dset := by
  classical
  have hx (u : Swap A B C) : (P.embedSwap u).xset = u.xset.map P.ix := by
    ext z
    simp [embedSwap, Swap.xset]
  have hy (u : Swap A B C) : (P.embedSwap u).yset = u.yset.map P.iy := by
    ext z
    simp [embedSwap, Swap.yset]
  have hd (u : Swap A B C) : (P.embedSwap u).dset = u.dset.map P.iz := by
    ext z
    simp [embedSwap, Swap.dset]
  simp only [hx, hy, hd, Finset.disjoint_map]

/-- Every coordinate in a realized swap occurs in an entry, hence has a
preimage. This also works for empty input sorts (no total inverses needed). -/
private theorem lift_swap (s : Swap (Fin q) (Fin q) (Fin q)) (hs : s.In (table P.f P.ok)) :
    ∃ t : Swap A B C, P.embedSwap t = s := by
  rcases s with ⟨x₀, x₁, x₂, y₀, y₁, y₂, a, d, e, b⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hs
  obtain ⟨i₀, j₀, ka, rfl, rfl, rfl, _⟩ := (P.table_iff x₀ y₀ a).mp h₁
  obtain ⟨_, j₁, kd, _, rfl, rfl, _⟩ := (P.table_iff _ y₁ d).mp h₂
  obtain ⟨i₁, _, _, rfl, _, _, _⟩ := (P.table_iff x₁ _ _).mp h₃
  obtain ⟨_, j₂, ke, _, rfl, rfl, _⟩ := (P.table_iff _ y₂ e).mp h₄
  obtain ⟨i₂, _, _, rfl, _, _, _⟩ := (P.table_iff x₂ _ _).mp h₅
  obtain ⟨_, _, kb, _, _, rfl, _⟩ := (P.table_iff _ _ b).mp h₆
  exact ⟨⟨i₀, i₁, i₂, j₀, j₁, j₂, ka, kd, ke, kb⟩, rfl⟩

/-- Padding neither creates nor destroys packings of proper, disjoint swaps. -/
theorem packed_iff {m : ℕ} : Packed (table P.f P.ok) m ↔ Packed T m := by
  constructor
  · rintro ⟨σ, hs, hd⟩
    choose τ hτ using fun i => P.lift_swap (σ i) (hs i).2
    refine ⟨τ, fun i => ?_, fun i j hij => ?_⟩
    · simpa only [← hτ, embed_good] using hs i
    · simpa only [← hτ, embed_disjoint] using hd i j hij
  · rintro ⟨τ, hs, hd⟩
    exact ⟨fun i => P.embedSwap (τ i), fun i => (P.embed_good _).mpr (hs i),
      fun i j hij => (P.embed_disjoint _ _).mpr (hd i j hij)⟩

end Padding
end Erdos713.W3
