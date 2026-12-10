import Submission.Trident.OpenEvents
import Submission.Trident.OpenCount

/-!
# Cardinalities of the forbidden block events

The coordinate fibers on available blocks inherit the marginal bound from `OpenCount`.
Two independent fibers form a rectangle. For a common-line witness with the first two
points fixed, only the union of the neighborhoods of their common lines matters.
-/

namespace Trident.OpenTriple
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

/-- Forgetting the membership proof embeds a family of available entries into the
corresponding filter on the underlying finset. -/
private theorem card_le_val_filter {α : Type*} {s : Finset α} {t : Finset ↥s}
    {p : α → Prop} [DecidablePred p] (hp : ∀ a ∈ t, p a.val) :
    t.card ≤ (s.filter p).card :=
  card_le_card_of_injOn Subtype.val (fun a ha => mem_filter.mpr ⟨a.property, hp a ha⟩)
    Subtype.val_injective.injOn

/-- Available blocks with an internal adjacency. -/
theorem card_event1 (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    (event1 G k).card ≤ 9 * k * Fintype.card V * D ^ 2 := by
  refine le_trans ?_ (count_internal_adj G k D hD)
  apply card_le_val_filter
  intro e he
  simpa only [event1, mem_filter, mem_univ, true_and] using he

open Classical in
private noncomputable def coordFiber (G : SimpleGraph V) (k : ℕ) (i : Fin 3) (x : V) :
    Finset (Avail G k) := univ.filter fun e => loc e i = x

private theorem mem_coordFiber_self {G : SimpleGraph V} {k : ℕ} (e : Avail G k) (i : Fin 3) :
    e ∈ coordFiber G k i (loc e i) := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, rfl⟩

private theorem card_coordFiber_le (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (i : Fin 3) (x : V) :
    (coordFiber G k i x).card ≤ D ^ 3 := by
  classical
  refine le_trans ?_ (count_marginal G k D hD x i)
  exact card_le_val_filter fun _ he => (mem_filter.mp he).2

open Classical in
/-- Possible last blocks of a common-line witness, at a specified coordinate `h`. -/
private noncomputable def lineFiber (G : SimpleGraph V) (k : ℕ) (x y : V) (h : Fin 3) :
    Finset (Avail G k) := univ.filter fun e => w G x y = k ∧
      ∃ l, G.Adj x l ∧ G.Adj y l ∧ G.Adj (loc e h) l

private theorem card_lineFiber_le (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (x y : V) (h : Fin 3) :
    (lineFiber G k x y h).card ≤ k * D ^ 4 := by
  classical
  by_cases hw : w G x y = k
  · let T := (cn G x y).biUnion fun l => G.neighborFinset l
    have hT : T.card ≤ k * D := by
      rw [← hw]
      exact card_biUnion_le_card_mul _ _ _ fun l _ => hD l
    calc
      (lineFiber G k x y h).card ≤ (T.biUnion (coordFiber G k h)).card := by
        apply card_le_card
        intro e he
        simp only [lineFiber, mem_filter, mem_univ, true_and] at he
        obtain ⟨_, l, hx, hy, he'⟩ := he
        exact mem_biUnion.mpr ⟨loc e h, mem_biUnion.mpr ⟨l, mem_cn.mpr ⟨hx, hy⟩,
          (G.mem_neighborFinset _ _).mpr he'.symm⟩, mem_coordFiber_self e h⟩
      _ ≤ T.card * D ^ 3 :=
        card_biUnion_le_card_mul _ _ _ fun z _ => card_coordFiber_le G k D hD h z
      _ ≤ (k * D) * D ^ 3 := Nat.mul_le_mul_right _ hT
      _ = _ := by ring
  · simp [lineFiber, hw]

open Classical in
/-- For a forbidden point pair and a choice of two positions, the possible block pairs
form a Cartesian product of coordinate fibers. -/
private noncomputable def pairCover (G : SimpleGraph V) (k : ℕ) (P : Finset (V × V)) :
    Finset (Avail G k × Avail G k) :=
  ((univ : Finset (Fin 3 × Fin 3)) ×ˢ P).biUnion fun ⟨(i, j), (x, y)⟩ =>
    coordFiber G k i x ×ˢ coordFiber G k j y

private theorem mem_pairCover {G : SimpleGraph V} {k : ℕ} {P : Finset (V × V)}
    {a b : Avail G k} {i j : Fin 3} (hp : (loc a i, loc b j) ∈ P) :
    (a, b) ∈ pairCover G k P := by
  classical
  exact mem_biUnion.mpr ⟨((i, j), (loc a i, loc b j)), mem_product.mpr ⟨mem_univ _, hp⟩,
    mem_product.mpr ⟨mem_coordFiber_self a i, mem_coordFiber_self b j⟩⟩

private theorem card_pairCover_le (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (P : Finset (V × V)) :
    (pairCover G k P).card ≤ 9 * P.card * D ^ 6 := by
  classical
  unfold pairCover
  calc
    _ ≤ ((univ : Finset (Fin 3 × Fin 3)) ×ˢ P).card * D ^ 6 := by
      apply card_biUnion_le_card_mul
      rintro ⟨⟨i, j⟩, x, y⟩ _
      rw [card_product, show D ^ 6 = D ^ 3 * D ^ 3 by ring]
      exact Nat.mul_le_mul (card_coordFiber_le G k D hD i x) (card_coordFiber_le G k D hD j y)
    _ = _ := by simp [Fintype.card_prod]

open Classical in
/-- Keep an arbitrary prefix `a`, from which we read two point coordinates. Tagging the
last block by that prefix counts either pairs or triples with the very same cover. -/
private noncomputable def lineCover {α : Type*} [Fintype α] (G : SimpleGraph V) (k : ℕ)
    (x y : α → Fin 3 → V) : Finset (α × Avail G k) :=
  (univ : Finset ((Fin 3 × Fin 3 × Fin 3) × α)).biUnion fun ⟨(i, j, h), a⟩ =>
    {a} ×ˢ lineFiber G k (x a i) (y a j) h

private theorem mem_lineCover {α : Type*} [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (x y : α → Fin 3 → V) (a : α) (e : Avail G k) (i j h : Fin 3)
    (hw : w G (x a i) (y a j) = k)
    (hl : ∃ l, G.Adj (x a i) l ∧ G.Adj (y a j) l ∧ G.Adj (loc e h) l) :
    (a, e) ∈ lineCover G k x y := by
  classical
  exact mem_biUnion.mpr ⟨((i, j, h), a), mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, hw, hl⟩⟩⟩

private theorem card_lineCover_le {α : Type*} [Fintype α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k D : ℕ) (hD : ∀ v, G.degree v ≤ D) (x y : α → Fin 3 → V) :
    (lineCover G k x y).card ≤ 27 * Fintype.card α * k * D ^ 4 := by
  classical
  unfold lineCover
  calc
    _ ≤ (univ : Finset ((Fin 3 × Fin 3 × Fin 3) × α)).card * (k * D ^ 4) := by
      apply card_biUnion_le_card_mul
      rintro ⟨⟨i, j, h⟩, a⟩ _
      simpa only [card_product, card_singleton, one_mul] using
        card_lineFiber_le G k D hD (x a i) (y a j) h
    _ = _ := by simp [Fintype.card_prod, mul_assoc]

/-- A forbidden ordered block pair has either an exceptional cross pair of points,
or a common line through two positions of its first block and one of its second. -/
theorem card_event2 (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    (event2 G k).card ≤ 9 * (Fintype.card V + Fintype.card V * D + (badPairs G k).card) * D ^ 6 +
      27 * (blocks G k).card * k * D ^ 4 := by
  classical
  let A := univ.filter fun p : V × V => G.Adj p.1 p.2
  let P := (univ : Finset V).diag ∪ A ∪ badPairs G k
  have hA := card_adj_pairs_le G D hD A (fun _ ha => (mem_filter.mp ha).2)
  have hP : P.card ≤ Fintype.card V + Fintype.card V * D + (badPairs G k).card :=
    (card_union_le _ _).trans <| Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add (by simp) hA)) _
  let point : Avail G k → Fin 3 → V := loc
  calc
    (event2 G k).card ≤ (pairCover G k P ∪ lineCover G k point point).card := by
      apply card_le_card
      rintro ⟨a, b⟩ hq
      simp only [event2, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨i, j, hp⟩ | ⟨i, j, h, hij, hl⟩
      · refine mem_union.mpr (Or.inl (mem_pairCover (i := i) (j := j) ?_))
        simpa only [P, A, mem_union, mem_diag, mem_filter, mem_univ, true_and, or_assoc] using hp
      · exact mem_union.mpr <| Or.inr <| mem_lineCover point point a b i j h
          ((good_avail a).2.2.1 i j hij) hl
    _ ≤ (pairCover G k P).card + (lineCover G k point point).card := card_union_le ..
    _ ≤ _ := by
      refine Nat.add_le_add ((card_pairCover_le G k D hD P).trans ?_) ?_
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hP)
      · simpa only [Avail, Fintype.card_coe] using card_lineCover_le G k D hD point point

/-- For a forbidden ordered triple, the first two blocks form the prefix and the
codegree condition ensuring at most `k` common lines is part of the event itself. -/
theorem card_event3 (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    (event3 G k).card ≤ 27 * (blocks G k).card ^ 2 * k * D ^ 4 := by
  let x (p : Avail G k × Avail G k) := loc p.1
  let y (p : Avail G k × Avail G k) := loc p.2
  calc
    (event3 G k).card ≤ (lineCover G k x y).card := by
      apply card_le_card_of_injOn (Equiv.prodAssoc (Avail G k) (Avail G k) (Avail G k)).symm
      · rintro ⟨a, b, c⟩ hq
        simp only [mem_coe, event3, mem_filter, mem_univ, true_and] at hq
        obtain ⟨i, j, h, hw, hl⟩ := hq
        exact mem_lineCover x y (a, b) c i j h hw hl
      · exact (Equiv.prodAssoc ..).symm.injective.injOn
    _ ≤ _ := by
      simpa only [Avail, Fintype.card_prod, Fintype.card_coe, pow_two] using
        card_lineCover_le G k D hD x y

end Trident.OpenTriple
