import Submission.Compiler713.PinnedDefs

/-! # Simple three-paths and their internally vertex-disjoint packings

The two interior roles are **not** separate vertex sets: different paths in a
packing cannot use the same host vertex in *either* role. A maximum packing
on a bad endpoint pair yields a small interior transversal. Conversely a large
packing can be thinned to avoid a bounded set, losing at most one path per
forbidden vertex.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Pinned

variable {V : Type*} {G : SimpleGraph V}

/-- `w-r-h-s` is oriented and simple. Together with looplessness these are
all six inequalities between its vertices. -/
structure ThreePath (G : SimpleGraph V) (w r h s : V) : Prop where
  wr : G.Adj w r
  rh : G.Adj r h
  hs : G.Adj h s
  wh : w ≠ h
  rs : r ≠ s
  ws : w ≠ s

/-- An ordinary host vertex occurring in an interior pair. -/
def Mid (q : V × V) (x : V) : Prop := x = q.1 ∨ x = q.2

structure Packing (G : SimpleGraph V) (w s : V) (A : Finset (V × V)) : Prop where
  paths : ∀ q ∈ A, ThreePath G w q.1 q.2 s
  unique : ∀ q ∈ A, ∀ t ∈ A, ∀ x, Mid q x → Mid t x → q = t

/-- At least `k` internally vertex-disjoint simple length-three paths. -/
def HasPins (G : SimpleGraph V) (k : ℕ) (w s : V) : Prop :=
  ∃ A, Packing G w s A ∧ k ≤ A.card

private noncomputable def support (A : Finset (V × V)) : Finset V :=
  A.image Prod.fst ∪ A.image Prod.snd

private lemma mem_support {A : Finset (V × V)} {q : V × V} (hq : q ∈ A) {x : V}
    (hx : Mid q x) : x ∈ support A := by
  rcases hx with rfl|rfl
  · exact mem_union_left _ (mem_image_of_mem _ hq)
  · exact mem_union_right _ (mem_image_of_mem _ hq)

private lemma Packing.add {w s : V} {q : V × V} {A : Finset (V × V)}
    (hA : Packing G w s A) (hpath : ThreePath G w q.1 q.2 s)
    (h₁ : q.1 ∉ support A) (h₂ : q.2 ∉ support A) : Packing G w s (insert q A) := by
  classical
  have fresh {t : V × V} (ht : t ∈ A) {x : V} (hq : Mid q x) (h : Mid t x) : False := by
    have hx := mem_support ht h
    rcases hq with rfl|rfl <;> contradiction
  constructor
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hpath
    · exact hA.paths _ ht
  · intro i hi j hj x hxi hxj
    rcases mem_insert.mp hi with rfl|hiA <;> rcases mem_insert.mp hj with rfl|hjA
    · rfl
    · exact (fresh hjA hxi hxj).elim
    · exact (fresh hiA hxj hxi).elim
    · exact hA.unique _ hiA _ hjA x hxi hxj

/-- For bad endpoints there is one transversal of size at most `2*k` for
*all* of their simple three-paths. No endpoint-cover assumption is needed. -/
theorem cover_of_not_hasPins [Fintype V] {k : ℕ} {w s : V} (hb : ¬HasPins G k w s) :
    ∃ Z : Finset V, Z.card ≤ 2*k ∧ ∀ r h, ThreePath G w r h s → r ∈ Z ∨ h ∈ Z := by
  classical
  let fam := (univ : Finset (Finset (V × V))).filter (Packing G w s)
  have empty : Packing G w s ∅ := ⟨by simp, by simp⟩
  obtain ⟨A,hAf,hmax⟩ := exists_max_image fam Finset.card ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  have hA := (mem_filter.mp hAf).2
  have hlt : A.card < k := lt_of_not_ge (fun hk => hb ⟨A,hA,hk⟩)
  refine ⟨support A, (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_), ?_⟩
  · change A.card + A.card ≤ 2*k
    omega
  · intro r h hpath
    by_contra! hh
    have hn : (r,h) ∉ A := fun hi => hh.1 (mem_support hi (Or.inl rfl))
    have h' : Packing G w s (insert (r,h) A) := hA.add hpath hh.1 hh.2
    have bh := hmax _ (mem_filter.mpr ⟨mem_univ _,h'⟩)
    simp [hn] at bh

/-- Select `u` pins all of whose interiors avoid `Z`, budgeting *one* lost
path per forbidden label. The last separation holds across the two roles too. -/
theorem HasPins.avoid {w s : V} {k u : ℕ} (hp : HasPins G k w s)
    (Z : Finset V) (hz : u + Z.card ≤ k) :
    ∃ L M : Fin u ↪ V, (∀ i, ThreePath G w (L i) (M i) s) ∧
      (∀ i, L i ∉ Z ∧ M i ∉ Z) ∧ ∀ i j, L i ≠ M j := by
  classical
  obtain ⟨A,hA,hn⟩ := hp
  let hit := A.filter fun q => q.1 ∈ Z ∨ q.2 ∈ Z
  let mark (q : V × V) := if q.1 ∈ Z then q.1 else q.2
  have marked (q : V × V) : Mid q (mark q) := by by_cases h : q.1 ∈ Z <;> simp [Mid,mark,h]
  have hhit : hit.card ≤ Z.card := by
    apply card_le_card_of_injOn mark
    · intro q hq
      obtain ⟨_,h⟩ := mem_filter.mp hq
      by_cases h₁ : q.1 ∈ Z <;> simp_all [mark]
    · intro q hq t ht h
      exact hA.unique q (mem_filter.mp hq).1 t (mem_filter.mp ht).1 _ (marked q) (h ▸ marked t)
  let T := A \ hit
  have hT : u ≤ T.card := by
    have hh := card_le_card_sdiff_add_card (s:=A) (t:=hit)
    change A.card ≤ T.card + hit.card at hh
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin u) (β:=T) (by simpa using hT)
  let p (i : Fin u) : V × V := (f i).val
  have pk i : p i ∈ A := (mem_sdiff.mp (f i).property).1
  have pn i : p i ∉ hit := (mem_sdiff.mp (f i).property).2
  have same {i j x} (hi : Mid (p i) x) (hj : Mid (p j) x) : i = j :=
    f.injective (Subtype.ext (hA.unique _ (pk i) _ (pk j) x hi hj))
  let L : Fin u ↪ V := ⟨fun i => (p i).1, fun i j h => same (i:=i) (j:=j) (Or.inl rfl) (Or.inl h)⟩
  let M : Fin u ↪ V := ⟨fun i => (p i).2, fun i j h => same (i:=i) (j:=j) (Or.inr rfl) (Or.inr h)⟩
  refine ⟨L,M,fun i => hA.paths (p i) (pk i),?_,?_⟩
  · intro i
    exact ⟨fun h => pn i (mem_filter.mpr ⟨pk i,Or.inl h⟩),
      fun h => pn i (mem_filter.mpr ⟨pk i,Or.inr h⟩)⟩
  · intro i j hij
    have he : i=j := same (Or.inl rfl) (Or.inr hij)
    subst j
    exact (hA.paths _ (pk i)).rh.ne hij

end Compiler713.Pinned
