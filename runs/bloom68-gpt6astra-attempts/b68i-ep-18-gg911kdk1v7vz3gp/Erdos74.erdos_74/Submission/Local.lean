import FormalConjecturesUtil

/-!
# Bounded finite witnesses from finitely many root colors

A bounded walk cover from finitely many roots makes non-bipartiteness locally
witnessed. The proof enumerates root-color assignments, chooses one bad edge for
each assignment, and takes the union of the two corresponding walk supports.
No odd-cycle characterization, spanning forest, or finiteness of the ambient
vertex type is needed.

The main theorem is `SimpleGraph.exists_finset_not_bipartite_of_root_walks`.
Its bound is `2 * (r + 1) * 2 ^ S.card`. Unused roots need not be included in the
witness: a coloring of the witness is extended arbitrarily to the ambient type
before its root colors are read.
-/

namespace SimpleGraph

universe u v

variable {V : Type u}

/-- With two colors, the color across an edge is obtained by adding one. -/
lemma finTwo_eq_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : b = a + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- A function proper on the support of a walk alternates along that walk.
The expression `p.length • (1 : Fin 2)` records the parity of its length. -/
lemma Walk.finTwo_color_eq_of_proper_on_support {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (f : V → Fin 2)
    (hf : ∀ a ∈ p.support, ∀ b ∈ p.support, G.Adj a b → f a ≠ f b) :
    f v = f u + p.length • (1 : Fin 2) := by
  induction p with
  | nil => simp
  | @cons u w v huw p ih =>
    have htail : ∀ a ∈ p.support, ∀ b ∈ p.support, G.Adj a b → f a ≠ f b := by
      intro a ha b hb hab
      exact hf a (by simp [ha]) b (by simp [hb]) hab
    have hnext : f w = f u + 1 :=
      finTwo_eq_add_one_of_ne (hf u (by simp) w (by simp) huw)
    calc
      f v = f w + p.length • (1 : Fin 2) := ih htail
      _ = (f u + 1) + p.length • (1 : Fin 2) := by rw [hnext]
      _ = f u + (p.cons huw).length • (1 : Fin 2) := by
        rw [Walk.length_cons, add_nsmul, one_nsmul]
        ac_rfl

/-- A finite family of proposed colorings gives a bounded finite obstruction if
colors at each vertex are forced by at most `N` local vertices.

Here `index` extracts the index of the proposal associated to an arbitrary
ambient color function. Properness is required only on `dependency x` in the
forcing hypothesis, not on all of `X`. The color type is any nonempty `Fin k`. -/
theorem exists_finset_not_colorable_of_finite_predictions
    (G : SimpleGraph V) (X : Set V) {ι : Type v} [Fintype ι]
    {k N : ℕ} [NeZero k]
    (prediction : ι → X → Fin k)
    (index : (V → Fin k) → ι)
    (dependency : X → Finset V)
    (mem_dependency : ∀ x : X, (x : V) ∈ dependency x)
    (dependency_subset : ∀ x : X, (dependency x : Set V) ⊆ X)
    (card_dependency : ∀ x : X, (dependency x).card ≤ N)
    (forced : ∀ (f : V → Fin k) (x : X),
      (∀ a ∈ dependency x, ∀ b ∈ dependency x, G.Adj a b → f a ≠ f b) →
      f x = prediction (index f) x)
    (hX : ¬ (G.induce X).Colorable k) :
    ∃ U : Finset V, (U : Set V) ⊆ X ∧
      U.card ≤ 2 * N * Fintype.card ι ∧ ¬ (G.induce (U : Set V)).Colorable k := by
  classical
  have hbad (i : ι) : ∃ x y : X, G.Adj x y ∧ prediction i x = prediction i y := by
    by_contra! hn
    exact hX ⟨Coloring.mk (prediction i) (fun h => hn _ _ h)⟩
  choose x y hadj heq using hbad
  let D : ι → Finset V := fun i => dependency (x i) ∪ dependency (y i)
  let U : Finset V := Finset.univ.biUnion D
  have hleft (i : ι) : dependency (x i) ⊆ U := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ ha⟩
  have hright (i : ι) : dependency (y i) ⊆ U := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ha⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    rcases Finset.mem_union.mp hi with hi | hi
    · exact dependency_subset (x i) hi
    · exact dependency_subset (y i) hi
  · calc
      U.card ≤ ∑ i : ι, (D i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, 2 * N := by
        apply Finset.sum_le_sum
        intro i _
        calc
          (D i).card ≤ (dependency (x i)).card + (dependency (y i)).card :=
            Finset.card_union_le _ _
          _ ≤ N + N := Nat.add_le_add (card_dependency _) (card_dependency _)
          _ = 2 * N := by omega
      _ = 2 * N * Fintype.card ι := by simp [Nat.mul_comm]
  · rintro ⟨C⟩
    let f : V → Fin k := fun a => if ha : a ∈ U then C ⟨a, ha⟩ else 0
    have f_eq (a : V) (ha : a ∈ U) : f a = C ⟨a, ha⟩ := dif_pos ha
    have proper : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → f a ≠ f b := by
      intro a ha b hb hab
      rw [f_eq a ha, f_eq b hb]
      exact C.valid hab
    let i : ι := index f
    have hx : f (x i) = prediction i (x i) :=
      forced f (x i) (fun a ha b hb hab => proper a (hleft i ha) b (hleft i hb) hab)
    have hy : f (y i) = prediction i (y i) :=
      forced f (y i) (fun a ha b hb hab => proper a (hright i ha) b (hright i hb) hab)
    exact proper (x i) (hleft i (mem_dependency _)) (y i)
      (hright i (mem_dependency _)) (hadj i) (hx.trans ((heq i).trans hy.symm))

/-- Root localization without odd cycles. If every vertex of `X` is reachable
from one of the finitely many roots by a walk of length at most `r` staying in
`X`, a non-bipartite induced graph on `X` has a finite non-bipartite induced
subgraph on at most `2 * (r + 1) * 2 ^ S.card` vertices.

There is no finiteness assumption on `V` or `X`. The set `S` may even contain
unused roots outside `X`; every root actually used belongs to `X` by the walk
support hypothesis. Walks need not be paths. -/
theorem exists_finset_not_bipartite_of_root_walks
    (G : SimpleGraph V) (X : Set V) (S : Finset V) (r : ℕ)
    (hcover : ∀ v ∈ X, ∃ s ∈ S, ∃ p : G.Walk s v,
      p.length ≤ r ∧ ∀ w ∈ p.support, w ∈ X)
    (hX : ¬ (G.induce X).IsBipartite) :
    ∃ U : Finset V, (U : Set V) ⊆ X ∧
      U.card ≤ 2 * (r + 1) * 2 ^ S.card ∧ ¬ (G.induce (U : Set V)).IsBipartite := by
  classical
  have hcover' (v : X) : ∃ s : S, ∃ p : G.Walk s v,
      p.length ≤ r ∧ ∀ w ∈ p.support, w ∈ X := by
    obtain ⟨s, hs, p, hp, hpx⟩ := hcover v v.property
    exact ⟨⟨s, hs⟩, p, hp, hpx⟩
  choose root p hlength hsupport using hcover'
  let prediction : (S → Fin 2) → X → Fin 2 :=
    fun c v => c (root v) + (p v).length • (1 : Fin 2)
  let index : (V → Fin 2) → (S → Fin 2) := fun f s => f s
  let dependency : X → Finset V := fun v => (p v).support.toFinset
  have hmem (v : X) : (v : V) ∈ dependency v := by
    exact List.mem_toFinset.mpr (p v).end_mem_support
  have hsub (v : X) : (dependency v : Set V) ⊆ X := by
    intro w hw
    exact hsupport v w (List.mem_toFinset.mp hw)
  have hcard (v : X) : (dependency v).card ≤ r + 1 := by
    calc
      (dependency v).card ≤ (p v).support.length := List.toFinset_card_le _
      _ = (p v).length + 1 := (p v).length_support
      _ ≤ r + 1 := Nat.add_le_add_right (hlength v) 1
  have hforced (f : V → Fin 2) (v : X)
      (hf : ∀ a ∈ dependency v, ∀ b ∈ dependency v, G.Adj a b → f a ≠ f b) :
      f v = prediction (index f) v := by
    exact (p v).finTwo_color_eq_of_proper_on_support f
      (fun a ha b hb hab => hf a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) hab)
  simpa using exists_finset_not_colorable_of_finite_predictions G X prediction index
    dependency hmem hsub hcard hforced hX

/-- The positive form of root localization: it is enough to check bipartiteness
on induced subgraphs within the explicit finite witness bound. -/
theorem isBipartite_induce_of_root_walks_of_small_induced
    (G : SimpleGraph V) (X : Set V) (S : Finset V) (r : ℕ)
    (hcover : ∀ v ∈ X, ∃ s ∈ S, ∃ p : G.Walk s v,
      p.length ≤ r ∧ ∀ w ∈ p.support, w ∈ X)
    (hsmall : ∀ U : Finset V, (U : Set V) ⊆ X →
      U.card ≤ 2 * (r + 1) * 2 ^ S.card → (G.induce (U : Set V)).IsBipartite) :
    (G.induce X).IsBipartite := by
  by_contra hX
  obtain ⟨U, hUX, hcard, hnb⟩ :=
    G.exists_finset_not_bipartite_of_root_walks X S r hcover hX
  exact hnb (hsmall U hUX hcard)

/-- The finite-set version of root localization, using `Set.ncard` for both
the root set and the witness. -/
theorem exists_finite_set_not_bipartite_of_root_walks
    (G : SimpleGraph V) (X S : Set V) (hS : S.Finite) (r : ℕ)
    (hcover : ∀ v ∈ X, ∃ s ∈ S, ∃ p : G.Walk s v,
      p.length ≤ r ∧ ∀ w ∈ p.support, w ∈ X)
    (hX : ¬ (G.induce X).IsBipartite) :
    ∃ U : Set V, U.Finite ∧ U ⊆ X ∧
      U.ncard ≤ 2 * (r + 1) * 2 ^ S.ncard ∧ ¬ (G.induce U).IsBipartite := by
  classical
  have hcover' : ∀ v ∈ X, ∃ s ∈ hS.toFinset, ∃ p : G.Walk s v,
      p.length ≤ r ∧ ∀ w ∈ p.support, w ∈ X := by
    simpa using hcover
  obtain ⟨U, hUX, hcard, hnb⟩ :=
    G.exists_finset_not_bipartite_of_root_walks X hS.toFinset r hcover' hX
  exact ⟨(U : Set V), U.finite_toSet, hUX,
    by simpa [Set.ncard_eq_toFinset_card S hS] using hcard, hnb⟩

end SimpleGraph
