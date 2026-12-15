import Submission.SixVertexNormCore

/-!
# A bipartite norm graph with no `K₃,₃`

Each part consists of pairs `(x,a)` with `x` in a field `L` and `a` a
nonzero element of a subfield `K`.  Two pairs are incident if the quadratic
norm of the sum of their first coordinates is the product of their labels.
The algebraic proof works for any involutive field automorphism and any
field inclusion; finite quadratic fields will be used separately to count
many edges.
- C₄ and K₃,₃ copies are non-induced copies.
-/

open SimpleGraph Erdos713SixVertexNorm

namespace Erdos713SixVertexK33Norm

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev Side (K L : Type*) [Field K] := L × Kˣ
abbrev Vertex (K L : Type*) [Field K] := Side K L ⊕ Side K L

/-- The symmetric incidence relation underlying the double norm graph. -/
def incidence (σ : L ≃+* L) (u v : Side K L) : Prop :=
  conjNorm σ (u.1 + v.1) = algebraMap K L (u.2 : K) * algebraMap K L (v.2 : K)

@[symm] theorem incidence_comm (σ : L ≃+* L) (u v : Side K L) :
    incidence σ u v ↔ incidence σ v u := by
  simp only [incidence, add_comm, mul_comm]

/-- Two disjoint copies of the norm-incidence structure, with all edges
between the two parts. -/
def graph (σ : L ≃+* L) : SimpleGraph (Vertex K L) where
  Adj u v := match u, v with
    | .inl a, .inr b => incidence σ a b
    | .inr a, .inl b => incidence σ b a
    | _, _ => False
  symm.symm := by intro u v h; cases u <;> cases v <;> simp_all
  loopless.irrefl := by intro u; cases u <;> simp

@[simp] theorem adj_inl_inr (σ : L ≃+* L) (u v : Side K L) :
    (graph σ).Adj (.inl u) (.inr v) ↔ incidence σ u v := Iff.rfl

@[simp] theorem adj_inr_inl (σ : L ≃+* L) (u v : Side K L) :
    (graph σ).Adj (.inr u) (.inl v) ↔ incidence σ v u := Iff.rfl

@[simp] theorem not_adj_inl (σ : L ≃+* L) (u v : Side K L) :
    ¬ (graph σ).Adj (.inl u) (.inl v) := id

@[simp] theorem not_adj_inr (σ : L ≃+* L) (u v : Side K L) :
    ¬ (graph σ).Adj (.inr u) (.inr v) := id

/-- The two copies of the norm-incidence structure are its bipartition. -/
theorem graph_bipartite (σ : L ≃+* L) : (graph (K := K) σ).IsBipartite := by
  apply isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨Set.range (Sum.inl : Side K L → Vertex K L),
    Set.range (Sum.inr : Side K L → Vertex K L), ?_⟩
  constructor
  · apply Set.disjoint_left.mpr
    rintro v ⟨a, rfl⟩ ⟨b, hb⟩
    cases hb
  · intro v w h
    cases v with
    | inl a =>
      cases w with
      | inl b => exact (not_adj_inl σ a b h).elim
      | inr b => exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    | inr a =>
      cases w with
      | inl b => exact Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      | inr b => exact (not_adj_inr σ a b h).elim

/-- Images of nonzero field elements remain nonzero under the inclusion. -/
theorem map_unit_ne_zero (a : Kˣ) : algebraMap K L (a : K) ≠ 0 :=
  (map_ne_zero (algebraMap K L)).mpr a.ne_zero

/-- Two distinct vertices with a common neighbour have distinct field
coordinates: after equal first coordinates, cancellation forces equal labels. -/
theorem first_ne_of_common (σ : L ≃+* L) {u v w : Side K L} (huv : u ≠ v)
    (huw : incidence σ u w) (hvw : incidence σ v w) : u.1 ≠ v.1 := by
  intro hfirst
  apply huv
  apply Prod.ext hfirst
  apply Units.ext
  apply (algebraMap K L).injective
  apply mul_right_cancel₀ (map_unit_ne_zero w.2)
  calc
    algebraMap K L (u.2 : K) * algebraMap K L (w.2 : K) =
        conjNorm σ (u.1 + w.1) := huw.symm
    _ = conjNorm σ (v.1 + w.1) := by rw [hfirst]
    _ = algebraMap K L (v.2 : K) * algebraMap K L (w.2 : K) := hvw

/-- There cannot be a complete `3 × 3` incidence configuration. -/
theorem no_incidence_K33 (σ : L ≃+* L) (hσ : ∀ x, σ (σ x) = x)
    {u v w x y z : Side K L}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hux : incidence σ u x) (huy : incidence σ u y) (huz : incidence σ u z)
    (hvx : incidence σ v x) (hvy : incidence σ v y) (hvz : incidence σ v z)
    (hwx : incidence σ w x) (hwy : incidence σ w y) (hwz : incidence σ w z) : False := by
  have hpq := first_ne_of_common σ huv hux hvx
  have hpr := first_ne_of_common σ huw hux hwx
  have hqr := first_ne_of_common σ hvw hvx hwx
  have hx₁₂ := first_ne_of_common σ hxy ((incidence_comm σ _ _).mp hux)
    ((incidence_comm σ _ _).mp huy)
  have hx₁₃ := first_ne_of_common σ hxz ((incidence_comm σ _ _).mp hux)
    ((incidence_comm σ _ _).mp huz)
  have hx₂₃ := first_ne_of_common σ hyz ((incidence_comm σ _ _).mp huy)
    ((incidence_comm σ _ _).mp huz)
  apply norm_no_three_common_neighbors σ hσ
    (p := u.1) (q := v.1) (r := w.1)
    (a := algebraMap K L (u.2 : K)) (b := algebraMap K L (v.2 : K))
    (c := algebraMap K L (w.2 : K)) (x₁ := x.1) (x₂ := y.1) (x₃ := z.1)
    hpq hpr hqr (map_unit_ne_zero u.2)
    (map_unit_ne_zero x.2) (map_unit_ne_zero y.2) (map_unit_ne_zero z.2)
  · simpa only [incidence, add_comm] using hux
  · simpa only [incidence, add_comm] using hvx
  · simpa only [incidence, add_comm] using hwx
  · simpa only [incidence, add_comm] using huy
  · simpa only [incidence, add_comm] using hvy
  · simpa only [incidence, add_comm] using hwy
  · simpa only [incidence, add_comm] using huz
  · simpa only [incidence, add_comm] using hvz
  · simpa only [incidence, add_comm] using hwz
  · exact hx₁₂
  · exact hx₁₃
  · exact hx₂₃

/-- Forget which copy of the side a vertex belongs to. -/
def collapse : Vertex K L → Side K L := Sum.elim id id

/-- Every edge induces an incidence after forgetting the copy. -/
theorem incidence_of_adj (σ : L ≃+* L) {u v : Vertex K L}
    (h : (graph σ).Adj u v) : incidence σ (collapse u) (collapse v) := by
  cases u <;> cases v <;> simp_all [graph, collapse, incidence_comm]

/-- Two distinct vertices with a common neighbour remain distinct when the
copy labels are forgotten. -/
theorem collapse_ne_of_common (σ : L ≃+* L) {u v w : Vertex K L}
    (huv : u ≠ v) (huw : (graph σ).Adj u w) (hvw : (graph σ).Adj v w) :
    collapse u ≠ collapse v := by
  cases u <;> cases v <;> cases w <;> simp_all [graph, collapse]

/-- The double norm graph is `K₃,₃`-free; no finite-field or counting
hypotheses are needed for this statement. -/
theorem graph_K33_free (σ : L ≃+* L) (hσ : ∀ x, σ (σ x) = x) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free (graph (K := K) σ) := by
  intro ⟨f⟩
  have hE (i j : Fin 3) : (graph σ).Adj (f (.inl i)) (f (.inr j)) :=
    f.toHom.map_adj (by simp)
  have hleft (i j : Fin 3) (hij : i ≠ j) :
      collapse (f (.inl i)) ≠ collapse (f (.inl j)) := by
    apply collapse_ne_of_common σ _ (hE i 0) (hE j 0)
    intro h
    exact hij (Sum.inl.inj (f.injective h))
  have hright (i j : Fin 3) (hij : i ≠ j) :
      collapse (f (.inr i)) ≠ collapse (f (.inr j)) := by
    apply collapse_ne_of_common σ _ (hE 0 i).symm (hE 0 j).symm
    intro h
    exact hij (Sum.inr.inj (f.injective h))
  apply no_incidence_K33 σ hσ
    (hleft 0 1 (by decide)) (hleft 0 2 (by decide)) (hleft 1 2 (by decide))
    (hright 0 1 (by decide)) (hright 0 2 (by decide)) (hright 1 2 (by decide))
  all_goals exact incidence_of_adj σ (hE _ _)

/-- Each pair of a left vertex and a nonzero field element determines one
edge.  The identity `hnorm` says that `conjNorm` takes values in the subfield
and equals the algebraic field norm. -/
noncomputable def indexedEdge (σ : L ≃+* L)
    (hnorm : ∀ t : L, algebraMap K L (Algebra.norm K t) = conjNorm σ t)
    (t : Side K L × Lˣ) : (graph (K := K) σ).edgeSet := by
  let u := t.1
  let b : Kˣ := (Units.map (Algebra.norm K) t.2) / u.2
  let v : Side K L := ((t.2 : L) - u.1, b)
  refine ⟨s(Sum.inl u, Sum.inr v), ?_⟩
  change incidence σ u v
  change conjNorm σ (u.1 + ((t.2 : L) - u.1)) =
    algebraMap K L (u.2 : K) * algebraMap K L (b : K)
  rw [show u.1 + ((t.2 : L) - u.1) = (t.2 : L) by ring, ← hnorm]
  simp only [b, Units.val_div_eq_div_val, Units.coe_map, map_div₀]
  exact (mul_div_cancel₀ _ (map_unit_ne_zero u.2)).symm

/-- The edge indexing is injective; this already suffices for the lower bound. -/
theorem indexedEdge_injective (σ : L ≃+* L)
    (hnorm : ∀ t : L, algebraMap K L (Algebra.norm K t) = conjNorm σ t) :
    Function.Injective (indexedEdge σ hnorm) := by
  rintro ⟨u, t⟩ ⟨v, s⟩ h
  have he := congrArg Subtype.val h
  change s(Sum.inl u, Sum.inr ((t : L) - u.1,
    (Units.map (Algebra.norm K) t) / u.2)) =
      s(Sum.inl v, Sum.inr ((s : L) - v.1,
        (Units.map (Algebra.norm K) s) / v.2)) at he
  simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, false_and, or_false] at he
  rcases he with ⟨rfl, hv⟩
  have ht : (t : L) = (s : L) := sub_left_inj.mp (congrArg Prod.fst hv)
  have : t = s := Units.ext ht
  subst s
  rfl

/-- Every cross-edge arises from the indexing, since the nonzero field sum
and the norm equation uniquely recover its second endpoint's label. -/
theorem indexedEdge_covers_incidence (σ : L ≃+* L)
    (hnorm : ∀ t : L, algebraMap K L (Algebra.norm K t) = conjNorm σ t)
    (u v : Side K L) (hinc : incidence σ u v) :
    ∃ t : Lˣ, (indexedEdge σ hnorm (u, t) : (graph (K := K) σ).edgeSet).val =
      s(Sum.inl u, Sum.inr v) := by
  have hsum : u.1 + v.1 ≠ 0 := by
    intro he
    have hh := hinc
    change conjNorm σ (u.1 + v.1) =
      algebraMap K L (u.2 : K) * algebraMap K L (v.2 : K) at hh
    rw [he, conjNorm_zero] at hh
    exact (mul_ne_zero (map_unit_ne_zero u.2) (map_unit_ne_zero v.2)) hh.symm
  let t : Lˣ := Units.mk0 (u.1 + v.1) hsum
  have hnormval : Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K) := by
    apply (algebraMap K L).injective
    rw [hnorm, map_mul]
    exact hinc
  have hlabel : (Units.map (Algebra.norm K) t) / u.2 = v.2 := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.coe_map]
    change Algebra.norm K (u.1 + v.1) / (u.2 : K) = (v.2 : K)
    rw [hnormval]
    exact mul_div_cancel_left₀ (v.2 : K) u.2.ne_zero
  have hcoord : (t : L) - u.1 = v.1 := by dsimp [t]; ring
  refine ⟨t, ?_⟩
  change s(Sum.inl u, Sum.inr ((t : L) - u.1,
    (Units.map (Algebra.norm K) t) / u.2)) = s(Sum.inl u, Sum.inr v)
  rw [hcoord, hlabel]

/-- The edge indexing is a bijection. -/
theorem indexedEdge_surjective (σ : L ≃+* L)
    (hnorm : ∀ t : L, algebraMap K L (Algebra.norm K t) = conjNorm σ t) :
    Function.Surjective (indexedEdge σ hnorm) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : (graph (K := K) σ).Adj u v := by simpa using he
    cases u with
    | inl a =>
      cases v with
      | inl b => exact (not_adj_inl σ a b hadj).elim
      | inr b =>
        obtain ⟨t, ht⟩ := indexedEdge_covers_incidence σ hnorm a b hadj
        exact ⟨(a, t), Subtype.ext ht⟩
    | inr b =>
      cases v with
      | inr b' => exact (not_adj_inr σ b b' hadj).elim
      | inl a =>
        obtain ⟨t, ht⟩ := indexedEdge_covers_incidence σ hnorm a b hadj
        exact ⟨(a, t), Subtype.ext (ht.trans Sym2.eq_swap)⟩

open scoped Classical in
/-- The norm graph has exactly `|L| (|K|-1) (|L|-1)` edges. -/
theorem graph_edge_card [Fintype K] [Fintype L] (σ : L ≃+* L)
    (hnorm : ∀ t : L, algebraMap K L (Algebra.norm K t) = conjNorm σ t) :
    (graph (K := K) σ).edgeFinset.card =
      Fintype.card L * (Fintype.card K - 1) * (Fintype.card L - 1) := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  have h := Fintype.card_congr (Equiv.ofBijective (indexedEdge σ hnorm)
    ⟨indexedEdge_injective σ hnorm, indexedEdge_surjective σ hnorm⟩)
  simpa only [Fintype.card_prod, Fintype.card_units] using h.symm

open scoped Classical in
/-- The norm graph has at least `|L| (|K|-1) (|L|-1)` edges. -/
theorem graph_edge_lower [Fintype K] [Fintype L] (σ : L ≃+* L)
    (hnorm : ∀ t : L, algebraMap K L (Algebra.norm K t) = conjNorm σ t) :
    Fintype.card L * (Fintype.card K - 1) * (Fintype.card L - 1) ≤
      (graph (K := K) σ).edgeFinset.card := by
  classical
  have h := Fintype.card_le_of_injective (indexedEdge σ hnorm) (indexedEdge_injective σ hnorm)
  rw [SimpleGraph.edgeFinset_card]
  simpa only [Fintype.card_prod, Fintype.card_units] using h

open scoped Classical in
omit [Field L] [Algebra K L] in
/-- The double norm graph has `2 |L| (|K|-1)` vertices. -/
theorem vertex_card [Fintype K] [Fintype L] :
    Fintype.card (Vertex K L) = 2 * Fintype.card L * (Fintype.card K - 1) := by
  classical
  simp only [Vertex, Side, Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  ring

end Erdos713SixVertexK33Norm
