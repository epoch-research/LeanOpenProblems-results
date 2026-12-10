import Submission.PortBase

/-!
# Lower bounds for oriented placements of a tree

We prune low-degree vertices, retaining an edge surplus, and use the bipartite
edge sum on each shore of the surviving graph. Removing a non-root leaf gives
a greedy counting induction, with the starting shore prescribed by the template.
-/

namespace Erdos571.Port

open Finset SimpleGraph Function

universe u v

variable {X : Type u} {V : Type v}

/-- Delete vertices of degree below `δ`. The entire process loses at most
`δ * card V` edges. The surviving graph is presented on a finite standard type
and comes with a copy into the original graph. It may be empty. -/
theorem exists_pruned_copy [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (δ : ℕ) :
    open Classical in ∃ (m : ℕ) (K : SimpleGraph (Fin m)), K ⊑ H ∧
      (∀ w, δ ≤ K.degree w) ∧ #H.edgeFinset ≤ #K.edgeFinset + δ * Fintype.card V := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_cases h : ∀ v, δ ≤ H.degree v
    · let e := H.overFinIso hn
      refine ⟨n, H.overFin hn, ⟨e.symm.toCopy⟩, ?_, ?_⟩
      · intro w
        obtain ⟨v, rfl⟩ := e.surjective w
        rw [e.degree_eq]
        exact h v
      · rw [e.card_edgeFinset_eq]
        exact Nat.le_add_right ..
    · push Not at h
      obtain ⟨v, hv⟩ := h
      let W := ({v}ᶜ : Set V)
      let J := H.induce W
      have hW : Fintype.card W = n - 1 := by
        rw [Fintype.card_compl_set, Fintype.card_unique (α := ({v} : Set V)), hn]
      have hnpos : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨v⟩
      obtain ⟨m, K, hK, hmin, he⟩ := ih (n - 1) (by omega) J hW
      refine ⟨m, K, hK.trans ⟨Copy.induce H W⟩, hmin, ?_⟩
      have hdel : #J.edgeFinset = #H.edgeFinset - H.degree v := by
        change #(H.induce {v}ᶜ).edgeFinset = _
        rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
      have hn' : n - 1 + 1 = n := by omega
      have hδ := congrArg (δ * ·) hn'
      rw [Nat.mul_add, Nat.mul_one] at hδ
      omega

/-- The number of edges is at most `D` times the size of *either prescribed*
shore. Isolated vertices and empty shores are allowed. -/
theorem card_edges_le_shore_mul [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : V → Bool} (hc : ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w) {D : ℕ}
    (hD : ∀ v, H.degree v ≤ D) (b : Bool) :
    #H.edgeFinset ≤ #{v : V | c v = b} * D := by
  classical
  let L := univ.filter fun v : V ↦ c v = b
  let R := univ.filter fun v : V ↦ c v ≠ b
  have bip : H.IsBipartiteWith (L : Set V) (R : Set V) := by
    constructor
    · exact Set.disjoint_left.mpr fun v hL hR ↦ (mem_filter.mp hR).2 (mem_filter.mp hL).2
    · intro v w h
      have hne := hc h
      simp only [L, R, mem_coe, mem_filter, mem_univ, true_and]
      revert hne
      cases c v <;> cases c w <;> cases b <;> decide
  calc
    _ = ∑ v ∈ L, H.degree v := (isBipartiteWith_sum_degrees_eq_card_edges bip).symm
    _ ≤ ∑ _ ∈ L, D := sum_le_sum fun v _ ↦ hD v
    _ = _ := by simp [L]

/-- A host with `n * D ≤ Q * e` has a core of minimum degree
`2 * ⌊D / (4Q)⌋` that still has `n * D ≤ 2Q * e(core)`. In particular,
*both* of its color classes contain at least `n / (2Q)` vertices. -/
theorem exists_dense_degree_core [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : V → Bool} {Q D : ℕ} (hc : ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w)
    (hD : ∀ v, H.degree v ≤ D) (hpos : 0 < D)
    (hdense : Fintype.card V * D ≤ Q * #H.edgeFinset) :
    open Classical in ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (e : Copy K H),
      (∀ w, 2 * (D / (4 * Q)) ≤ K.degree w) ∧
      Fintype.card V * D ≤ 2 * Q * #K.edgeFinset ∧
      ∀ b : Bool, Fintype.card V ≤ 2 * Q * #{w : Fin m | c (e w) = b} := by
  classical
  let d := D / (4 * Q)
  obtain ⟨m, K, ⟨e⟩, hmin, hloss⟩ := exists_pruned_copy H (2 * d)
  have h₁ := hdense.trans (Nat.mul_le_mul_left Q hloss)
  have h₂ := Nat.mul_le_mul_left (Fintype.card V) (Nat.div_mul_le_self D (4 * Q))
  change Fintype.card V * (d * (4 * Q)) ≤ _ at h₂
  have hkeep : Fintype.card V * D ≤ 2 * Q * #K.edgeFinset := by nlinarith only [h₁, h₂]
  refine ⟨m, K, e, hmin, hkeep, fun b ↦ Nat.le_of_mul_le_mul_right ?_ hpos⟩
  have upper (w : Fin m) : K.degree w ≤ D := (e.degree_le w).trans (hD (e w))
  have proper : ∀ ⦃v w⦄, K.Adj v w → c (e v) ≠ c (e w) := fun _ _ h ↦ hc (e.toHom.map_adj h)
  simpa only [Function.comp_apply, Nat.mul_assoc] using
    hkeep.trans (Nat.mul_le_mul_left (2 * Q) (card_edges_le_shore_mul (c := c ∘ e) proper upper b))

/-- The oriented copies of a whole template graph. `Placement` is this type
applied to an induced shape and the restriction of its template coloring. -/
abbrev ShoreCopy (T : SimpleGraph X) (H : SimpleGraph V) (s : X → Bool) (c : V → Bool) :=
  {f : Copy T H // ∀ x, c (f x) = s x}

variable {T : SimpleGraph X} {H : SimpleGraph V} {s : X → Bool} {c : V → Bool}

/-- Adjoin one leaf to an oriented copy using a fresh neighbor of the parent's
image. Two proper `Bool` colorings must agree at the new leaf if they agree at
its parent. -/
private theorem exists_leaf_extension
    (hs : ∀ ⦃x y⦄, T.Adj x y → s x ≠ s y) (hc : ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w)
    {l : X} (p : ({l}ᶜ : Set X)) (hp : T.Adj l p) (hu : ∀ x, T.Adj l x → x = p)
    (f : ShoreCopy (T.induce ({l}ᶜ : Set X)) H (fun x ↦ s x) c) (y : V)
    (hy : H.Adj (f.val p) y) (hfresh : y ∉ Set.range f.val) :
    ∃ g : ShoreCopy T H s c, g.val l = y ∧ ∀ x : ({l}ᶜ : Set X), g.val x = f.val x := by
  classical
  let F : X ↪ V := (Equiv.optionSubtypeNe l).symm.toEmbedding.trans
    (f.val.toEmbedding.optionElim y hfresh)
  have hl : F l = y := by
    change f.val.toEmbedding.optionElim y hfresh ((Equiv.optionSubtypeNe l).symm l) = y
    rw [Equiv.optionSubtypeNe_symm_self]
    rfl
  have ho (x : ({l}ᶜ : Set X)) : F x.val = f.val x := by
    change f.val.toEmbedding.optionElim y hfresh ((Equiv.optionSubtypeNe l).symm x.val) = _
    rw [Equiv.optionSubtypeNe_symm_of_ne (Set.mem_compl_singleton_iff.mp x.prop)]
    rfl
  have hedge {a b : X} (hab : T.Adj a b) : H.Adj (F a) (F b) := by
    by_cases ha : a = l
    · subst a
      rw [hu b hab, hl, ho p]
      exact hy.symm
    by_cases hb : b = l
    · subst b
      rw [hu a hab.symm, ho p, hl]
      exact hy
    rw [ho ⟨a, ha⟩, ho ⟨b, hb⟩]
    exact f.val.toHom.map_adj (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab
  have hcolor (x : X) : c (F x) = s x := by
    by_cases hx : x = l
    · subst x
      rw [hl, Bool.eq_not_of_ne (hc hy.symm), f.prop p, Bool.eq_not_of_ne (hs hp)]
    · rw [ho ⟨x, hx⟩]
      exact f.prop ⟨x, hx⟩
  exact ⟨⟨⟨⟨F, fun {_ _} h ↦ hedge h⟩, F.injective⟩, hcolor⟩, hl, ho⟩

/-- With enough unused neighbors, every placement after deleting a leaf has at
least `d` extensions, with different partial placements giving disjoint families. -/
theorem card_shoreCopy_mul_le_of_leaf [Fintype X] [Fintype V] [DecidableRel H.Adj]
    (hs : ∀ ⦃x y⦄, T.Adj x y → s x ≠ s y) (hc : ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w)
    {l : X} (hleaf : ∃! x, T.Adj l x) {d : ℕ}
    (hmin : ∀ v, d + (Fintype.card X - 1) ≤ H.degree v) :
    Nat.card (ShoreCopy (T.induce ({l}ᶜ : Set X)) H (fun x ↦ s x) c) * d ≤
      Nat.card (ShoreCopy T H s c) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let W := ({l}ᶜ : Set X)
  let P := ShoreCopy (T.induce W) H (fun x ↦ s x) c
  obtain ⟨u, hu, uniq⟩ := hleaf
  let p : W := ⟨u, hu.ne.symm⟩
  let N (f : P) := H.neighborFinset (f.val p) \ univ.map f.val.toEmbedding
  have hW : Fintype.card W = Fintype.card X - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_unique (α := ({l} : Set X))]
  have hN (f : P) : d ≤ #(N f) := by
    have h₁ := hmin (f.val p)
    have h₂ := le_card_sdiff (univ.map f.val.toEmbedding) (H.neighborFinset (f.val p))
    simp only [card_map, card_univ, hW, card_neighborFinset_eq_degree] at h₂
    dsimp only [N]
    omega
  have good (f : P) (y : N f) : ∃ g : ShoreCopy T H s c,
      g.val l = y.val ∧ ∀ x : W, g.val x = f.val x := by
    apply exists_leaf_extension hs hc p hu uniq f y.val
    · exact (H.mem_neighborFinset _ _).mp (mem_sdiff.mp y.prop).1
    · rintro ⟨x, hx⟩
      exact (mem_sdiff.mp y.prop).2 (mem_map.mpr ⟨x, mem_univ _, hx⟩)
  let grow : ((f : P) × ↑(N f)) → ShoreCopy T H s c := fun ⟨f, y⟩ ↦ (good f y).choose
  have inj : Injective grow := by
    rintro ⟨f, y⟩ ⟨g, z⟩ he
    have eqf : f = g := by
      apply Subtype.ext
      apply Copy.ext
      intro x
      exact ((good f y).choose_spec.2 x).symm.trans <|
        (congrArg (fun t : ShoreCopy T H s c ↦ t.val x.val) he).trans ((good g z).choose_spec.2 x)
    subst g
    have eqy : y = z := Subtype.ext <| (good f y).choose_spec.1.symm.trans <|
      (congrArg (fun t : ShoreCopy T H s c ↦ t.val l) he).trans (good f z).choose_spec.1
    subst z
    rfl
  have hcard := Fintype.card_le_of_injective grow inj
  calc
    _ = ∑ _ : P, d := by simp [P, W]
    _ ≤ ∑ f : P, #(N f) := sum_le_sum fun f _ ↦ hN f
    _ ≤ _ := by simpa only [Fintype.card_sigma, Fintype.card_coe] using hcard

/-- Grow a tree starting on the prescribed shore of `r`. At the step adding a
new leaf there are at most `card X - 1` previously used host vertices to avoid. -/
theorem card_shoreCopy_tree [Fintype X] [Fintype V] [DecidableRel H.Adj] (ht : T.IsTree)
    (hs : ∀ ⦃x y⦄, T.Adj x y → s x ≠ s y) (hc : ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w)
    (r : X) {d : ℕ} (hmin : ∀ v, d + (Fintype.card X - 1) ≤ H.degree v) :
    #{v : V | c v = s r} * d ^ (Fintype.card X - 1) ≤ Nat.card (ShoreCopy T H s c) := by
  classical
  generalize hn : Fintype.card X = n
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h₁ : n ≤ 1
    · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (hn.le.trans h₁)
      let F (v : {v // c v = s r}) : ShoreCopy T H s c :=
        ⟨⟨⟨fun _ ↦ v.val, fun {x y} h ↦ (h.ne (Subsingleton.elim x y)).elim⟩,
           fun _ _ _ ↦ Subsingleton.elim ..⟩,
         fun x ↦ v.prop.trans (congrArg s (Subsingleton.elim r x))⟩
      have bound := Nat.card_le_card_of_injective F (by
        intro v w h
        exact Subtype.ext (congrArg (fun t : ShoreCopy T H s c ↦ t.val r) h))
      calc
        _ = Nat.card {v // c v = s r} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, show n - 1 = 0 by omega,
            pow_zero, mul_one]
        _ ≤ _ := bound
    · have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab, ha, hb⟩ := ht.exists_ne_and_degree_eq_one
      obtain ⟨l, hr, hl⟩ : ∃ l : X, r ≠ l ∧ T.degree l = 1 := by
        by_cases h : r = a
        · exact ⟨b, h ▸ hab, hb⟩
        · exact ⟨a, h, ha⟩
      let W := ({l}ᶜ : Set X)
      have hW : Fintype.card W = n - 1 := by
        rw [Fintype.card_compl_set, Fintype.card_unique (α := ({l} : Set X)), hn]
      have ht' : (T.induce W).IsTree :=
        ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hl, ht.isAcyclic.induce W⟩
      have hs' : ∀ ⦃x y : W⦄, (T.induce W).Adj x y → s x ≠ s y := fun _ _ h ↦ hs h
      have hmin' (v) : d + (Fintype.card W - 1) ≤ H.degree v := by
        have := hmin v
        omega
      have ih' := ih (n - 1) (by omega) ht' hs' (⟨r, hr⟩ : W) hmin' hW
      have hpow : d ^ (n - 1) = d ^ (n - 1 - 1) * d := by
        nth_rw 1 [show n - 1 = (n - 1 - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpow, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right d ih').trans
        (card_shoreCopy_mul_le_of_leaf hs hc (degree_eq_one_iff_existsUnique_adj.mp hl) hmin)

/-- Postcomposition with a copy into the host preserves the induced shore
condition and cannot identify different placements. -/
theorem card_shoreCopy_comp_le [Fintype X] [Fintype V] {W : Type*} {K : SimpleGraph W}
    (e : Copy K H) :
    Nat.card (ShoreCopy T K s (fun w ↦ c (e w))) ≤ Nat.card (ShoreCopy T H s c) := by
  classical
  let F (f : ShoreCopy T K s (fun w ↦ c (e w))) : ShoreCopy T H s c := ⟨e.comp f.val, f.prop⟩
  apply Nat.card_le_card_of_injective F
  intro f g he
  apply Subtype.ext
  exact Copy.ext fun x ↦ e.injective (congrArg (fun t : ShoreCopy T H s c ↦ t.val x) he)

/-- A dense bounded-degree bipartite host contains a positive fraction of the
natural `n * D^(|B|-1)` scale of oriented placements of every tree shape.
Both constants are explicit; neither depends on the host or its coloring. -/
theorem card_placements_lower [Fintype V] [DecidableRel H.Adj] {B : Part X} {Q D : ℕ}
    (hB : (Shape B T).IsTree) (hs : ∀ ⦃x y⦄, T.Adj x y → s x ≠ s y)
    (hc : ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w) (hQ : 0 < Q) (hD : ∀ v, H.degree v ≤ D)
    (hlarge : 4 * Q * (B.verts.card + 1) ≤ D) (hdense : Fintype.card V * D ≤ Q * #H.edgeFinset) :
    open Classical in Fintype.card V * D ^ (B.verts.card - 1) ≤
      (2 * Q * (8 * Q) ^ (B.verts.card - 1)) * Fintype.card (Placement T B H s c) := by
  classical
  let d := D / (4 * Q)
  let k := B.verts.card - 1
  have hpos : 0 < 4 * Q := by positivity
  have hd : B.verts.card + 1 ≤ d := (Nat.le_div_iff_mul_le hpos).mpr (by
    simpa only [Nat.mul_comm (4 * Q)] using hlarge)
  have hscale : D ≤ 8 * Q * d := calc
    D ≤ 4 * Q * (d + 1) := (Nat.lt_mul_div_succ D hpos).le
    _ ≤ 4 * Q * (2 * d) := Nat.mul_le_mul_left _ (by omega)
    _ = 8 * Q * d := by ring
  obtain ⟨m, K, e, hmin, _, hshore⟩ :=
    exists_dense_degree_core hc hD (lt_of_lt_of_le (by positivity) hlarge) hdense
  let r : B.verts := hB.nonempty.some
  have hbcard : Fintype.card (B.verts : Set X) = B.verts.card := Fintype.card_coe _
  have hmin' (w : Fin m) : d + (Fintype.card (B.verts : Set X) - 1) ≤ K.degree w := by
    rw [hbcard]
    exact (show d + (B.verts.card - 1) ≤ 2 * d by omega).trans (hmin w)
  have hs' : ∀ ⦃x y : B.verts⦄, (Shape B T).Adj x y → s x.val ≠ s y.val := fun _ _ h ↦ hs h
  have hc' : ∀ ⦃v w⦄, K.Adj v w → c (e v) ≠ c (e w) := fun _ _ h ↦ hc (e.toHom.map_adj h)
  have hcount : #{w : Fin m | c (e w) = s r.val} * d ^ k ≤ Nat.card (Placement T B H s c) := by
    apply le_trans ?_ (card_shoreCopy_comp_le (T := Shape B T) (s := fun x ↦ s x.val) (c := c) e)
    simpa only [hbcard, k] using card_shoreCopy_tree hB hs' hc' r hmin'
  rw [← Nat.card_eq_fintype_card (α := Placement T B H s c)]
  calc
    Fintype.card V * D ^ k ≤ (2 * Q * #{w : Fin m | c (e w) = s r.val}) * (8 * Q * d) ^ k :=
      Nat.mul_le_mul (hshore (s r.val)) (Nat.pow_le_pow_left hscale k)
    _ = (2 * Q * (8 * Q) ^ k) * (#{w : Fin m | c (e w) = s r.val} * d ^ k) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcount

/-- Host-uniform natural reciprocal constants, in existential form. Includes
singleton templates, and does not even require the host to be nonempty. -/
theorem exists_card_placements_lower {B : Part X} (hB : (Shape B T).IsTree)
    (hs : ∀ ⦃x y⦄, T.Adj x y → s x ≠ s y) (Q : ℕ) (hQ : 0 < Q) :
    open Classical in ∃ Λ D₀ : ℕ, 0 < Λ ∧ 0 < D₀ ∧
      ∀ (V : Type v) [Fintype V] (H : SimpleGraph V) (c : V → Bool) (D : ℕ),
        (∀ ⦃v w⦄, H.Adj v w → c v ≠ c w) → (∀ v, H.degree v ≤ D) → D₀ ≤ D →
        Fintype.card V * D ≤ Q * #H.edgeFinset →
        Fintype.card V * D ^ (B.verts.card - 1) ≤ Λ * Fintype.card (Placement T B H s c) := by
  classical
  refine ⟨2 * Q * (8 * Q) ^ (B.verts.card - 1), 4 * Q * (B.verts.card + 1),
    by positivity, by positivity, ?_⟩
  intro V _ H c D hc hD hlarge hdense
  exact card_placements_lower hB hs hc hQ hD hlarge hdense

end Erdos571.Port
