import FormalConjecturesUtil

/-! # Clean rooted powers

A copy index is retained on unrooted vertices and forgotten on roots. When the
roots are independent, every edge still determines the copy it came from.
-/

namespace Erdos571.Alg

open SimpleGraph

variable {R U : Type} (T : SimpleGraph (R ⊕ U))

/-- The union of `t` copies of `T` identifying their roots (`R`), with all
unrooted vertices (`U`) private to their own copy. For `t = 0` even the roots
have no edges, since the union has no summands. -/
noncomputable def cleanPower (t : ℕ) : SimpleGraph (R ⊕ (Fin t × U)) where
  Adj
    | .inl r, .inl r' => 0 < t ∧ T.Adj (.inl r) (.inl r')
    | .inl r, .inr y => T.Adj (.inl r) (.inr y.2)
    | .inr x, .inl r => T.Adj (.inr x.2) (.inl r)
    | .inr x, .inr y => x.1 = y.1 ∧ T.Adj (.inr x.2) (.inr y.2)
  symm.symm a b := by
    cases a <;> cases b
    · exact fun h => ⟨h.1, h.2.symm⟩
    · exact fun h => h.symm
    · exact fun h => h.symm
    · exact fun h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl a := by cases a <;> exact fun h => T.irrefl h.2

@[simp] theorem cleanPower_adj_inl_inl {t : ℕ} (r r' : R) :
    (cleanPower T t).Adj (.inl r) (.inl r') ↔ 0 < t ∧ T.Adj (.inl r) (.inl r') := Iff.rfl

@[simp] theorem cleanPower_adj_inl_inr {t : ℕ} (r : R) (y : Fin t × U) :
    (cleanPower T t).Adj (.inl r) (.inr y) ↔ T.Adj (.inl r) (.inr y.2) := Iff.rfl

@[simp] theorem cleanPower_adj_inr_inl {t : ℕ} (x : Fin t × U) (r : R) :
    (cleanPower T t).Adj (.inr x) (.inl r) ↔ T.Adj (.inr x.2) (.inl r) := Iff.rfl

@[simp] theorem cleanPower_adj_inr_inr {t : ℕ} (x y : Fin t × U) :
    (cleanPower T t).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ T.Adj (.inr x.2) (.inr y.2) := Iff.rfl

instance (t : ℕ) [DecidableRel T.Adj] : DecidableRel (cleanPower T t).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [cleanPower] <;> infer_instance

/-- Inclusion of the `i`-th copy of the base graph. -/
def powerCopy {t : ℕ} (i : Fin t) : Copy T (cleanPower T t) := by
  let e := (Function.Embedding.refl R).sumMap (Function.Embedding.sectR i U)
  refine ⟨⟨e, ?_⟩, e.injective⟩
  rintro (r | u) (r' | v) h
  · exact ⟨i.pos, h⟩
  · exact h
  · exact h
  · exact ⟨rfl, h⟩

@[simp] theorem powerCopy_inl {t : ℕ} (i : Fin t) (r : R) :
    powerCopy T i (.inl r) = .inl r := rfl

@[simp] theorem powerCopy_inr {t : ℕ} (i : Fin t) (u : U) :
    powerCopy T i (.inr u) = .inr (i, u) := rfl

/-- Folding all copies back to the base graph preserves adjacency. -/
def powerForget (t : ℕ) : cleanPower T t →g T where
  toFun := Sum.map id Prod.snd
  map_rel' := by
    rintro (r | x) (r' | y) h
    · exact h.2
    · exact h
    · exact h
    · exact h.2

/-- Select copies by an injection on their indices, leaving all roots fixed. -/
def power_select {s t : ℕ} (f : Fin s ↪ Fin t) : Copy (cleanPower T s) (cleanPower T t) := by
  let e := (Function.Embedding.refl R).sumMap (f.prodMap (.refl U))
  refine ⟨⟨e, ?_⟩, e.injective⟩
  rintro (r | x) (r' | y) h
  · exact ⟨(f ⟨0, h.1⟩).pos, h.2⟩
  · exact h
  · exact h
  · exact ⟨congrArg f h.1, h.2⟩

@[simp] theorem power_select_inl {s t : ℕ} (f : Fin s ↪ Fin t) (r : R) :
    power_select T f (.inl r) = .inl r := rfl

@[simp] theorem power_select_inr {s t : ℕ} (f : Fin s ↪ Fin t) (i : Fin s) (u : U) :
    power_select T f (.inr (i, u)) = .inr (f i, u) := rfl

/-- With independent roots, at least one end of a dart is private. Its index
and the projection of the dart recover the summand and the original dart. -/
private noncomputable def powerDartEquiv (hR : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r')) (s : ℕ) :
    Fin s × T.Dart ≃ (cleanPower T s).Dart where
  toFun p := (powerCopy T p.1).toHom.mapDart p.2
  invFun
    | ⟨(.inl r, .inl r'), h⟩ => (hR r r' h.2).elim
    | d@⟨(.inl _, .inr (i, _)), _⟩
    | d@⟨(.inr (i, _), _), _⟩ => (i, (powerForget T s).mapDart d)
  left_inv := by
    rintro ⟨i, ⟨⟨r | u, r' | v⟩, h⟩⟩
    · exact (hR r r' h).elim
    all_goals rfl
  right_inv := by
    rintro ⟨⟨r | ⟨i, u⟩, r' | ⟨j, v⟩⟩, h⟩
    · exact (hR r r' h.2).elim
    · rfl
    · rfl
    · obtain rfl : i = j := h.1
      rfl

open Classical in
/-- Each copy contributes all its edges without duplication when the roots are independent. -/
theorem power_edge_count [Fintype R] [Fintype U] [DecidableRel T.Adj]
    (hR : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r')) (s : ℕ) :
    (cleanPower T s).edgeFinset.card = s * T.edgeFinset.card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  simpa only [Fintype.card_prod, Fintype.card_fin, dart_card_eq_twice_card_edges,
    mul_left_comm s 2] using (Fintype.card_congr (powerDartEquiv T hR s)).symm

/-- In a positive power, every vertex lies in at least one copy, where it
has a neighbor if its original vertex did. -/
theorem power_no_isolates (hni : ∀ x, ∃ y, T.Adj x y) {t : ℕ} (ht : 0 < t) :
    ∀ v, ∃ w, (cleanPower T t).Adj v w := by
  have lift (i : Fin t) (x : R ⊕ U) : ∃ w, (cleanPower T t).Adj (powerCopy T i x) w := by
    obtain ⟨y, hy⟩ := hni x
    exact ⟨_, (powerCopy T i).toHom.map_adj hy⟩
  rintro (r | ⟨i, u⟩)
  · exact lift ⟨0, ht⟩ (.inl r)
  · exact lift i (.inr u)

/-- Use the same base bicoloring on all copies, so their colors agree at the roots. -/
theorem power_bipartite (hT : T.IsBipartite) (t : ℕ) : (cleanPower T t).IsBipartite :=
  Colorable.of_hom (powerForget T t) hT

/-- The star with its `b` leaves as roots and a single private center. -/
abbrev rootedStar (b : ℕ) : SimpleGraph (Fin b ⊕ Fin 1) :=
  completeBipartiteGraph (Fin b) (Fin 1)

theorem star_roots_independent (b : ℕ) (r r' : Fin b) :
    ¬ (rootedStar b).Adj (.inl r) (.inl r') := by simp [rootedStar]

theorem star_bipartite (b : ℕ) : (rootedStar b).IsBipartite := by
  simpa using (CompleteBipartiteGraph.bicoloring (Fin b) (Fin 1)).colorable

open Classical in
theorem star_edge_count (b : ℕ) : (rootedStar b).edgeFinset.card = b := by
  simpa [rootedStar, edgeFinset, Set.encard_eq_coe_toFinset_card] using
    (encard_edgeSet_completeBipartiteGraph (W₁ := Fin b) (W₂ := Fin 1))

theorem star_no_isolates {b : ℕ} (hb : 0 < b) : ∀ x, ∃ y, (rootedStar b).Adj x y := by
  rintro (r | u)
  · exact ⟨.inr 0, by simp [rootedStar]⟩
  · exact ⟨.inl ⟨0, hb⟩, by simp [rootedStar]⟩

/-- Each private center is determined by its copy index. This gives `K_{b,t}`
for every `t` (also when one side is empty). -/
def star_power_iso (b t : ℕ) :
    cleanPower (rootedStar b) t ≃g completeBipartiteGraph (Fin b) (Fin t) where
  toEquiv := (Equiv.refl _).sumCongr (Equiv.prodUnique (Fin t) (Fin 1))
  map_rel_iff' := by rintro (r | x) (r' | y) <;> simp [rootedStar]

@[simp] theorem star_power_iso_inl (b t : ℕ) (r : Fin b) :
    star_power_iso b t (.inl r) = .inl r := rfl

@[simp] theorem star_power_iso_inr (b t : ℕ) (i : Fin t) (u : Fin 1) :
    star_power_iso b t (.inr (i, u)) = .inr i := rfl

end Erdos571.Alg
