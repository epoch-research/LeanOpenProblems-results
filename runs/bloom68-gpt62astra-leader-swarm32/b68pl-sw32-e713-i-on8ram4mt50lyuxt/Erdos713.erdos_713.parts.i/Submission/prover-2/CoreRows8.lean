import Submission.OrientedCore8

/-! # Adapters for a selected bipartite arc set in an ordinary host graph -/

namespace Erdos713.OrientedCore

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The natural relation on the two active side types. -/
def coreRel (E : Finset (V × V)) (X Y : Finset V) (x : X) (y : Y) : Prop :=
  (x.val,y.val) ∈ E

instance (E : Finset (V × V)) (X Y : Finset V) : DecidableRel (coreRel E X Y) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∈ E))

omit [DecidableEq V] in
theorem card_filter_subtype (S : Finset V) (p : V → Prop) [DecidablePred p] :
    (univ.filter fun x : S ↦ p x.val).card = (S.filter p).card := by
  rw [← attach_eq_univ,filter_attach,card_map,card_attach]

@[simp] theorem row_card (E : Finset (V × V)) (X Y : Finset V) (x : X) :
    (univ.filter (coreRel E X Y x)).card = (outNeighbors E Y x.val).card :=
  card_filter_subtype Y fun y ↦ (x.val,y) ∈ E

@[simp] theorem col_card (E : Finset (V × V)) (X Y : Finset V) (y : Y) :
    (univ.filter fun x ↦ coreRel E X Y x y).card = (inNeighbors E X y.val).card :=
  card_filter_subtype X fun x ↦ (x,y.val) ∈ E

private theorem row_fiber (E : Finset (V × V)) (X Y : Finset V) (x : V) (hx : x ∈ X) :
    ((arcs E X Y).filter fun e ↦ e.1 = x).card = (outNeighbors E Y x).card := by
  refine card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h; rcases mem_filter.mp h with ⟨hab, rfl⟩
    rcases mem_arcs.mp hab with ⟨hE, -, hb⟩; exact mem_filter.mpr ⟨hb,hE⟩
  · rintro ⟨a,b⟩ hab ⟨c,z⟩ hcz e
    have h1 := (mem_filter.mp hab).2; have h2 := (mem_filter.mp hcz).2
    exact Prod.ext (h1.trans h2.symm) e
  · intro y hy; obtain ⟨hY,hE⟩ := mem_filter.mp hy
    exact ⟨(x,y), mem_filter.mpr ⟨mem_arcs.mpr ⟨hE,hx,hY⟩,rfl⟩, rfl⟩

private theorem col_fiber (E : Finset (V × V)) (X Y : Finset V) (y : V) (hy : y ∈ Y) :
    ((arcs E X Y).filter fun e ↦ e.2 = y).card = (inNeighbors E X y).card := by
  refine card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h; rcases mem_filter.mp h with ⟨hab,rfl⟩
    rcases mem_arcs.mp hab with ⟨hE,ha,-⟩; exact mem_filter.mpr ⟨ha,hE⟩
  · intro p hp q hq e
    exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro x hx; obtain ⟨hX,hE⟩ := mem_filter.mp hx
    exact ⟨(x,y), mem_filter.mpr ⟨mem_arcs.mpr ⟨hE,hX,hy⟩,rfl⟩, rfl⟩

/-- Counting all rows recovers the arc mass without any multiplicity loss. -/
theorem sum_outNeighbors (E : Finset (V × V)) (X Y : Finset V) :
    ∑ x ∈ X, (outNeighbors E Y x).card = (arcs E X Y).card := by
  calc _ = ∑ x ∈ X, ((arcs E X Y).filter fun e ↦ e.1 = x).card :=
          sum_congr rfl fun _ hx ↦ (row_fiber E X Y _ hx).symm
       _ = _ := by
         rw [sum_card_fiberwise_eq_card_filter (arcs E X Y) X Prod.fst,
           filter_eq_self.mpr fun e he ↦ (mem_arcs.mp he).2.1]

theorem sum_inNeighbors (E : Finset (V × V)) (X Y : Finset V) :
    ∑ y ∈ Y, (inNeighbors E X y).card = (arcs E X Y).card := by
  calc _ = ∑ y ∈ Y, ((arcs E X Y).filter fun e ↦ e.2 = y).card :=
          sum_congr rfl fun _ hy ↦ (col_fiber E X Y _ hy).symm
       _ = _ := by
         rw [sum_card_fiberwise_eq_card_filter (arcs E X Y) Y Prod.snd,
           filter_eq_self.mpr fun e he ↦ (mem_arcs.mp he).2.2]

/-- Since X and Y are physically disjoint, inclusion of their sum type into the
host vertex type is an embedding. -/
def sideEmbedding (X Y : Finset V) (hXY : Disjoint X Y) : X ⊕ Y ↪ V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (a|b) (c|z) hab
    · exact congrArg Sum.inl <| Subtype.ext hab
    · change a.val = z.val at hab
      exact ((disjoint_left.mp hXY a.property) (hab.symm ▸ z.property)).elim
    · change b.val = c.val at hab
      exact ((disjoint_left.mp hXY c.property) (hab ▸ b.property)).elim
    · exact congrArg Sum.inr <| Subtype.ext hab

variable [Fintype V]

/-- Bounds for both active vertex parts. Small parts cannot support many arcs
under the global degree cap. -/
theorem part_mass (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (V × V))
    (hE : ∀ e ∈ E, G.Adj e.1 e.2) (X Y : Finset V) (D : ℕ) (hD : ∀ v, G.degree v ≤ D) :
    (∀ x : X, (univ.filter (coreRel E X Y x)).card ≤ D) ∧
    (∀ y : Y, (univ.filter fun x ↦ coreRel E X Y x y).card ≤ D) ∧
    (arcs E X Y).card ≤ X.card * D ∧ (arcs E X Y).card ≤ Y.card * D := by
  have h₁ (x : V) : (outNeighbors E Y x).card ≤ D := by
    have h : outNeighbors E Y x ⊆ G.neighborFinset x := fun y hy ↦
      (G.mem_neighborFinset x y).mpr (hE (x,y) (mem_filter.mp hy).2)
    exact (card_le_card h).trans ((G.card_neighborFinset_eq_degree x).le.trans (hD _))
  have h₂ (y : V) : (inNeighbors E X y).card ≤ D := by
    have h : inNeighbors E X y ⊆ G.neighborFinset y := fun x hx ↦
      (G.mem_neighborFinset y x).mpr (hE (x,y) (mem_filter.mp hx).2).symm
    exact (card_le_card h).trans ((G.card_neighborFinset_eq_degree y).le.trans (hD _))
  refine ⟨fun x ↦ (row_card ..).le.trans (h₁ x), fun y ↦ (col_card ..).le.trans (h₂ y), ?_, ?_⟩
  · rw [← sum_outNeighbors]
    simpa using (sum_le_sum fun x (_ : x ∈ X) ↦ h₁ x)
  · rw [← sum_inNeighbors]
    simpa using (sum_le_sum fun y (_ : y ∈ Y) ↦ h₂ y)

/-- A complete bipartite-row extraction with lower and upper degrees, the
retained edge mass and lower bounds on both side cardinalities. Here the
orientation is prescribed by `E`. Swap the side names and use the converse
relation when it is the tail, not the head, that is a light endpoint. -/
theorem exists_core_rows (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (V × V)) (d D : ℕ) (hE : ∀ e ∈ E, G.Adj e.1 e.2)
    (he : 0 < E.card) (hd : 8 * (d * Fintype.card V) ≤ E.card) (hD : ∀ v, G.degree v ≤ D) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ x : X, d ≤ (univ.filter (coreRel E X Y x)).card ∧
        (univ.filter (coreRel E X Y x)).card ≤ D) ∧
      (∀ y : Y, d ≤ (univ.filter fun x ↦ coreRel E X Y x y).card ∧
        (univ.filter fun x ↦ coreRel E X Y x y).card ≤ D) ∧
      E.card ≤ 8 * (arcs E X Y).card ∧ E.card ≤ 8 * (X.card * D) ∧ E.card ≤ 8 * (Y.card * D) := by
  obtain ⟨X,Y,hXY,hx,hy,hl,hr,hm⟩ := exists_oriented_core E d (fun e h ↦ (hE e h).ne) he hd
  obtain ⟨hlu,hru,hLm,hRm⟩ := part_mass G E hE X Y D hD
  exact ⟨X,Y,hXY,hx,hy,fun x ↦ ⟨(hl x x.property).trans (row_card ..).ge,hlu x⟩,
    fun y ↦ ⟨(hr y y.property).trans (col_card ..).ge,hru y⟩,
    hm, hm.trans (Nat.mul_le_mul_left _ hLm), hm.trans (Nat.mul_le_mul_left _ hRm)⟩

omit [DecidableEq V] in
/-- Counting transport into the host: a subtype filter is bounded by any
ambient filter containing all its underlying members. -/
theorem card_active_le {S : Finset V} (p : S → Prop) [DecidablePred p]
    (q : V → Prop) [DecidablePred q] (h : ∀ x : S, p x → q x.val) :
    (univ.filter p).card ≤ (univ.filter q).card := by
  exact card_le_card_of_injOn (fun x : S ↦ x.val)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp hx).2⟩)
    (Subtype.val_injective.injOn)

private theorem card_high_row_aux {A B : Finset V} (R : A → B → Prop) [DecidableRel R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hR : ∀ x y, R x y → G.Adj x.val y.val)
    (x : A) (z K : ℕ)
    (hK : (univ.filter fun y : V ↦ z < (univ.filter fun w : V ↦ G.Adj x.val w ∧ G.Adj y w).card).card ≤ K) :
    (univ.filter fun y : A ↦ y = x ∨ z <
      (univ.filter fun w : B ↦ R x w ∧ R y w).card).card ≤ K + 1 := by
  let U := univ.filter fun y : V ↦ z < (univ.filter fun w ↦ G.Adj x.val w ∧ G.Adj y w).card
  have h₁ : (univ.filter fun y : A ↦ y = x ∨ z <
      (univ.filter fun w : B ↦ R x w ∧ R y w).card).card ≤ (insert x.val U).card := by
    apply card_le_card_of_injOn (fun y : A ↦ y.val)
    · intro y hy
      rcases (mem_filter.mp hy).2 with h | hh
      · exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · refine mem_insert_of_mem <| mem_filter.mpr ⟨mem_univ _, hh.trans_le ?_⟩
        exact card_active_le _ _ (fun w hw ↦ ⟨hR x w hw.1, hR y w hw.2⟩)
    · exact Subtype.val_injective.injOn
  exact h₁.trans <| (card_insert_le ..).trans (Nat.add_le_add_right hK 1)

/-- Codegree-partner (including the diagonal) bound on either orientation of
the active support. Note the harmless `+ 1` from forcing diagonal exclusion.
These bounds are often desirable for a second, tinier threshold than the
physical palette heavy-neighbor cutoff. -/
theorem high_rows_cols {X Y : Finset V} (R : X → Y → Prop) [DecidableRel R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hR : ∀ x y, R x y → G.Adj x.val y.val)
    (z K : ℕ)
    (hK : ∀ v : V, (univ.filter fun w : V ↦ z <
      (univ.filter fun a : V ↦ G.Adj v a ∧ G.Adj w a).card).card ≤ K) :
    (∀ x : X, (univ.filter fun x' : X ↦ x' = x ∨ z <
      (univ.filter fun u : Y ↦ R x u ∧ R x' u).card).card ≤ K+1) ∧
    (∀ y : Y, (univ.filter fun y' : Y ↦ y' = y ∨ z <
      (univ.filter fun v : X ↦ R v y ∧ R v y').card).card ≤ K+1) :=
  ⟨fun x ↦ card_high_row_aux R G hR _ z K (hK x), fun y ↦
    card_high_row_aux (fun a b ↦ R b a) G (fun a b h ↦ (hR b a h).symm) _ z K (hK y)⟩

end Erdos713.OrientedCore

