import FormalConjecturesUtil

/-! Auxiliary finite counting and embedding for light paths and their anchored shadow. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos571.Light

/-- A fiber at least as large as the average, in a division-free form. -/
theorem largeFiber {A B : Type*} [Fintype B] [Nonempty B] (s : Finset A) (f : A → B) :
    ∃ z : B, s.card ≤ Fintype.card B * (s.filter (f · = z)).card := by
  classical
  obtain ⟨z, -, hz⟩ := (univ : Finset B).exists_max_image
    (fun z => (s.filter (f · = z)).card) univ_nonempty
  refine ⟨z, ?_⟩
  have he : ∑ i : B, (s.filter (f · = i)).card = s.card := by
    simpa using (sum_fiberwise s f (fun _ => (1 : ℕ)))
  rw [← he]
  simpa [nsmul_eq_mul] using
    (univ.sum_le_card_nsmul (fun i : B => (s.filter (f · = i)).card) _ hz)

/-- An undirected bipartite relation, retaining a named left and right copy. -/
def crossGraph {L R : Type*} (E : Finset (L × R)) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl l, .inr r | .inr r, .inl l => (l,r) ∈ E
    | _, _ => False
  symm := by constructor; rintro (l|r) (l'|r') <;> simp
  loopless := by constructor; rintro (l|r) <;> simp

@[simp] theorem crossGraph_adj_left_right {L R : Type*} (E : Finset (L × R)) (l : L) (r : R) :
    (crossGraph E).Adj (.inl l) (.inr r) ↔ (l,r) ∈ E := Iff.rfl

/-- Every named edge gives a different (unordered) graph edge. -/
theorem card_le_crossGraph {L R : Type*} [Fintype L] [Fintype R] (E : Finset (L × R)) :
    E.card ≤ (crossGraph E).edgeFinset.card := by
  classical
  let f : L × R → Sym2 (L ⊕ R) := fun ⟨x,y⟩ => s(.inl x, .inr y)
  refine card_le_card_of_injOn f (fun ⟨x,y⟩ h => ?_) ?_
  · exact mem_edgeFinset.mpr <| (mem_edgeSet _).mpr h
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    rcases (Sym2.mk_eq_mk_iff (p := (Sum.inl x, Sum.inr y)) (q := (Sum.inl u, Sum.inr v))).mp h with h|h
    · simpa using h
    · simp at h

/-- The canonical bicoloring of a bipartite shadow. -/
theorem crossGraph_proper {L R : Type*} {E : Finset (L × R)} {x y : L ⊕ R}
    (h : (crossGraph E).Adj x y) : x.isRight ≠ y.isRight := by
  cases x <;> cases y <;> simp_all [crossGraph]

private theorem bool_xor_local {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Two bicolorings of a connected graph are aligned up to one global flip. -/
theorem bicoloring_rigidity {W : Type*} {F : SimpleGraph W} (hconn : F.Connected)
    (c h : W → Bool) (hc : ∀ {x y}, F.Adj x y → c x ≠ c y)
    (hh : ∀ {x y}, F.Adj x y → h x ≠ h y) :
    ∃ flip : Bool, ∀ x, h x = (c x ^^ flip) := by
  classical
  obtain ⟨base⟩ := hconn.nonempty
  have he {u v : W} (p : F.Walk u v) : (h u ^^ c u) = (h v ^^ c v) := by
    induction p with
    | nil => rfl
    | cons uv _ ih => exact (bool_xor_local (hh uv) (hc uv)).trans ih
  refine ⟨h base ^^ c base, fun x => ?_⟩
  obtain ⟨p⟩ := hconn base x
  rw [he p]
  cases h x <;> cases c x <;> rfl

/-- More left-to-right pairs than the extremal number force an oriented witness, modulo a flip. -/
theorem exists_shadowCopy {W L R : Type*} [Fintype L] [Fintype R] {F : SimpleGraph W}
    (hc : W → Bool) (hc_prop : ∀ {x y}, F.Adj x y → hc x ≠ hc y)
    (hconn : F.Connected) (E : Finset (L × R))
    (hedges : extremalNumber (Fintype.card L + Fintype.card R) F < E.card) :
    ∃ f : Copy F (crossGraph E), ∃ flip : Bool, ∀ x, (f x).isRight = (hc x ^^ flip) := by
  classical
  obtain ⟨f⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset
    (G := crossGraph E) (H := F) (by simpa using hedges.trans_le (card_le_crossGraph E))
  refine ⟨f, bicoloring_rigidity hconn hc (fun x => (f x).isRight) hc_prop ?_⟩
  exact fun a => crossGraph_proper (f.toHom.map_rel' a)

end Erdos571.Light
