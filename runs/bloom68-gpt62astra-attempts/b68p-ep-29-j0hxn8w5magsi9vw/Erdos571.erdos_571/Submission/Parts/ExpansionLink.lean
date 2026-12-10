import Submission.Parts.Pattern

/-! The bipartite graph of branch pairs of a link. Its colors are the two
summands, **not** the host colors of the underlying branch vertices. -/
namespace ET.Link
open scoped Sym2

variable {V : Type} {G : SimpleGraph V} {c : V → Bool} {k : ℕ} (L : Link G c k)

def side : L.X ⊕ L.Y → Bool
  | .inl _ => false
  | .inr _ => true

private def adjPair : L.X ⊕ L.Y → L.X ⊕ L.Y → Prop
  | .inl x, .inr y | .inr y, .inl x => (x,y) ∈ L.edges
  | _, _ => False

/-- The simple graph with one edge `inl x ~ inr y` for each ordered pair in `L.edges`. -/
def aux : SimpleGraph (L.X ⊕ L.Y) where
  Adj := adjPair L
  symm := ⟨by rintro (x|y) (x'|y') h <;> exact h⟩
  loopless := ⟨by rintro (x|y) <;> exact id⟩

instance auxDecidableRel [DecidableEq L.X] [DecidableEq L.Y] : DecidableRel L.aux.Adj := by
  rintro (x|y) (x'|y') <;> dsimp [aux,adjPair] <;> infer_instance

@[simp] theorem aux_inl_inr (x : L.X) (y : L.Y) : L.aux.Adj (.inl x) (.inr y) ↔ (x,y) ∈ L.edges := Iff.rfl
@[simp] theorem aux_inr_inl (x : L.X) (y : L.Y) : L.aux.Adj (.inr y) (.inl x) ↔ (x,y) ∈ L.edges := Iff.rfl
@[simp] theorem aux_not_inl_inl (x x' : L.X) : ¬ L.aux.Adj (.inl x) (.inl x') := id
@[simp] theorem aux_not_inr_inr (y y' : L.Y) : ¬ L.aux.Adj (.inr y) (.inr y') := id

theorem side_proper ⦃u v : L.X ⊕ L.Y⦄ (h : L.aux.Adj u v) : L.side u ≠ L.side v := by
  cases u <;> cases v <;> simp_all [side]

/-- The endpoint with the indicated link side. -/
def endpoint (e : L.edges) : Bool → L.X ⊕ L.Y
  | false => .inl e.val.1
  | true => .inr e.val.2

theorem edge_of_adj {u v : L.X ⊕ L.Y} (h : L.aux.Adj u v) :
    ∃ e : L.edges, u = L.endpoint e (L.side u) ∧ v = L.endpoint e (!(L.side u)) := by
  rcases u with x|y <;> rcases v with x'|y'
  · exact (L.aux_not_inl_inl _ _ h).elim
  · exact ⟨⟨(x,y'),h⟩,rfl,rfl⟩
  · exact ⟨⟨(x',y),h⟩,rfl,rfl⟩
  · exact (L.aux_not_inr_inr _ _ h).elim

/-- Tagging the ends makes the map from ordered branch pairs to unordered edges injective. -/
def edgeEmb : L.X × L.Y ↪ Sym2 (L.X ⊕ L.Y) where
  toFun p := s(.inl p.1, .inr p.2)
  inj' := by rintro ⟨x,y⟩ ⟨z,w⟩ h; simpa [Sym2.eq_iff] using h

@[simp] theorem edgeEmb_apply (p : L.X × L.Y) : L.edgeEmb p = s(.inl p.1, .inr p.2) := rfl

theorem aux_edgeFinset [Fintype L.aux.edgeSet] : L.aux.edgeFinset = L.edges.map L.edgeEmb := by
  classical
  ext q
  induction q using Sym2.ind with
  | _ u v =>
    rcases u with x|y <;> rcases v with z|w <;>
      simp [SimpleGraph.mem_edgeSet, Finset.mem_map, Prod.exists]

@[simp] theorem card_aux_edgeFinset [Fintype L.aux.edgeSet] : L.aux.edgeFinset.card = L.edges.card := by
  rw [L.aux_edgeFinset,Finset.card_map]

/-- An occurrence of a nonempty clean power necessarily uses a branch pair. -/
theorem edges_nonempty_of_occurs {P : Pat} {t : ℕ} (ht : 0 < t) (hE : Nonempty P.E)
    (h : P.Occurs t L.aux L.side) : L.edges.Nonempty := by
  obtain ⟨f,b,hc,ha⟩ := h
  obtain ⟨e⟩ := hE
  obtain ⟨p,_,_⟩ := L.edge_of_adj (ha ⟨0,ht⟩ e)
  exact ⟨p.val,p.property⟩

theorem aux_adj_of_complete (hall : L.edges = Finset.univ) {u v : L.X ⊕ L.Y}
    (h : L.side u ≠ L.side v) : L.aux.Adj u v := by cases u <;> cases v <;> simp_all [side]

/-- A complete link suffices if each part has room for the corresponding color
class of the clean power. No connectedness or absence of isolates is needed. -/
theorem occurs_of_complete_sides (P : Pat) (t : ℕ) (hall : L.edges = Finset.univ)
    (hX : Fintype.card {v : P.PV t // P.col (P.orig v) = false} ≤ Fintype.card L.X)
    (hY : Fintype.card {v : P.PV t // P.col (P.orig v) = true} ≤ Fintype.card L.Y) :
    P.Occurs t L.aux L.side := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hX
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hY
  let place (v : P.PV t) : L.X ⊕ L.Y := if h : P.col (P.orig v) = false then .inl (f ⟨v,h⟩)
    else .inr (g ⟨v,by simpa using h⟩)
  have hs (v) : L.side (place v) = P.col (P.orig v) := by
    cases h : P.col (P.orig v) <;> simp [place,h,side]
  have hi : Function.Injective place := by
    intro u v h
    have he := (hs u).symm.trans ((congrArg L.side h).trans (hs v))
    cases hu : P.col (P.orig u) <;> rw [hu] at he
    · simp only [place,hu,← he,dif_pos,Sum.inl.injEq] at h
      exact congrArg Subtype.val (f.injective h)
    · simp only [place,hu,← he,Bool.true_eq_false,dif_neg,not_false_eq_true,Sum.inr.injEq] at h
      exact congrArg Subtype.val (g.injective h)
  refine ⟨⟨place,hi⟩,false,by simpa using hs,?_⟩
  intro i e
  apply L.aux_adj_of_complete hall
  change L.side (place _) ≠ L.side (place _)
  simp [hs,P.ec]

/-- Convenient uniform bound for the complete-link alternative of `LinkLemma`. -/
theorem occurs_of_complete (P : Pat) (t : ℕ) (hall : L.edges = Finset.univ)
    (hX : Fintype.card (P.PV t) ≤ Fintype.card L.X) (hY : Fintype.card (P.PV t) ≤ Fintype.card L.Y) :
    P.Occurs t L.aux L.side :=
  L.occurs_of_complete_sides P t hall ((Fintype.card_subtype_le _).trans hX)
    ((Fintype.card_subtype_le _).trans hY)

end ET.Link
