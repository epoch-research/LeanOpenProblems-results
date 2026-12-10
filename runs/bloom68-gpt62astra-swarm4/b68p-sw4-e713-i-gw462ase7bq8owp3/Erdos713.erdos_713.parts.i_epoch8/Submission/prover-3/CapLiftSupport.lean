import Submission.CapTemplate

/-! # Joint site capacity and fresh arms for the cap template

The capacity is that of the **whole** fiber, not one bound for each side of the
incidence graph. We use disjoint slot intervals for packets of labels. Private
arms are chosen in two layers, extending a single embedding of the core sites.
-/

namespace Cap713
open Function SimpleGraph Finset

/-- Size of the fixed forbidden template and the positive-degree peeling threshold. -/
noncomputable def templateOrder : ℕ := Nat.card (Row ⊕ Col)

noncomputable def peelThreshold : ℕ := 3 * templateOrder + 100

open scoped Classical in
/-- A spanning graph may have isolates: the degree bound is only imposed on its support. -/
def ActiveDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, 0 < G.degree v → d ≤ G.degree v

/-- A site assignment with at most `t` labels in each *joint* row/column fiber lifts
through the independent blowup. No restriction is imposed on nonedges. -/
theorem contained_blow_of_site_capacity {S V : Type*} (G : SimpleGraph V) (e : S ↪ V)
    (r : Row → S) (c : Col → S) (flags : ∀ a b, req a b → G.Adj (e (r a)) (e (c b)))
    (cap : ∀ x, Nat.card {z : Row ⊕ Col // Sum.elim r c z = x} ≤ t) : H ⊑ blow G := by
  classical
  let site := Sum.elim r c
  have hc (x : S) : Nonempty ({z // site z = x} ↪ Fin t) := by
    apply Embedding.nonempty_of_card_le
    simpa only [← Nat.card_eq_fintype_card, Nat.card_fin] using cap x
  let slot (x : S) := (hc x).some
  let f (z : Row ⊕ Col) : V × Fin t := (e (site z), slot (site z) ⟨z, rfl⟩)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro (a|b) (a'|b') h
    · exact False.elim h
    · exact flags a b' h
    · exact (flags a' b h).symm
    · exact False.elim h
  · intro a b he
    have h₁ := e.injective (congrArg Prod.fst he)
    have h₂ := congrArg Prod.snd he
    change site a = site b at h₁
    change slot (site a) ⟨a, rfl⟩ = slot (site b) ⟨b, rfl⟩ at h₂
    have ha : slot (site a) ⟨a, rfl⟩ = slot (site b) ⟨a, h₁⟩ := by
      generalize site b = x at h₁ ⊢
      subst x; rfl
    exact congrArg Subtype.val ((slot (site b)).injective (ha.symm.trans h₂))

open scoped Classical in
/-- Distinct fresh neighbors for a family of prescribed roots. Extends the old ordinary
embedding, including labels of *both* types that must not be hit. -/
theorem extend_by_fresh_neighbors {C A V : Type*} [Fintype C] [Fintype A] [Fintype V]
    (G : SimpleGraph V) (g : C ↪ V) (root : A → C)
    (large : ∀ i, Fintype.card C + Fintype.card A ≤ G.degree (g (root i))) :
    ∃ g' : C ⊕ A ↪ V, (∀ x, g' (.inl x) = g x) ∧
      ∀ i, G.Adj (g (root i)) (g' (.inr i)) := by
  classical
  let old := univ.map g
  let opts (i : A) := G.neighborFinset (g (root i)) \ old
  have hopt (i : A) : Fintype.card A ≤ (opts i).card := by
    have h := le_card_sdiff old (G.neighborFinset (g (root i)))
    simp only [old, card_map, card_univ, G.card_neighborFinset_eq_degree] at h
    exact le_trans (by have := large i; omega) h
  obtain ⟨f, hf, hfmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp (by
    intro I
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · exact (card_le_univ I).trans ((hopt i).trans (card_le_card (subset_biUnion_of_mem opts hi))))
  have hd (x : C) (i : A) : g x ≠ f i := by
    intro he
    exact (mem_sdiff.mp (hfmem i)).2 (he ▸ mem_map_of_mem g (mem_univ x))
  refine ⟨⟨Sum.elim g f, g.injective.sumElim hf hd⟩, fun _ ↦ rfl, fun i ↦ ?_⟩
  exact (G.mem_neighborFinset ..).mp (mem_sdiff.mp (hfmem i)).1

namespace Lift

/-- A packet of `width k` labels uses an interval of slots over its site. -/
structure Intervals {K : Type*} (width : K → ℕ) (S : Type*) where
  site : K → S
  start : K → ℕ
  fit : ∀ k, start k + width k ≤ t
  apart : ∀ i j, i ≠ j → site i = site j →
    start i + width i ≤ start j ∨ start j + width j ≤ start i

namespace Intervals
variable {K S : Type*} {w : K → ℕ} (D : Intervals w S)

def slot (k : K) (u : Fin (w k)) : Fin t :=
  ⟨D.start k + u.val, by have := D.fit k; have := u.isLt; omega⟩

theorem recover {i j : K} {u : Fin (w i)} {v : Fin (w j)} (hs : D.site i = D.site j)
    (he : D.slot i u = D.slot j v) : i = j ∧ u.val = v.val := by
  have hx := congrArg Fin.val he
  change D.start i + u.val = D.start j + v.val at hx
  have hij : i = j := by
    by_contra hn
    rcases D.apart i j hn hs with h | h <;> have := u.isLt <;> have := v.isLt <;> omega
  exact ⟨hij, by subst j; omega⟩

end Intervals

/-- The six single star columns and the 21 packets of pair columns. -/
abbrev Kind := Fin 6 ⊕ Pair

def width : Kind → ℕ := Sum.elim (fun _ ↦ 1) mult

def incident (i : Fin 7) : Kind → Prop
  | .inl j => i ∈ block ⟨j.val, by omega⟩
  | .inr z => i = z.1.1 ∨ i = z.1.2

instance (i : Fin 7) (k : Kind) : Decidable (incident i k) := by
  cases k <;> unfold incident <;> infer_instance

/-- `P,L` are the point and line roles of the ordinary core copy. A main packet
can instead use a private neighbor indexed by its key. -/
structure Layout (P L : Type*) where
  points : Intervals (fun _ : Fin 7 ↦ 4*s) P
  main : Intervals width (L ⊕ Kind)

/-- Sites named before their injective placement in the ordinary host. -/
inductive Site (P L : Type*) where
  | pt (p : P)
  | main (k : L ⊕ Kind)
  | hub (e : Tie)
  | pool (e : Tie)
  | aux (e : Tie)

namespace Layout
variable {P L : Type*} (D : Layout P L)

def row : Row → Site P L
  | .pt v => .pt (D.points.site v.1)
  | .aux e => .aux e

def col : Col → Site P L
  | .star j => .main (D.main.site (.inl j))
  | .pair z _ => .main (D.main.site (.inr z))
  | .full e | .left e | .right e => .hub e
  | .pure e _ => .pool e

local instance : NeZero t := ⟨by decide⟩

private def rowSlot : Row → Fin t
  | .pt v => D.points.slot v.1 v.2
  | .aux _ => 0

private def colSlot : Col → Fin t
  | .star j => D.main.slot (.inl j) (0 : Fin 1)
  | .pair z u => D.main.slot (.inr z) u
  | .full _ => 0
  | .left _ => 1
  | .right _ => 2
  | .pure _ u => u.castLE (Nat.sub_le ..)

private theorem row_inj {a b} (h : D.row a = D.row b) (h' : D.rowSlot a = D.rowSlot b) : a = b := by
  rcases a with ⟨⟨i, u⟩⟩ | e <;> rcases b with ⟨⟨j, v⟩⟩ | f <;>
    simp only [row, rowSlot, Site.pt.injEq, Site.aux.injEq, reduceCtorEq] at h h'
  · obtain ⟨rfl, he⟩ := D.points.recover h h'
    rw [Fin.ext he]
  · rw [h]

private theorem col_inj {a b} (h : D.col a = D.col b) (h' : D.colSlot a = D.colSlot b) : a = b := by
  cases a <;> cases b <;> simp only [col, colSlot, Site.main.injEq, Site.hub.injEq,
    Site.pool.injEq, reduceCtorEq] at h h' <;> try contradiction
  · obtain ⟨hs, _⟩ := D.main.recover h h'
    rw [Sum.inl.inj hs]
  · cases (D.main.recover h h').1
  · cases (D.main.recover h h').1
  · obtain ⟨hs, hu⟩ := D.main.recover h h'
    cases Sum.inr.inj hs
    rw [Fin.ext hu]
  all_goals first
    | exact congrArg _ h
    | (cases h; rw [Fin.castLE_injective _ h'])

/-- Each joint fiber has at most `t` labels. In particular row slots can only be
reused by columns when their **sites** differ. -/
theorem capacity (x : Site P L) : Nat.card {z : Row ⊕ Col // Sum.elim D.row D.col z = x} ≤ t := by
  let f (z : {z : Row ⊕ Col // Sum.elim D.row D.col z = x}) : Fin t :=
    Sum.elim D.rowSlot D.colSlot z.1
  have hf : Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hs
    have he := ha.trans hb.symm
    apply Subtype.ext
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (D.row_inj he hs)
    · cases a <;> cases b <;> contradiction
    · cases a <;> cases b <;> contradiction
    · exact congrArg Sum.inr (D.col_inj he hs)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- Once the main flags and the two layers of private arms have been placed, all
incidences of the actual template follow. -/
theorem contains_of_sites {V : Type*} (G : SimpleGraph V) (e : Site P L ↪ V)
    (mainFlags : ∀ i k, incident i k → G.Adj (e (.pt (D.points.site i))) (e (.main (D.main.site k))))
    (hub : ∀ a : Tie, G.Adj (e (.pt (D.points.site a.1))) (e (.hub a)))
    (pool : ∀ a : Tie, G.Adj (e (.pt (D.points.site a.1))) (e (.pool a)))
    (aux : ∀ a : Tie, G.Adj (e (.aux a)) (e (.hub a))) : H ⊑ blow G := by
  refine contained_blow_of_site_capacity G e D.row D.col ?_ D.capacity
  rintro (v|a) (j|⟨z, u⟩|b|⟨b, u⟩|b|b) h
  · exact mainFlags v.1 (.inl j) h.1
  · rcases h with rfl | rfl
    · exact mainFlags _ (.inr z) (Or.inl rfl)
    · exact mainFlags _ (.inr z) (Or.inr rfl)
  · rcases h with rfl | rfl <;> exact hub b
  · rcases h with rfl | rfl <;> exact pool b
  · subst v; exact hub b
  · subst v; exact hub b
  · exact False.elim h
  · exact False.elim h
  · subst a; exact aux b
  · exact False.elim h
  · subst a; exact aux b
  · subst a; exact aux b

end Layout

/-- The private main sites for noncrossing packets attach to the first name of a
pair; for a private star all its names will be at the image of name `1`. -/
def packetRoot : Kind → Fin 7 := Sum.elim (fun _ ↦ 1) (fun z ↦ z.1.1)

/-- First layer: an optional private site per main packet, a hub and a pure-column
site per equality. The second layer has one auxiliary site attached to each hub. -/
private abbrev First := Kind ⊕ Tie ⊕ Tie

private def firstRoot : First → Fin 7
  | .inl k => packetRoot k
  | .inr (.inl a) | .inr (.inr a) => a.1

private def index {P L : Type*} : Site P L → ((P ⊕ L) ⊕ First) ⊕ Tie
  | .pt p => .inl (.inl (.inl p))
  | .main (.inl l) => .inl (.inl (.inr l))
  | .main (.inr k) => .inl (.inr (.inl k))
  | .hub a => .inl (.inr (.inr (.inl a)))
  | .pool a => .inl (.inr (.inr (.inr a)))
  | .aux a => .inr a

private theorem index_inj {P L : Type*} : Injective (index (P := P) (L := L)) := by
  rintro (p|(l|k)|a|a|a) (q|(m|j)|b|b|b) h <;> simp_all [index]

private theorem tie_le_order : Fintype.card Tie ≤ templateOrder := by
  rw [templateOrder, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun a : Tie ↦ (Sum.inl (.aux a) : Row ⊕ Col))
    (fun _ _ h ↦ Row.aux.inj (Sum.inl.inj h))

private theorem card_kind : Fintype.card Kind = 27 := by decide

private theorem card_first : Fintype.card First = 27 + (Fintype.card Tie + Fintype.card Tie) := by
  rw [Fintype.card_sum (α := Kind) (β := Tie ⊕ Tie), Fintype.card_sum (α := Tie) (β := Tie),
    card_kind]

private theorem budget_arith (b v a c h : ℕ) (hb : b ≤ 73) (ha : a ≤ h)
    (hv : v = 27 + (a + a)) (hc : c = b + v) : c + a ≤ 3*h + 100 := by omega

private theorem arm_budget {B : Type*} [Fintype B] (small : Fintype.card B ≤ 73) :
    Fintype.card (B ⊕ First) + Fintype.card Tie ≤ peelThreshold :=
  budget_arith (Fintype.card B) (Fintype.card First) (Fintype.card Tie)
    (Fintype.card (B ⊕ First)) templateOrder small tie_le_order card_first Fintype.card_sum

open scoped Classical in
/-- Extend an actual injective core placement. `coreFlags` specifies where ordinary
core adjacency is used; `privateFlags` checks that every row required by a private
packet is at its root. The degree hypothesis only concerns nonisolated vertices. -/
theorem Layout.contains_of_core {P L V : Type*} [Fintype P] [Fintype L] [Fintype V]
    (D : Layout P L) (G : SimpleGraph V) (large : ActiveDegree G peelThreshold)
    (g : P ⊕ L ↪ V) (small : Fintype.card (P ⊕ L) ≤ 73)
    (active : ∀ i, 0 < G.degree (g (.inl (D.points.site i))))
    (coreFlags : ∀ i k, incident i k → ∀ l, D.main.site k = .inl l →
      G.Adj (g (.inl (D.points.site i))) (g (.inr l)))
    (privateFlags : ∀ i k, incident i k → ∀ j, D.main.site k = .inr j →
      D.points.site i = D.points.site (packetRoot j)) : H ⊑ blow G := by
  classical
  let parent (a : First) : P ⊕ L := .inl (D.points.site (firstRoot a))
  have budget := arm_budget (B := P ⊕ L) small
  obtain ⟨g₁, h₁, ha₁⟩ := extend_by_fresh_neighbors G g parent (fun i ↦ by
    have hd := large _ (active (firstRoot i))
    rw [Fintype.card_sum] at budget
    exact (Nat.le_add_right _ _).trans (budget.trans hd))
  let hub (a : Tie) : (P ⊕ L) ⊕ First := .inr (.inr (.inl a))
  obtain ⟨g₂, h₂, ha₂⟩ := extend_by_fresh_neighbors G g₁ hub (fun a ↦
    budget.trans (large _ (ha₁ (.inr (.inl a))).degree_pos_right))
  let e := (⟨index, index_inj⟩ : Site P L ↪ _).trans g₂
  apply D.contains_of_sites G e
  · intro i k h
    cases he : D.main.site k with
    | inl l =>
      simpa only [e, Embedding.trans_apply, Embedding.coeFn_mk, index, h₂, h₁]
        using coreFlags i k h l he
    | inr j =>
      have hr := privateFlags i k h j he
      simpa only [e, Embedding.trans_apply, Embedding.coeFn_mk, index, h₂, h₁, hr,
        parent, firstRoot] using ha₁ (.inl j)
  · intro a
    simpa only [e, Embedding.trans_apply, Embedding.coeFn_mk, index, h₂, h₁, parent, firstRoot]
      using ha₁ (.inr (.inl a))
  · intro a
    simpa only [e, Embedding.trans_apply, Embedding.coeFn_mk, index, h₂, h₁, parent, firstRoot]
      using ha₁ (.inr (.inr a))
  · intro a
    simpa only [e, Embedding.trans_apply, Embedding.coeFn_mk, index, h₂, hub] using (ha₂ a).symm

end Lift
end Cap713
