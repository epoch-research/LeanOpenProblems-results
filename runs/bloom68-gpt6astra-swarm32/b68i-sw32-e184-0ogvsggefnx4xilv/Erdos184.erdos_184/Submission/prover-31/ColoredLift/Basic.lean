import Submission.EdgeDecomposition

/-!
# The incidence lift of an edge-colored graph

Local supporting infrastructure. The two vertex roles are separated by `Sum`.
A total color map is convenient for restriction to spanning subgraphs; the
`edgeColorGraph` adapter below also accepts colors defined only on actual edges.
-/

namespace ColoredLift

open SimpleGraph

variable {A B : Type*}

/-- Properness: incident edges of the same color are equal. -/
def Proper (H : SimpleGraph A) (c : Sym2 A → B) : Prop :=
  ∀ ⦃e f : Sym2 A⦄, e ∈ H.edgeSet → f ∈ H.edgeSet →
    ∀ ⦃a : A⦄, a ∈ e → a ∈ f → c e = c f → e = f

lemma Proper.mono {H K : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) (h : K ≤ H) : Proper K c := by
  intro e f he hf a hae haf hc
  exact hp (edgeSet_mono h he) (edgeSet_mono h hf) hae haf hc

/-- A vertex is incident with an edge of the specified color. -/
def Incidence (H : SimpleGraph A) (c : Sym2 A → B) (a : A) (b : B) : Prop :=
  ∃ e ∈ H.edgeSet, a ∈ e ∧ c e = b

/-- Replace every colored edge `uv` by the two edges `u--c(uv)--v`. -/
def graph (H : SimpleGraph A) (c : Sym2 A → B) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => Incidence H c a b
    | .inr b, .inl a => Incidence H c a b
    | _, _ => False
  symm.symm := by rintro (a | b) (a' | b') <;> simp
  loopless.irrefl := by rintro (a | b) <;> simp

@[simp] lemma graph_adj_inl_inr (H : SimpleGraph A) (c : Sym2 A → B) (a : A) (b : B) :
    (graph H c).Adj (.inl a) (.inr b) ↔ Incidence H c a b := Iff.rfl

@[simp] lemma graph_adj_inr_inl (H : SimpleGraph A) (c : Sym2 A → B) (a : A) (b : B) :
    (graph H c).Adj (.inr b) (.inl a) ↔ Incidence H c a b := Iff.rfl

@[simp] lemma graph_adj_inl_inl (H : SimpleGraph A) (c : Sym2 A → B) (a a' : A) :
    ¬ (graph H c).Adj (.inl a) (.inl a') := id

@[simp] lemma graph_adj_inr_inr (H : SimpleGraph A) (c : Sym2 A → B) (b b' : B) :
    ¬ (graph H c).Adj (.inr b) (.inr b') := id

lemma incidence_of_mem {H : SimpleGraph A} {c : Sym2 A → B}
    {e : Sym2 A} (he : e ∈ H.edgeSet) {a : A} (ha : a ∈ e) :
    (graph H c).Adj (.inl a) (.inr (c e)) := ⟨e, he, ha, rfl⟩

lemma graph_mono {H K : SimpleGraph A} (h : H ≤ K) (c : Sym2 A → B) :
    graph H c ≤ graph K c := by
  rintro (a | b) (a' | b') h'
  · exact h'.elim
  · obtain ⟨e, he, ha, hc⟩ := h'
    exact ⟨e, edgeSet_mono h he, ha, hc⟩
  · obtain ⟨e, he, ha, hc⟩ := h'
    exact ⟨e, edgeSet_mono h he, ha, hc⟩
  · exact h'.elim

@[simp] lemma graph_bot (c : Sym2 A → B) : graph ⊥ c = ⊥ := by
  ext (a | b) (a' | b') <;> simp [graph, Incidence]

lemma incidence_sup (H K : SimpleGraph A) (c : Sym2 A → B) (a : A) (b : B) :
    Incidence (H ⊔ K) c a b ↔ Incidence H c a b ∨ Incidence K c a b := by
  simp only [Incidence, edgeSet_sup, Set.mem_union]
  aesop

@[simp] lemma graph_sup (H K : SimpleGraph A) (c : Sym2 A → B) :
    graph (H ⊔ K) c = graph H c ⊔ graph K c := by
  ext (a | b) (a' | b') <;> simp [graph, incidence_sup]

lemma incidence_inf {H K L : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) (hK : K ≤ H) (hL : L ≤ H) (a : A) (b : B) :
    Incidence (K ⊓ L) c a b ↔ Incidence K c a b ∧ Incidence L c a b := by
  simp only [Incidence, edgeSet_inf, Set.mem_inter_iff]
  constructor
  · rintro ⟨e, ⟨heK, heL⟩, ha, hc⟩
    exact ⟨⟨e, heK, ha, hc⟩, ⟨e, heL, ha, hc⟩⟩
  · rintro ⟨⟨e, he, ha, hc⟩, ⟨f, hf, ha', hc'⟩⟩
    have hef := hp (edgeSet_mono hK he) (edgeSet_mono hL hf) ha ha' (hc.trans hc'.symm)
    subst f
    exact ⟨e, ⟨he, hf⟩, ha, hc⟩

lemma graph_inf {H K L : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) (hK : K ≤ H) (hL : L ≤ H) :
    graph (K ⊓ L) c = graph K c ⊓ graph L c := by
  ext (a | b) (a' | b') <;> simp [graph, incidence_inf hp hK hL]

/-- Edge-disjoint original graphs have edge-disjoint lifts under proper coloring. -/
lemma graph_disjoint {H K L : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) (hK : K ≤ H) (hL : L ≤ H) (hd : Disjoint K L) :
    Disjoint (graph K c) (graph L c) := by
  rw [disjoint_iff, ← graph_inf hp hK hL, hd.eq_bot, graph_bot]

lemma incidence_sdiff {H K : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) (hK : K ≤ H) (a : A) (b : B) :
    Incidence (H \ K) c a b ↔ Incidence H c a b ∧ ¬ Incidence K c a b := by
  simp only [Incidence, edgeSet_sdiff, Set.mem_sdiff]
  constructor
  · rintro ⟨e, ⟨he, hn⟩, ha, hc⟩
    refine ⟨⟨e, he, ha, hc⟩, ?_⟩
    rintro ⟨f, hf, haf, hcf⟩
    have hef := hp he (edgeSet_mono hK hf) ha haf (hc.trans hcf.symm)
    exact hn (hef ▸ hf)
  · rintro ⟨⟨e, he, ha, hc⟩, hn⟩
    exact ⟨e, ⟨he, fun hk => hn ⟨e, hk, ha, hc⟩⟩, ha, hc⟩

/-- Removing original edges removes exactly their two-edge lifted paths. -/
lemma graph_sdiff {H K : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) (hK : K ≤ H) :
    graph (H \ K) c = graph H c \ graph K c := by
  ext (a | b) (a' | b') <;> simp [graph, incidence_sdiff hp hK]

/-- An edge together with one of its endpoints. -/
abbrev Flag (H : SimpleGraph A) := Σ e : H.edgeSet, {a : A // a ∈ e.val}

/-- The lifted edge represented by an original edge-endpoint incidence. -/
def flagEdge {H : SimpleGraph A} (c : Sym2 A → B) (f : Flag H) : Sym2 (A ⊕ B) :=
  s(Sum.inl f.2.val, Sum.inr (c f.1.val))

lemma flagEdge_injective {H : SimpleGraph A} {c : Sym2 A → B} (hp : Proper H c) :
    Function.Injective (flagEdge (H := H) c) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ h
  have hab : a.val = b.val ∧ c e.val = c f.val := by
    simpa [flagEdge, Sym2.eq_iff] using h
  have hef : e = f := Subtype.ext (hp e.property f.property a.property
    (hab.1.symm ▸ b.property) hab.2)
  subst f
  have : a = b := Subtype.ext hab.1
  subst b
  rfl

lemma graph_edgeSet (H : SimpleGraph A) (c : Sym2 A → B) :
    (graph H c).edgeSet = Set.range (flagEdge (H := H) c) := by
  ext z
  induction z using Sym2.ind with
  | _ x y =>
    cases x with
    | inl a =>
      cases y with
      | inl a' => simp [graph, flagEdge, Set.mem_range]
      | inr b =>
        change Incidence H c a b ↔ _
        constructor
        · rintro ⟨e, he, ha, hc⟩
          exact ⟨⟨⟨e, he⟩, ⟨a, ha⟩⟩, by simp [flagEdge, hc]⟩
        · rintro ⟨⟨e, a'⟩, h⟩
          have hh : a'.val = a ∧ c e.val = b := by simpa [flagEdge, Sym2.eq_iff] using h
          exact ⟨e.val, e.property, hh.1 ▸ a'.property, hh.2⟩
    | inr b =>
      cases y with
      | inl a =>
        change Incidence H c a b ↔ _
        constructor
        · rintro ⟨e, he, ha, hc⟩
          exact ⟨⟨⟨e, he⟩, ⟨a, ha⟩⟩, by simp [flagEdge, hc, Sym2.eq_swap]⟩
        · rintro ⟨⟨e, a'⟩, h⟩
          have hh : a'.val = a ∧ c e.val = b := by simpa [flagEdge, Sym2.eq_iff] using h
          exact ⟨e.val, e.property, hh.1 ▸ a'.property, hh.2⟩
      | inr b' => simp [graph, flagEdge, Set.mem_range]

open scoped Classical in
lemma card_flag [Fintype A] (H : SimpleGraph A) :
    Fintype.card (Flag H) = 2 * H.edgeFinset.card := by
  classical
  have hcard (e : H.edgeSet) : Fintype.card {a : A // a ∈ e.val} = 2 := by
    calc
      Fintype.card {a : A // a ∈ e.val} = Fintype.card ↥e.val.toFinset :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Sym2.mem_toFinset.symm))
      _ = 2 := by
        rw [Fintype.card_coe]
        exact Sym2.card_toFinset_of_not_isDiag e.val (H.not_isDiag_of_mem_edgeSet e.property)
  simp only [Flag, Fintype.card_sigma, hcard, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← edgeFinset_card, Nat.mul_comm]

open scoped Classical in
/-- Properness makes the two lifted edges for every original edge all distinct. -/
theorem card_graph_edges [Fintype A] [Fintype B] {H : SimpleGraph A} {c : Sym2 A → B}
    (hp : Proper H c) : (graph H c).edgeFinset.card = 2 * H.edgeFinset.card := by
  classical
  rw [← Set.ncard_coe_finset, coe_edgeFinset, graph_edgeSet,
    Set.ncard_range_of_injective (flagEdge_injective hp), Nat.card_eq_fintype_card, card_flag]

/-- Direct construction for a color map defined only on actual edges. -/
def edgeColorGraph (H : SimpleGraph A) (c : H.edgeSet → B) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => ∃ e : H.edgeSet, a ∈ e.val ∧ c e = b
    | .inr b, .inl a => ∃ e : H.edgeSet, a ∈ e.val ∧ c e = b
    | _, _ => False
  symm.symm := by rintro (a | b) (a' | b') <;> simp
  loopless.irrefl := by rintro (a | b) <;> simp

lemma edgeColorGraph_eq (H : SimpleGraph A) (c : Sym2 A → B) :
    edgeColorGraph H (fun e => c e.val) = graph H c := by
  ext (a | b) (a' | b') <;> simp [edgeColorGraph, graph, Incidence, and_left_comm]

/-- Each original edge is represented by its two-edge walk through the color vertex. -/
def edgePath (H : SimpleGraph A) (c : H.edgeSet → B) {u v : A} (h : H.Adj u v) :
    (edgeColorGraph H c).Walk (Sum.inl u) (Sum.inl v) :=
  Walk.cons
    (show (edgeColorGraph H c).Adj (Sum.inl u) (Sum.inr (c ⟨s(u, v), h⟩)) from
      ⟨⟨s(u, v), h⟩, Sym2.mem_mk_left _ _, rfl⟩)
    (show (edgeColorGraph H c).Adj (Sum.inr (c ⟨s(u, v), h⟩)) (Sum.inl v) from
      ⟨⟨s(u, v), h⟩, Sym2.mem_mk_right _ _, rfl⟩).toWalk

@[simp] lemma edgePath_length (H : SimpleGraph A) (c : H.edgeSet → B)
    {u v : A} (h : H.Adj u v) : (edgePath H c h).length = 2 := rfl

lemma edgePath_isPath (H : SimpleGraph A) (c : H.edgeSet → B)
    {u v : A} (h : H.Adj u v) : (edgePath H c h).IsPath := by
  simp [Walk.isPath_def, edgePath, h.ne]

end ColoredLift
