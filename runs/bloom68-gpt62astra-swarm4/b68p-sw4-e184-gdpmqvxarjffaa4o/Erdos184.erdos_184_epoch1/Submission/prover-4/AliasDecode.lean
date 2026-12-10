import Submission.Template
import Submission.CostBasic

/-! The local injectivity of the core labels gives a bijection on *edges*, although the
vertex map need not be injective. Decode an optimal partition through this edge bijection. -/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {P : SimpleGraph V} {K : Finset V} {q : ℕ} {col : V → Fin q}

private theorem eq_of_tag_eq_of_out {x y : V} (hx : x ∉ K)
    (h : tag K col x = tag K col y) : x = y := by
  by_cases hy : y ∈ K <;> simp_all [tag]

private theorem eq_of_neighbor_tags (hinj : ∀ u ∉ K, Set.InjOn col {x | x ∈ K ∧ P.Adj u x})
    {u x y : V} (hu : u ∉ K) (hx : P.Adj u x) (hy : P.Adj u y)
    (he : tag K col x = tag K col y) : x = y := by
  by_cases hxK : x ∈ K
  · by_cases hyK : y ∈ K
    · exact hinj u hu ⟨hxK, hx⟩ ⟨hyK, hy⟩ (by simpa [tag, hxK, hyK] using he)
    · exact (eq_of_tag_eq_of_out hyK he.symm).symm
  · exact eq_of_tag_eq_of_out hxK he

private theorem eq_of_ordered_tags
    (hinj : ∀ u ∉ K, Set.InjOn col {x | x ∈ K ∧ P.Adj u x}) {a b c d : V}
    (hab : (Outer P K).Adj a b) (hcd : (Outer P K).Adj c d)
    (hac : tag K col a = tag K col c) (hbd : tag K col b = tag K col d) : a = c ∧ b = d := by
  rcases hab.2 with ha | hb
  · obtain rfl := eq_of_tag_eq_of_out ha hac
    exact ⟨rfl, eq_of_neighbor_tags hinj ha hab.1 hcd.1 hbd⟩
  · obtain rfl := eq_of_tag_eq_of_out hb hbd
    exact ⟨eq_of_neighbor_tags hinj hb hab.1.symm hcd.1.symm hac, rfl⟩

/-- Tagging is bijective on the outer edges: at least one endpoint is outside and thus has
an unambiguous tag; the tag at its neighbor determines that neighbor locally. -/
theorem alias_edge_bijOn (P : SimpleGraph V) (K : Finset V) {q : ℕ} (col : V → Fin q)
    (hinj : ∀ u ∉ K, Set.InjOn col {x | x ∈ K ∧ P.Adj u x}) :
    Set.BijOn (Sym2.map (tag K col)) (Outer P K).edgeSet (Aliased P K col).edgeSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    induction e using Sym2.inductionOn with | _ a b =>
      intro he
      change (Outer P K).Adj a b at he
      apply map_adj_apply' he
      intro h
      rcases he.2 with ha | hb
      · exact he.ne (eq_of_tag_eq_of_out ha h)
      · exact he.ne (eq_of_tag_eq_of_out hb h.symm).symm
  · intro e he f hf
    induction e using Sym2.inductionOn with | _ a b =>
      induction f using Sym2.inductionOn with | _ c d =>
        intro h
        change (Outer P K).Adj c d at hf
        rcases Sym2.eq_iff.mp h with h | h
        · exact Sym2.eq_iff.mpr (.inl (eq_of_ordered_tags hinj he hf h.1 h.2))
        · exact Sym2.eq_iff.mpr (.inr (eq_of_ordered_tags hinj he hf.symm h.1 h.2))
  · intro e
    induction e using Sym2.inductionOn with | _ a b =>
      intro he
      obtain ⟨x, y, hxy, hx, hy⟩ := ((map_adj' (tag K col) (Outer P K) a b).mp he).2
      exact ⟨s(x, y), hxy, by simp [hx, hy]⟩

section RingPartition

variable {W : Type*} {n : ℕ}

private abbrev Positions (R : Fin n → Ring W) := Σ c, Fin (R c).n

private abbrev ringEdge (R : Fin n → Ring W) (z : Positions R) := (R z.1).edge z.2

/-- An optimum partition in which every non-singleton piece has been given a cyclic order. -/
private structure RingPartition (G : SimpleGraph W) [Fintype W] where
  n : ℕ
  ring : Fin n → Ring W
  single : Finset (Sym2 W)
  size : n + single.card = cost G
  inj : Function.Injective (ringEdge ring)
  disj : ∀ z, ringEdge ring z ∉ single
  classify : ∀ e, e ∈ G.edgeSet ↔ e ∈ single ∨ ∃ z, ringEdge ring z = e

private theorem exists_ringPartition (G : SimpleGraph W) [Fintype W] :
    Nonempty (RingPartition G) := by
  classical
  obtain ⟨D, hD, hcost⟩ := exists_parts_cost G
  let S := G.edgeFinset.filter fun e => {e} ∈ D
  have hS : S.card = (D.filter fun t => t.card = 1).card := by
    apply Finset.card_nbij (fun e => {e})
    · intro e he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2, Finset.card_singleton e⟩
    · exact Finset.singleton_injective.injOn
    · intro t ht
      obtain ⟨htD, ht1⟩ := Finset.mem_filter.mp ht
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp ht1
      exact ⟨e, Finset.mem_filter.mpr ⟨hD.subset_edgeFinset htD (Finset.mem_singleton_self _), htD⟩,
        rfl⟩
  let C := D.filter fun t => t.card ≠ 1
  let piece := (Fintype.equivFin ↥C).symm
  have hp (c) : (piece c).val ∈ D ∧ (piece c).val.card ≠ 1 := Finset.mem_filter.mp (piece c).prop
  choose R hR using fun c => (hD.1 _ (hp c).1).exists_ring (hp c).2
  have hmem (c i) : (R c).edge i ∈ (piece c).val := hR c ▸ (R c).edge_mem i
  have uniq {e : Sym2 W} {a b : Finset (Sym2 W)} (ha : a ∈ D) (hb : b ∈ D)
      (ea : e ∈ a) (eb : e ∈ b) : a = b :=
    hD.2.1.elim ha hb fun hd => Finset.disjoint_left.mp hd ea eb
  refine ⟨⟨Fintype.card ↥C, R, S, ?_, ?_, ?_, ?_⟩⟩
  · rw [Fintype.card_coe, hS, ← hcost, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := D) (fun t => t.card = 1)
  · rintro ⟨c, i⟩ ⟨d, j⟩ he
    change (R c).edge i = (R d).edge j at he
    have heq : c = d := piece.injective (Subtype.ext (uniq (hp c).1 (hp d).1 (hmem c i)
      (he ▸ hmem d j)))
    subst d
    exact congrArg (Sigma.mk c) ((R c).edge_injective he)
  · rintro ⟨c, i⟩ h
    have hs : {(R c).edge i} ∈ D := (Finset.mem_filter.mp h).2
    have heq := uniq (hp c).1 hs (hmem c i) (Finset.mem_singleton_self _)
    exact (hp c).2 (by rw [heq, Finset.card_singleton])
  · intro e
    constructor
    · intro he
      have hu : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
      rw [← hD.biUnion_eq_edgeFinset] at hu
      obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp hu
      by_cases h1 : s.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        obtain rfl := Finset.mem_singleton.mp hes
        exact .inl (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, hs⟩)
      · let s' : C := ⟨s, Finset.mem_filter.mpr ⟨hs, h1⟩⟩
        obtain ⟨c, hc⟩ := piece.surjective s'
        have : e ∈ (R c).edges := by rw [hR, hc]; exact hes
        obtain ⟨i, hi⟩ := Ring.mem_edges.mp this
        exact .inr ⟨⟨c, i⟩, hi⟩
    · rintro (he | ⟨⟨c, i⟩, rfl⟩)
      · exact mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      · exact mem_edgeFinset.mp (hD.subset_edgeFinset (hp c).1 (hmem c i))

end RingPartition

/-- Filtering the original edges by membership of their image in `S` counts `S` exactly. -/
private theorem card_pullback (S : Finset (Sym2 (AliasV K q)))
    (hS : (S : Set _) ⊆ (Aliased P K col).edgeSet)
    (bij : Set.BijOn (Sym2.map (tag K col)) (Outer P K).edgeSet (Aliased P K col).edgeSet) :
    ((Outer P K).edgeFinset.filter fun e => Sym2.map (tag K col) e ∈ S).card = S.card := by
  apply Finset.card_nbij (Sym2.map (tag K col))
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he f hf
    exact bij.injOn (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      (mem_edgeFinset.mp (Finset.mem_filter.mp hf).1)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := bij.surjOn (hS hy)
    exact ⟨x, Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hx, hxy ▸ hy⟩, hxy⟩

/-- Decode an optimum cycle/edge partition of the aliased graph. Each quotient ring edge has
its own ordered lift; a visit arrives at the end of the previous lift and departs at the
start of the current one. No global choice of a vertex for a core tag is required. -/
theorem exists_alias_template (P : SimpleGraph V) (K : Finset V) {q : ℕ} (col : V → Fin q)
    (hinj : ∀ u ∉ K, Set.InjOn col {x | x ∈ K ∧ P.Adj u x}) : Nonempty (Template P K col) := by
  classical
  obtain ⟨Q⟩ := exists_ringPartition (Aliased P K col)
  have bij := alias_edge_bijOn P K col hinj
  have liftEdge (c i) : ∃ a b : V, (Outer P K).Adj a b ∧
      tag K col a = (Q.ring c).v i ∧ tag K col b = (Q.ring c).v ((Q.ring c).next i) := by
    have he : (Q.ring c).edge i ∈ (Aliased P K col).edgeSet :=
      (Q.classify _).mpr (.inr ⟨⟨c, i⟩, rfl⟩)
    exact ((map_adj' (tag K col) (Outer P K) _ _).mp he).2
  choose a b hab ha hb using liftEdge
  let src (c : Fin Q.n) (i : Fin (Q.ring c).n) := b c ((Q.ring c).prev i)
  have hsrc (c i) : tag K col (src c i) = (Q.ring c).v i := by
    simpa only [src, Ring.next_prev] using hb c ((Q.ring c).prev i)
  have hadj (c i) : (Outer P K).Adj (a c i) (src c ((Q.ring c).next i)) := by
    simpa only [src, Ring.prev_next] using hab c i
  let wire (z : Positions Q.ring) := s(a z.1 z.2, src z.1 ((Q.ring z.1).next z.2))
  let f := Sym2.map (tag K col)
  have hwire (z : Positions Q.ring) : f (wire z) = ringEdge Q.ring z := by
    simp only [f, wire, Sym2.map_mk, ha, hsrc, ringEdge, Ring.edge]
  have hOuter (z : Positions Q.ring) : wire z ∈ (Outer P K).edgeSet := hadj z.1 z.2
  let F := (Outer P K).edgeFinset.filter fun e => f e ∈ Q.single
  have hF {e} : e ∈ F ↔ e ∈ (Outer P K).edgeSet ∧ f e ∈ Q.single := by simp [F]
  have hCard : F.card = Q.single.card :=
    card_pullback Q.single (fun _ he => (Q.classify _).mpr (.inl he)) bij
  refine ⟨{ n := Q.n, ring := Q.ring, src := src, dst := a, hs := hsrc, ht := ha, adj := hadj,
            F := F, bound := ?_, inj := ?_, disj := ?_, cover := ?_ }⟩
  · rw [hCard, Q.size]
  · change Function.Injective wire
    intro z w he
    exact Q.inj ((hwire z).symm.trans ((congrArg f he).trans (hwire w)))
  · change Disjoint F (Finset.univ.image wire)
    refine Finset.disjoint_left.mpr ?_
    intro e he hi
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    exact Q.disj z (hwire z ▸ (hF.mp he).2)
  · change F ∪ Finset.univ.image wire = (Outer P K).edgeFinset
    ext e
    rw [Finset.mem_union, mem_edgeFinset]
    constructor
    · rintro (he | hi)
      · exact (hF.mp he).1
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
        exact hOuter z
    · intro he
      rcases (Q.classify _).mp (bij.mapsTo he) with hs | ⟨z, hz⟩
      · exact .inl (hF.mpr ⟨he, hs⟩)
      · exact .inr (Finset.mem_image.mpr ⟨z, Finset.mem_univ _,
          bij.injOn (hOuter z) he ((hwire z).trans hz)⟩)

end EG184
