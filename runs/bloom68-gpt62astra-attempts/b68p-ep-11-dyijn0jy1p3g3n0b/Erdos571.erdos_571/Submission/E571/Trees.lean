import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced rooted caterpillars and their clean powers

For `0 < u < e` there are `u` private vertices on a spine. Number *all* vertices in
order of introduction, from `0` to `e`. Spine vertex `i` gets number `⌈i e / u⌉`;
edge `j` introduces vertex `j + 1`, attaching it to spine vertex `⌊j u / e⌋`.
All vertices not on the spine are independent roots. We relabel just those vertices
by `Fin (e - u + 1)` so the private and root labels can be used directly as array indices.

For balance, lay out `u * e` tickets in a row. Consecutive blocks of `e` belong to
private vertices; consecutive blocks of `u` belong to edges. A ticket's vertex is
incident to its edge. Thus any `k` private vertices use `k * e` tickets of edges
meeting them, and each such edge has only `u` tickets. No reduction of `u/e` or
induction over the components of the private set is required.

`exists_balanced_tree` packages the construction for `1 < α < 2` rational.
`RootedGraph.power` is the clean power, with `power_isContained_iff` for host copies and
`power_density_counts` for edge/private cancellation (no balance hypothesis).
`caterpillarPowerEdges` enumerates its edges, and `RootedGraph.finPowerIso` relabels
all its vertices by a single `Fin` for use with extremal-number statements.
-/

set_option autoImplicit false

namespace Erdos571.Trees

open SimpleGraph Function Set

noncomputable section

/-- A graph with labelled, independent roots `R` and private vertices `P`. -/
structure RootedGraph (R P : Type*) where
  graph : SimpleGraph (R ⊕ P)
  roots_independent : ∀ r r' : R, ¬graph.Adj (.inl r) (.inl r')

namespace RootedGraph

variable {R P : Type*} (T : RootedGraph R P)

/-- Actual (unordered) graph edges meeting a given set of private vertices. -/
abbrev Incident (S : Finset P) :=
  {d : T.graph.edgeSet // ∃ v ∈ S, Sum.inr v ∈ d.val}

/-- Bukh–Conlon balance, with denominators cleared. -/
def Balanced [Finite R] [Finite P] : Prop :=
  ∀ S : Finset P, S.card * Nat.card T.graph.edgeSet ≤ Nat.card (T.Incident S) * Nat.card P

end RootedGraph

section Caterpillar

variable {u e : ℕ}

private def start (e : ℕ) (hu : 0 < u) (i : Fin u) : Fin (e + 1) :=
  ⟨(i.val * e) ⌈/⌉ u, Nat.lt_succ_of_le <| (ceilDiv_le_iff_le_mul hu).2
     (Nat.mul_le_mul_right e i.isLt.le)⟩

private theorem start_injective (hu : 0 < u) (he : u < e) : Injective (start e hu) := by
  have recover (i : Fin u) : (start e hu i).val * u / e = i.val := by
    have h₁ : i.val * e ≤ u * (start e hu i).val := (ceilDiv_le_iff_le_mul hu).1 le_rfl
    have h₂ := Nat.div_mul_le_self (i.val * e + u - 1) u
    change ((i.val * e + u - 1) / u) * u / e = i.val
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (hu.trans he)).2
      rw [Nat.succ_mul]
      omega
    · apply (Nat.le_div_iff_mul_le (hu.trans he)).2
      simpa only [Nat.mul_comm u _, start, Nat.ceilDiv_eq_add_pred_div] using h₁
  intro i k h
  apply Fin.ext
  rw [← recover i, ← recover k, h]

/-- The numbering of vertices in order of introduction. The only arbitrary choice is
which `Fin (e - u + 1)` label to give to each of the off-spine vertices. -/
private def number (hu : 0 < u) (he : u < e) : Fin (e - u + 1) ⊕ Fin u ≃ Fin (e + 1) := by
  classical
  let B := Set.range (start e hu)
  have hcard : Fintype.card ↥(Bᶜ : Set (Fin (e + 1))) = e - u + 1 := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective (start_injective hu he)]
    simp only [Fintype.card_fin]
    omega
  exact ((Equiv.sumComm _ _).trans
    ((Equiv.ofInjective _ (start_injective hu he)).sumCongr
      (Fintype.equivFinOfCardEq hcard).symm)).trans (Equiv.Set.sumCompl B)

@[simp] private theorem number_inr (hu : 0 < u) (he : u < e) (i : Fin u) :
    number hu he (.inr i) = start e hu i := rfl

private def owner (hu : 0 < u) (j : Fin e) : Fin u :=
  ⟨j.val * u / e, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt j.isLt)).2 <| by
    simpa only [Nat.mul_comm e u] using Nat.mul_lt_mul_of_pos_right j.isLt hu⟩

private theorem parent_le (hu : 0 < u) (j : Fin e) :
    (start e hu (owner hu j)).val ≤ j.val :=
  (ceilDiv_le_iff_le_mul hu).2 <| by
    simpa only [owner, Nat.mul_comm u (j : ℕ)] using Nat.div_mul_le_self (j.val * u) e

private abbrev tip (hu : 0 < u) (he : u < e) (j : Fin e) := (number hu he).symm j.succ

private def strand (hu : 0 < u) (he : u < e) (j : Fin e) : Sym2 (Fin (e - u + 1) ⊕ Fin u) :=
  s(.inr (owner hu j), tip hu he j)

private theorem parent_lt_tip (hu : 0 < u) (he : u < e) (j : Fin e) :
    number hu he (.inr (owner hu j)) < number hu he (tip hu he j) := by
  simpa only [number_inr, Equiv.apply_symm_apply, Fin.lt_def, Fin.val_succ] using
    Nat.lt_succ_of_le (parent_le hu j)

private theorem strand_injective (hu : 0 < u) (he : u < e) : Injective (strand hu he) := by
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨_, ht⟩ | ⟨ha, hb⟩
  · exact Fin.succ_inj.mp ((number hu he).symm.injective ht)
  · have hlt := parent_lt_tip hu he i
    rw [ha, hb] at hlt
    exact ((parent_lt_tip hu he j).not_gt hlt).elim

/-- The evenly spaced caterpillar with the requested (not necessarily reduced) counts. -/
def caterpillar (hu : 0 < u) (he : u < e) : RootedGraph (Fin (e - u + 1)) (Fin u) where
  graph := SimpleGraph.fromEdgeSet (Set.range (strand hu he))
  roots_independent r r' h := by
    obtain ⟨j, hj⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
    rcases Sym2.eq_iff.mp hj with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'

private theorem strand_mem (hu : 0 < u) (he : u < e) (j : Fin e) :
    strand hu he j ∈ (caterpillar hu he).graph.edgeSet := by
  apply (SimpleGraph.fromEdgeSet_adj _).2
  exact ⟨⟨j, rfl⟩, fun h => (parent_lt_tip hu he j).ne (congrArg (number hu he) h)⟩

/-- Each designated root is in fact a leaf. Its unique edge is the one introducing it. -/
theorem caterpillar_root_leaf (hu : 0 < u) (he : u < e) (r : Fin (e - u + 1)) :
    ∃! v, (caterpillar hu he).graph.Adj (.inl r) v := by
  have hz : number hu he (.inr ⟨0, hu⟩) = 0 := by
    apply Fin.ext
    simp [start]
  have hn : number hu he (.inl r) ≠ 0 := by
    intro h
    cases (number hu he).injective (h.trans hz.symm)
  obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hn
  have hr : tip hu he j = .inl r := (number hu he).symm_apply_eq.mpr hj.symm
  have ha := (SimpleGraph.mem_edgeSet _).mp (strand_mem hu he j)
  refine ⟨.inr (owner hu j), hr ▸ ha.symm, ?_⟩
  intro w hw
  obtain ⟨k, hk⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp hw).1
  rcases Sym2.eq_iff.mp hk with ⟨h, _⟩ | ⟨h, h'⟩
  · cases h
  · have : k = j := Fin.succ_inj.mp ((number hu he).symm.injective (h'.trans hr.symm))
    subst k
    exact h.symm

private theorem strands_eq (hu : 0 < u) (he : u < e) :
    (caterpillar hu he).graph.edgeSet = Set.range (strand hu he) := by
  apply Set.Subset.antisymm
  · rw [caterpillar, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  · rintro _ ⟨j, rfl⟩
    exact strand_mem hu he j

/-- Edge labels, bijectively and without orientation. -/
def caterpillarEdges (hu : 0 < u) (he : u < e) : Fin e ≃ (caterpillar hu he).graph.edgeSet :=
  Equiv.ofBijective (fun j => ⟨strand hu he j, strand_mem hu he j⟩)
    ⟨fun _ _ h => strand_injective hu he (congrArg Subtype.val h), by
      rintro ⟨d, hd⟩
      obtain ⟨j, hj⟩ := (strands_eq hu he ▸ hd : d ∈ Set.range (strand hu he))
      exact ⟨j, Subtype.ext hj⟩⟩

@[simp] theorem caterpillar_card_edges (hu : 0 < u) (he : u < e) :
    Nat.card (caterpillar hu he).graph.edgeSet = e := by
  simpa using Nat.card_congr (caterpillarEdges hu he).symm

theorem caterpillar_isTree (hu : 0 < u) (he : u < e) : (caterpillar hu he).graph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨?_, by rw [caterpillar_card_edges, Nat.card_congr (number hu he), Nat.card_fin]⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  let f := number hu he
  refine ⟨f.symm 0, ?_⟩
  suffices h : ∀ k (hk : k < e + 1), (caterpillar hu he).graph.Reachable (f.symm 0)
      (f.symm ⟨k, hk⟩) by
    intro w
    simpa using h (f w).val (f w).isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact .rfl
    | succ n =>
      let j : Fin e := ⟨n, by omega⟩
      have hlt : (f (.inr (owner hu j))).val < n + 1 := Nat.lt_succ_of_le (parent_le hu j)
      have h := ih _ hlt (f (.inr (owner hu j))).isLt
      simp only [Fin.eta, Equiv.symm_apply_apply] at h
      exact h.trans ((SimpleGraph.mem_edgeSet _).mp (strand_mem hu he j)).reachable

theorem caterpillar_isBipartite (hu : 0 < u) (he : u < e) :
    (caterpillar hu he).graph.IsBipartite := (caterpillar_isTree hu he).isBipartite

/-- Read the very same line of tickets in rows of width `u` instead of width `e`. -/
private def ticket {u e : ℕ} : Fin u × Fin e ≃ Fin e × Fin u :=
  (finProdFinEquiv.trans (finCongr (Nat.mul_comm u e))).trans finProdFinEquiv.symm

private theorem ticket_incident (hu : 0 < u) (he : u < e) (i : Fin u) (t : Fin e) :
    Sum.inr i ∈ strand hu he (ticket (i, t)).1 := by
  let p := t.val + e * i.val
  let j := (ticket (i, t)).1
  have hj : j.val = p / u := rfl
  have hlo : j.val * u ≤ p := hj ▸ Nat.div_mul_le_self p u
  have hhi : p < u * (j.val + 1) := hj ▸ Nat.lt_mul_div_succ p hu
  have hp₁ : i.val * e ≤ p := by dsimp [p]; rw [Nat.mul_comm i.val]; omega
  have hp₂ : p < (i.val + 1) * e := by dsimp [p]; rw [Nat.succ_mul, Nat.mul_comm i.val]; omega
  have ho : (owner hu j).val ≤ i.val := Nat.le_of_lt_succ <|
    (Nat.div_lt_iff_lt_mul (hu.trans he)).2 (hlo.trans_lt hp₂)
  apply Sym2.mem_iff.mpr
  rcases ho.eq_or_lt with h | h
  · exact Or.inl (congrArg Sum.inr (Fin.ext h.symm))
  · right
    have h₁ : ¬ (start e hu i).val ≤ j.val := by
      intro hk
      have hlow : i.val * e ≤ u * j.val := (ceilDiv_le_iff_le_mul hu).1 hk
      have hx : j.val * u < i.val * e := (Nat.div_lt_iff_lt_mul (hu.trans he)).1 h
      rw [Nat.mul_comm j.val] at hx
      omega
    have h₂ : (start e hu i).val ≤ j.val + 1 :=
      (ceilDiv_le_iff_le_mul hu).2 (hp₁.trans hhi.le)
    apply (number hu he).injective
    rw [number_inr, Equiv.apply_symm_apply]
    exact Fin.ext (by change (start e hu i).val = j.val + 1; omega)

theorem caterpillar_balanced (hu : 0 < u) (he : u < e) : (caterpillar hu he).Balanced := by
  intro S
  let T := caterpillar hu he
  let f (z : S × Fin e) : T.Incident S × Fin u :=
    (⟨caterpillarEdges hu he (ticket (z.1.val, z.2)).1,
        z.1.val, z.1.prop, ticket_incident hu he z.1.val z.2⟩, (ticket (z.1.val, z.2)).2)
  have hinj : Injective f := by
    intro x y hxy
    have h₁ := (caterpillarEdges hu he).injective (congrArg (fun z => z.1.val) hxy)
    have h₂ := congrArg Prod.snd hxy
    have ht := ticket.injective (Prod.ext h₁ h₂)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ht))
      (congrArg (Prod.snd : Fin u × Fin e → _) ht)
  have h := Nat.card_le_card_of_injective f hinj
  simpa only [T, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := ↥S),
    Fintype.card_coe, caterpillar_card_edges] using h

end Caterpillar

/-- Choose counts from the rational exponent (the reduced numerator and denominator
of `2 - α`). The caterpillar itself does not require coprimality. -/
theorem exists_counts {α : ℚ} (h₁ : 1 < α) (h₂ : α < 2) :
    ∃ u e : ℕ, 0 < u ∧ u < e ∧ α = 2 - (u : ℚ) / e := by
  let q := 2 - α
  have hpos : 0 < q := sub_pos.mpr h₂
  have hn := Rat.num_pos.mpr hpos
  have hcast : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hq : (q.num.toNat : ℚ) / q.den = q := by rw [hcast, Rat.num_div_den]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hlt : (q.num.toNat : ℚ) < q.den := by
    have : (q.num.toNat : ℚ) / q.den < 1 := by rw [hq]; dsimp [q]; linarith
    simpa using (div_lt_iff₀ hd).1 this
  refine ⟨q.num.toNat, q.den, Int.pos_iff_toNat_pos.mp hn, by exact_mod_cast hlt, ?_⟩
  rw [hq]
  dsimp [q]
  ring

/-- At every interior rational exponent there is a balanced bipartite tree with
independent roots and exactly the indicated numbers of private vertices and edges. -/
theorem exists_balanced_tree {α : ℚ} (h₁ : 1 < α) (h₂ : α < 2) :
    ∃ u e : ℕ, 0 < u ∧ u < e ∧ α = 2 - (u : ℚ) / e ∧
      ∃ T : RootedGraph (Fin (e - u + 1)) (Fin u), T.graph.IsTree ∧ T.graph.IsBipartite ∧
        Nat.card T.graph.edgeSet = e ∧ T.Balanced := by
  obtain ⟨u, e, hu, he, hα⟩ := exists_counts h₁ h₂
  exact ⟨u, e, hu, he, hα, caterpillar hu he, caterpillar_isTree hu he, caterpillar_isBipartite hu he,
    caterpillar_card_edges hu he, caterpillar_balanced hu he⟩

namespace RootedGraph

variable {R P : Type*} {s : ℕ} (T : RootedGraph R P)

/-- Vertices of the clean power: each private vertex has a petal index but roots do not. -/
abbrev PowerVertex (R P : Type*) (s : ℕ) := R ⊕ Fin s × P

/-- Inclusion of the vertex positions in one petal. -/
def petalVertex (k : Fin s) : R ⊕ P ↪ PowerVertex R P s :=
  (Function.Embedding.refl R).sumMap ⟨Prod.mk k, fun _ _ h => (Prod.mk.inj h).2⟩

@[simp] theorem petalVertex_inl (k : Fin s) (r : R) :
    petalVertex (P := P) k (.inl r) = .inl r := rfl

@[simp] theorem petalVertex_inr (k : Fin s) (p : P) :
    petalVertex (R := R) k (.inr p) = .inr (k, p) := rfl

/-- Exactly the union of the indicated copies, not the family of all possible overlaps. -/
def power (s : ℕ) : SimpleGraph (PowerVertex R P s) :=
  ⨆ k : Fin s, T.graph.map (petalVertex k)

theorem power_adj {v w : PowerVertex R P s} : (T.power s).Adj v w ↔
    ∃ (k : Fin s) (a b : R ⊕ P), T.graph.Adj a b ∧ petalVertex k a = v ∧ petalVertex k b = w := by
  simp only [power, SimpleGraph.iSup_adj, SimpleGraph.map_adj]

/-- Forget the copy index. -/
def foldVertex : PowerVertex R P s → R ⊕ P := Sum.map id Prod.snd

@[simp] theorem foldVertex_petal (k : Fin s) (v : R ⊕ P) :
    foldVertex (petalVertex k v) = v := by cases v <;> rfl

def foldHom (s : ℕ) : T.power s →g T.graph where
  toFun := foldVertex
  map_rel' := by
    intro x y h
    obtain ⟨k, a, b, hab, rfl, rfl⟩ := T.power_adj.mp h
    simpa only [foldVertex_petal] using hab

@[simp] theorem foldHom_apply (s : ℕ) (v : PowerVertex R P s) :
    T.foldHom s v = foldVertex v := rfl

/-- Each petal embeds even as an induced subgraph of the clean power. -/
def petalEmbedding (k : Fin s) : T.graph ↪g T.power s where
  toEmbedding := petalVertex k
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      simpa only [foldHom_apply, foldVertex_petal] using (T.foldHom s).map_adj h
    · exact fun hab => T.power_adj.mpr ⟨k, a, b, hab, rfl, rfl⟩

@[simp] theorem petalEmbedding_apply (k : Fin s) (v : R ⊕ P) :
    T.petalEmbedding k v = petalVertex k v := rfl

@[simp] theorem power_not_adj_roots (r r' : R) : ¬(T.power s).Adj (.inl r) (.inl r') := by
  simp [power_adj, Sum.exists, T.roots_independent]

@[simp] theorem power_adj_root_private (k : Fin s) (r : R) (p : P) :
    (T.power s).Adj (.inl r) (.inr (k, p)) ↔ T.graph.Adj (.inl r) (.inr p) :=
  (T.petalEmbedding k).map_adj_iff (v := .inl r) (w := .inr p)

@[simp] theorem power_adj_privates (k l : Fin s) (p q : P) :
    (T.power s).Adj (.inr (k, p)) (.inr (l, q)) ↔ k = l ∧ T.graph.Adj (.inr p) (.inr q) := by
  simp [power_adj, Sum.exists, and_assoc, and_comm, and_left_comm]

theorem power_isBipartite (hT : T.graph.IsBipartite) (s : ℕ) :
    (T.power s).IsBipartite := Colorable.of_hom (T.foldHom s) hT

@[simp] theorem power_card_vertices [Finite R] [Finite P] (s : ℕ) :
    Nat.card (PowerVertex R P s) = Nat.card R + s * Nat.card P := by
  rw [PowerVertex, Nat.card_sum, Nat.card_prod, Nat.card_fin]

/-- Every edge has a private endpoint: precisely what makes edge counts add across petals. -/
theorem exists_private_mem (d : T.graph.edgeSet) : ∃ p : P, Sum.inr p ∈ d.val := by
  obtain ⟨⟨a | p, b | q⟩, h⟩ := d
  · exact (T.roots_independent a b h).elim
  · exact ⟨q, Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · exact ⟨p, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · exact ⟨p, Sym2.mem_iff.mpr (Or.inl rfl)⟩

/-- Label the *actual unordered edges* of the clean power by petal and base edge. -/
def powerEdges (s : ℕ) : Fin s × T.graph.edgeSet ≃ (T.power s).edgeSet := by
  let f (x : Fin s × T.graph.edgeSet) := (T.petalEmbedding x.1).mapEdgeSet x.2
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨k, d⟩ ⟨l, d'⟩ hh
    have h : d.val.map (petalVertex k) = d'.val.map (petalVertex l) := congrArg Subtype.val hh
    obtain ⟨p, hp⟩ := T.exists_private_mem d
    have hm : Sum.inr (k, p) ∈ d'.val.map (petalVertex l) := by
      rw [← h]
      exact Sym2.mem_map.mpr ⟨.inr p, hp, rfl⟩
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hm
    have hkl : l = k := by
      cases v with
      | inl r => cases hv
      | inr q => exact (Prod.mk.inj (Sum.inr.inj hv)).1
    subst l
    exact Prod.ext rfl (Subtype.ext <| (petalVertex k).sym2Map.injective h)
  · rintro ⟨z, hz⟩
    rw [power, SimpleGraph.edgeSet_iSup, Set.mem_iUnion] at hz
    obtain ⟨k, hk⟩ := hz
    rw [SimpleGraph.edgeSet_map] at hk
    obtain ⟨d, hd, heq⟩ := hk
    exact ⟨(k, ⟨d, hd⟩), Subtype.ext heq⟩

@[simp] theorem powerEdges_apply_val (k : Fin s) (d : T.graph.edgeSet) :
    (T.powerEdges s (k, d)).val = d.val.map (petalVertex k) := rfl

@[simp] theorem power_card_edges (s : ℕ) :
    Nat.card (T.power s).edgeSet = s * Nat.card T.graph.edgeSet := by
  rw [Nat.card_congr (T.powerEdges s).symm, Nat.card_prod, Nat.card_fin]

/-- The edge/private cancellation for disjoint petals only uses root independence,
not balance. This identity avoids dividing by zero even at `s = 0`. -/
theorem power_density_counts (s : ℕ) : Nat.card (T.power s).edgeSet * Nat.card P =
    Nat.card T.graph.edgeSet * Nat.card (Fin s × P) := by
  rw [power_card_edges, Nat.card_prod, Nat.card_fin, Nat.mul_assoc, Nat.mul_left_comm]

/-- Containment in a host is equivalent to an injective placement of the common roots
and all private tuples that preserves the edges of each base tree. No non-edges are tested. -/
theorem power_isContained_iff {V : Type*} (H : SimpleGraph V) (s : ℕ) :
    (T.power s).IsContained H ↔ ∃ (ρ : R → V) (p : Fin s → P → V),
      Injective (Sum.elim ρ (uncurry p)) ∧ ∀ (k : Fin s) (a b : R ⊕ P),
        T.graph.Adj a b → H.Adj (Sum.elim ρ (p k) a) (Sum.elim ρ (p k) b) := by
  constructor
  · rintro ⟨C⟩
    let ρ (r : R) := C (.inl r)
    let p (k : Fin s) (v : P) := C (.inr (k, v))
    have hplace : Sum.elim ρ (uncurry p) = C := by funext x; cases x <;> rfl
    have hrow (k : Fin s) (a : R ⊕ P) : Sum.elim ρ (p k) a = C (petalVertex k a) := by
      cases a <;> rfl
    refine ⟨ρ, p, hplace ▸ C.injective, fun k a b h => ?_⟩
    rw [hrow, hrow]
    exact C.toHom.map_adj (T.power_adj.mpr ⟨k, a, b, h, rfl, rfl⟩)
  · rintro ⟨ρ, p, hinj, hrows⟩
    have hrow (k : Fin s) (a : R ⊕ P) :
        Sum.elim ρ (uncurry p) (petalVertex k a) = Sum.elim ρ (p k) a := by cases a <;> rfl
    refine ⟨⟨⟨Sum.elim ρ (uncurry p), ?_⟩, hinj⟩⟩
    intro v w h
    obtain ⟨k, a, b, hab, rfl, rfl⟩ := T.power_adj.mp h
    simpa only [hrow] using hrows k a b hab

/-- Enlarging the number of petals preserves non-induced containment. -/
theorem power_mono {s t : ℕ} (hst : s ≤ t) : (T.power s).IsContained (T.power t) := by
  let f : Fin s ↪ Fin t := Fin.castLEEmb hst
  let g : PowerVertex R P s ↪ PowerVertex R P t :=
    (Function.Embedding.refl R).sumMap (f.prodMap (.refl P))
  have hg (k : Fin s) (x : R ⊕ P) : g (petalVertex k x) = petalVertex (f k) x := by
    cases x <;> rfl
  refine ⟨⟨⟨g, ?_⟩, g.injective⟩⟩
  intro v w h
  obtain ⟨k, a, b, hab, rfl, rfl⟩ := T.power_adj.mp h
  exact T.power_adj.mpr ⟨f k, a, b, hab,(hg k a).symm,(hg k b).symm⟩

section FinLabels

variable {r u : ℕ}

/-- Reindexing for interfaces requiring a single `Fin` vertex type. -/
def finPowerEquiv (r u s : ℕ) : PowerVertex (Fin r) (Fin u) s ≃ Fin (r + s * u) :=
  ((Equiv.refl (Fin r)).sumCongr finProdFinEquiv).trans finSumFinEquiv

def finPower (T : RootedGraph (Fin r) (Fin u)) (s : ℕ) : SimpleGraph (Fin (r + s * u)) :=
  (T.power s).map (finPowerEquiv r u s)

def finPowerIso (T : RootedGraph (Fin r) (Fin u)) (s : ℕ) : T.power s ≃g T.finPower s :=
  SimpleGraph.Iso.map (finPowerEquiv r u s) (T.power s)

theorem finPower_isBipartite (T : RootedGraph (Fin r) (Fin u)) (hT : T.graph.IsBipartite)
    (s : ℕ) : (T.finPower s).IsBipartite :=
  Colorable.of_hom (T.finPowerIso s).symm.toHom (T.power_isBipartite hT s)

end FinLabels
end RootedGraph

/-- Edge positions ready for a dimension count indexed by `Fin s × Fin e`. -/
def caterpillarPowerEdges {u e : ℕ} (hu : 0 < u) (he : u < e) (s : ℕ) :
    Fin s × Fin e ≃ ((caterpillar hu he).power s).edgeSet :=
  ((Equiv.refl _).prodCongr (caterpillarEdges hu he)).trans ((caterpillar hu he).powerEdges s)

@[simp] theorem caterpillarPowerEdges_val {u e s : ℕ} (hu : 0 < u) (he : u < e)
    (k : Fin s) (j : Fin e) : (caterpillarPowerEdges hu he s (k, j)).val =
      (caterpillarEdges hu he j).val.map (RootedGraph.petalVertex k) := rfl

end
end Erdos571.Trees

-- Kernel dependency checks for the tree witness and its clean-power interface.
