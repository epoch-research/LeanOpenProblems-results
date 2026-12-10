import FormalConjecturesUtil

/-!
# From simple permutation orbits to a graph decomposition

The orbit index is the quotient by `Equiv.Perm.SameCycle`. Edges in each orbit
are projected to unordered pairs in the ambient graph; only their endpoints are
vertices of the corresponding subgraph.
-/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V E : Type*}

private abbrev Orbit (f : Equiv.Perm E) := Quotient (Equiv.Perm.SameCycle.setoid f)

private abbrev cls (f : Equiv.Perm E) (e : E) : Orbit f := Quotient.mk _ e

private theorem cls_eq {f : Equiv.Perm E} {a b : E} : cls f a = cls f b ↔ f.SameCycle a b :=
  Quotient.eq

private theorem cls_apply (f : Equiv.Perm E) (e : E) : cls f (f e) = cls f e :=
  cls_eq.mpr (Equiv.Perm.SameCycle.refl f e).apply_left

private theorem cls_symm_apply (f : Equiv.Perm E) (e : E) : cls f (f.symm e) = cls f e :=
  cls_eq.mpr (Equiv.Perm.SameCycle.refl f e).symm_apply_left

private theorem cls_pow (f : Equiv.Perm E) (n : ℕ) (e : E) : cls f ((f ^ n) e) = cls f e :=
  cls_eq.mpr (Equiv.Perm.SameCycle.refl f e).pow_left

section OrbitSubgraph

variable (G : SimpleGraph V) (src dst : E → V) (f : Equiv.Perm E)
variable (adj : ∀ e, G.Adj (src e) (dst e)) (hflow : ∀ e, src (f e) = dst e)
variable (q : Orbit f)

private def orbitSubgraph : G.Subgraph where
  verts := {v | ∃ e, cls f e = q ∧ src e = v}
  Adj v w := ∃ e, cls f e = q ∧ s(src e, dst e) = s(v, w)
  adj_sub := by
    rintro v w ⟨e, _, h⟩
    rw [← G.mem_edgeSet, ← h]
    exact adj e
  edge_vert := by
    rintro v w ⟨e, he, h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · exact ⟨e, he, h.1⟩
    · exact ⟨f e, (cls_apply f e).trans he, (hflow e).trans h.2⟩
  symm := ⟨fun v w ⟨e, he, h⟩ => ⟨e, he, h.trans (Sym2.eq_swap)⟩⟩

local notation "Hq" => orbitSubgraph G src dst f adj hflow q

private theorem mem_orbitSubgraph_edgeSet (p : Sym2 V) :
    p ∈ (Hq).edgeSet ↔ ∃ e, cls f e = q ∧ s(src e, dst e) = p := by
  induction p using Sym2.ind with | h v w => rfl

private theorem orbitSubgraph_connected [Finite E] : (Hq).coe.Connected := by
  let vertex (e : E) (he : cls f e = q) : (Hq).verts := ⟨src e, e, he, rfl⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  have reach (n : ℕ) : (Hq).coe.Reachable (vertex a ha)
      (vertex ((f ^ n) a) ((cls_pow f n a).trans ha)) := by
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      apply ih.trans
      apply Adj.reachable
      refine ⟨(f ^ n) a, (cls_pow f n a).trans ha, ?_⟩
      simp only [vertex, pow_succ', Equiv.Perm.mul_apply, hflow]
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨vertex a ha, fun w => ?_⟩
  obtain ⟨b, hb, hbw⟩ := w.property
  obtain ⟨n, hn⟩ := (cls_eq.mp (ha.trans hb.symm)).exists_nat_pow_eq
  have hw : vertex ((f ^ n) a) ((cls_pow f n a).trans ha) = w :=
    Subtype.ext ((congrArg src hn).trans hbw)
  exact hw ▸ reach n

include adj hflow in
/-- An incoming edge and an outgoing edge at the same source cannot lead to
one and the same neighbor: they would be the same unordered edge, hence the
same index, forcing a loop. -/
private theorem neighbors_ne (distinct : Function.Injective (fun e => s(src e, dst e))) (e : E) :
    dst e ≠ src (f.symm e) := by
  have hp : dst (f.symm e) = src e := by simpa using (hflow (f.symm e)).symm
  intro h
  have he : e = f.symm e := distinct (Sym2.eq_iff.mpr (Or.inr ⟨hp.symm, h⟩))
  exact (adj e).ne ((congrArg src he).trans h.symm)

private theorem orbitSubgraph_neighbors
    (simple : ∀ e e', f.SameCycle e e' → src e = src e' → e = e') (e : E) (he : cls f e = q) :
    (Hq).neighborSet (src e) = {dst e, src (f.symm e)} := by
  have hp : dst (f.symm e) = src e := by simpa using (hflow (f.symm e)).symm
  ext w
  change (∃ b, cls f b = q ∧ s(src b, dst b) = s(src e, w)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · have hbe := simple b e (cls_eq.mp (hb.trans he.symm)) h.1
      exact Or.inl (h.2.symm.trans (congrArg dst hbe))
    · have hbe := simple (f b) e (cls_eq.mp ((cls_apply f b).trans (hb.trans he.symm)))
          ((hflow b).trans h.2)
      have hpred : b = f.symm e := by simpa using congrArg f.symm hbe
      exact Or.inr (h.1.symm.trans (congrArg src hpred))
  · rintro (rfl | rfl)
    · exact ⟨e, he, rfl⟩
    · exact ⟨f.symm e, (cls_symm_apply f e).trans he, Sym2.eq_iff.mpr (Or.inr ⟨rfl, hp⟩)⟩

private theorem orbitSubgraph_regular [Fintype V] [DecidableEq V]
    (distinct : Function.Injective (fun e => s(src e, dst e)))
    (simple : ∀ e e', f.SameCycle e e' → src e = src e' → e = e') : (Hq).coe.IsRegularOfDegree 2 := by
  intro v
  obtain ⟨e, he, hve⟩ := v.property
  calc
    (Hq).coe.degree v = ((Hq).coe.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = ((Hq).neighborSet v).ncard := Set.ncard_congr' (Subgraph.coeNeighborSetEquiv v)
    _ = 2 := by
      rw [← hve, orbitSubgraph_neighbors G src dst f adj hflow q simple e he]
      exact Set.ncard_pair (neighbors_ne G src dst f adj hflow distinct e)

end OrbitSubgraph

/-- For a leftover (unordered) edge choose its one-edge subgraph. Its edge
count as a graph on its own vertices is also one. -/
private theorem exists_edge_piece [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : Sym2 V) (hp : p ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {p} ∧ H.coe.edgeFinset.card = 1 := by
  induction p using Sym2.ind with
  | h a b =>
    let H := G.subgraphOfAdj hp
    have hs : H.edgeSet = {s(a, b)} := edgeSet_subgraphOfAdj hp
    refine ⟨H, hs, ?_⟩
    calc
      H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
      _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ = 1 := by rw [H.image_coe_edgeSet_coe, hs, Set.ncard_singleton]

/-- For a finite indexed family, unique membership for each ambient edge
implies the set-theoretic edge partition required by `IsDecomposition`. -/
private theorem decomposition_of_unique {I : Type*} [Fintype I] {G : SimpleGraph V}
    (P : I → G.Subgraph) (hu : ∀ z ∈ G.edgeSet, ∃! i, z ∈ (P i).edgeSet) :
    IsDecomposition G (Finset.univ.image P) := by
  constructor
  · intro H hH K hK hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hne (congrArg P ((hu z ((P i).edgeSet_subset hi)).unique hi hj))
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, hz⟩
      exact H.edgeSet_subset hz
    · intro hz
      obtain ⟨i, hi⟩ := (hu z hz).exists
      exact ⟨P i, Finset.mem_image_of_mem P (Finset.mem_univ i), hi⟩

/-- Projecting simple orbits of a flow permutation gives a cycle-or-edge
decomposition, with one available piece per orbit and per leftover edge.
The orbit count is the cardinality of the quotient by `SameCycle` (including
singleton orbits), as in `EG184.numOrbs` in the standalone splitting lemma. -/
theorem exists_decomposition_of_perm {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : SimpleGraph V) (src dst : E → V) (f : Equiv.Perm E)
    (adj : ∀ e, G.Adj (src e) (dst e))
    (distinct : Function.Injective (fun e => s(src e, dst e)))
    (hflow : ∀ e, src (f e) = dst e)
    (simple : ∀ e e', f.SameCycle e e' → src e = src e' → e = e')
    (F : Finset (Sym2 V)) (hdisj : Disjoint F (Finset.univ.image (fun e => s(src e, dst e))))
    (hcover : F ∪ Finset.univ.image (fun e => s(src e, dst e)) = G.edgeFinset) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ F.card + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  have hF (p : F) : (p : Sym2 V) ∈ G.edgeSet := by
    apply mem_edgeFinset.mp
    rw [← hcover]
    exact Finset.mem_union_left _ p.property
  choose L hL hcard using fun p : F => exists_edge_piece G p (hF p)
  let P : ↥F ⊕ Orbit f → G.Subgraph := Sum.elim L (orbitSubgraph G src dst f adj hflow)
  have left (a : F) (z : Sym2 V) : z ∈ (P (.inl a)).edgeSet ↔ z = a := by
    change z ∈ (L a).edgeSet ↔ _
    rw [hL a, Set.mem_singleton_iff]
  have right (q : Orbit f) (z : Sym2 V) :
      z ∈ (P (.inr q)).edgeSet ↔ ∃ e, cls f e = q ∧ s(src e, dst e) = z :=
    mem_orbitSubgraph_edgeSet G src dst f adj hflow q z
  refine ⟨Finset.univ.image P, ?_, decomposition_of_unique P ?_, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    cases i with
    | inl a => exact Or.inr (hcard a)
    | inr q => exact Or.inl ⟨orbitSubgraph_connected G src dst f adj hflow q,
        orbitSubgraph_regular G src dst f adj hflow q distinct simple⟩
  · intro z hz
    have hz' := mem_edgeFinset.mpr hz
    rw [← hcover] at hz'
    rcases Finset.mem_union.mp hz' with hzF | hzE
    · refine ⟨.inl ⟨z, hzF⟩, (left _ _).mpr rfl, ?_⟩
      rintro (a | q) ha
      · exact congrArg Sum.inl (Subtype.ext ((left a z).mp ha).symm)
      · obtain ⟨e, _, he⟩ := (right q z).mp ha
        exact (Finset.disjoint_left.mp hdisj hzF (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩)).elim
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp hzE
      refine ⟨.inr (cls f e), (right _ _).mpr ⟨e, rfl, he⟩, ?_⟩
      rintro (a | q) ha
      · have hzF : z ∈ F := (left a z).mp ha ▸ a.property
        exact (Finset.disjoint_left.mp hdisj hzF hzE).elim
      · obtain ⟨b, hb, h⟩ := (right q z).mp ha
        have hbe : b = e := distinct (h.trans he.symm)
        exact congrArg Sum.inr (hb.symm.trans (congrArg (cls f) hbe))
  · calc
      (Finset.univ.image P).card ≤ (Finset.univ : Finset (↥F ⊕ Orbit f)).card := Finset.card_image_le
      _ = _ := by simp [Nat.card_eq_fintype_card]

end EG184
