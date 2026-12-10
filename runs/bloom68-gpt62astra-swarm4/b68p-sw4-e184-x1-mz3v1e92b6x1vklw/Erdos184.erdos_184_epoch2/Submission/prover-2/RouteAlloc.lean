import Submission.RetireSpec
import Mathlib

/-!
# Allocating return routes

Project each job's walk to the graph of its own unordered label pairs. A simple
return path there uses each pair at most once, and each use is witnessed by an
original edge of the job. These two facts give the two bounds in `Retire.Ports.cap`.
-/

namespace Erdos184.RouteAlloc

open SimpleGraph Finset Function
open scoped Classical

variable {V I J : Type*} {G : SimpleGraph V}

/-- The simple graph of the label pairs occurring among `S`; loops are discarded. -/
private def quotientGraph (label : V → I) (S : Set (Sym2 V)) : SimpleGraph I :=
  fromEdgeSet (Sym2.map label '' S)

/-- Project a walk, skipping steps that do not change label. -/
private theorem projected_reachable (label : V → I) {S : Set (Sym2 V)} {x y : V}
    (p : G.Walk x y) (hp : p.edgeSet ⊆ S) :
    (quotientGraph label S).Reachable (label x) (label y) := by
  induction p with
  | nil => exact .rfl
  | @cons u v w huv p ih =>
    rw [Walk.edgeSet_cons] at hp
    have ht := ih ((Set.subset_insert _ _).trans hp)
    by_cases he : label u = label v
    · rw [he]; exact ht
    · have ha : (quotientGraph label S).Adj (label u) (label v) :=
        ⟨⟨s(u, v), hp (Set.mem_insert _ _), rfl⟩, he⟩
      exact ha.reachable.trans ht

/-- A simple chain of blocks, indexed including both endpoints. -/
private structure Chain (I : Type*) where
  k : ℕ
  box : Fin (k + 1) ↪ I

private def Chain.pair (t : Chain I) (i : Fin t.k) : Sym2 I :=
  s(t.box i.castSucc, t.box i.succ)

private theorem Chain.not_diag (t : Chain I) (i : Fin t.k) : ¬ (t.pair i).IsDiag := by
  intro hd
  have he : i.val = i.val + 1 := congrArg Fin.val (t.box.injective (Sym2.mk_isDiag_iff.mp hd))
  omega

private theorem Chain.pair_injective (t : Chain I) : Injective t.pair := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h, _⟩ | ⟨h, h'⟩
  · exact Fin.ext <| congrArg (Fin.val : Fin (t.k + 1) → ℕ) (t.box.injective h)
  · have h₁ : i.val = j.val + 1 := congrArg Fin.val (t.box.injective h)
    have h₂ : i.val + 1 = j.val := congrArg Fin.val (t.box.injective h')
    omega

private theorem exists_chain (label : V → I) {x y : V} (p : G.Walk x y) :
    ∃ t : Chain I, t.box 0 = label y ∧ t.box (Fin.last t.k) = label x ∧
      ∀ i, ∃ e ∈ p.edgeSet, e.map label = t.pair i := by
  obtain ⟨w, hw⟩ := (projected_reachable label p (S := p.edgeSet) (fun _ h ↦ h)).symm.exists_isPath
  let t : Chain I := { k := w.length, box :=
    ⟨fun i ↦ w.getVert i.val, fun a b h ↦ Fin.ext <|
      hw.getVert_injOn (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h⟩ }
  exact ⟨t, w.getVert_zero, w.getVert_length, fun i ↦ (w.adj_getVert_succ i.isLt).1⟩

private abbrev Slot (t : J → Chain I) := (j : J) × Fin (t j).k

private def key (t : J → Chain I) (a : Slot t) : Sym2 I := (t a.1).pair a.2

private abbrev Requests (t : J → Chain I) (q : Sym2 I) := {a : Slot t // key t a = q}

/-- A given pair is requested at most once by each job. -/
private theorem job_injective (t : J → Chain I) (q : Sym2 I) :
    Injective (fun r : Requests t q ↦ r.val.1) := by
  rintro ⟨⟨j, a⟩, ha⟩ ⟨⟨j', b⟩, hb⟩ (h : j = j')
  subst j'
  have hab : a = b := (t j).pair_injective (ha.trans hb.symm)
  cases hab
  rfl

/-- An unordered edge mapping to `s(a, b)` can be oriented from label `a` to label `b`. -/
private theorem exists_orientation (label : V → I) {a b : I} {e : Sym2 V}
    (hm : e.map label = s(a, b)) :
    ∃ u v : V, s(u, v) = e ∧ label u = a ∧ label v = b := by
  obtain ⟨u, v⟩ := e
  rcases Sym2.eq_iff.mp hm with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨u, v, rfl, hu, hv⟩
  · exact ⟨v, u, Sym2.eq_swap, hv, hu⟩

variable [Fintype V] [Fintype J]
variable {D : I → Finset V} {label : V → I} {A R : Finset V} {K E : ℕ} {x y : J → V}

/-- Distinct requests for a fixed pair have distinct original witness edges. -/
private theorem requests_le_fiber (p : (j : J) → G.Walk (x j) (y j))
    (hpA : ∀ j v, v ∈ (p j).support → v ∈ A)
    (hd : Pairwise fun j j' ↦ Disjoint (p j).edgeSet (p j').edgeSet) (t : J → Chain I)
    (hr : ∀ a : Slot t, ∃ e ∈ (p a.1).edgeSet, e.map label = key t a) (q : Sym2 I) :
    Fintype.card (Requests t q) ≤ (Retire.fiber G A label q).card := by
  choose orig hwalk hmap using fun r : Requests t q ↦ hr r.val
  let pick (r : Requests t q) : ↥(Retire.fiber G A label q) := ⟨orig r, by
    simp only [Retire.fiber, mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨(p r.val.1).edges_subset_edgeSet (hwalk r),
      fun v hv ↦ hpA _ v (Walk.mem_support_of_mem_edges (hwalk r) hv),
      (hmap r).trans r.property⟩⟩
  have hinj : Injective pick := by
    intro a b hab
    apply job_injective t q
    by_contra h
    have he : orig a = orig b := congrArg Subtype.val hab
    exact Set.disjoint_left.mp (hd h) (hwalk a) (he.symm ▸ hwalk b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hinj

variable [Fintype I]

/-- Embed each request fiber into its pool, then assemble the embeddings over the
unordered label pair. The map back to the pair is `Sym2.map label` by `H.spec`. -/
private theorem allocate_pairs (H : Retire.Ports G D label A R K E) (hK : Fintype.card J ≤ K)
    (t : J → Chain I)
    (hF : ∀ q, Fintype.card (Requests t q) ≤ (Retire.fiber G A label q).card) :
    ∃ f : Slot t ↪ Sym2 V, ∀ a, f a ∈ H.pool (key t a) := by
  have bound (q : Sym2 I) : Fintype.card (Requests t q) ≤ (H.pool q).card := by
    by_cases hd : q.IsDiag
    · have hempty : IsEmpty (Requests t q) := ⟨fun a ↦ (t a.val.1).not_diag a.val.2
          ((congrArg Sym2.IsDiag a.property).mpr hd)⟩
      exact (Fintype.card_eq_zero_iff.mpr hempty).trans_le (Nat.zero_le _)
    · have hJ := Fintype.card_le_of_injective _ (job_injective t q)
      exact (le_min (hJ.trans hK) (hF q)).trans (H.cap q hd)
  let emb (q : Sym2 I) : Requests t q ↪ ↥(H.pool q) :=
    Classical.choice <| Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using bound q)
  let lift (q : Sym2 I) : Requests t q ↪ {e : Sym2 V // e.map label = q} :=
    ⟨fun a ↦ ⟨emb q a, (H.spec q _ (emb q a).property).2.1⟩,
      fun _ _ h ↦ (emb q).injective (Subtype.ext
        (congrArg (fun e : {e : Sym2 V // e.map label = q} ↦ e.val) h))⟩
  let middle : (Σ q, Requests t q) ↪ (Σ q : Sym2 I, {e : Sym2 V // e.map label = q}) :=
    Embedding.sigmaMap (Function.Embedding.refl _) lift
  let f := (Equiv.sigmaFiberEquiv (key t)).symm.toEmbedding.trans
    (middle.trans (Equiv.sigmaFiberEquiv (Sym2.map label)).toEmbedding)
  exact ⟨f, fun a ↦ (emb (key t a) ⟨a, rfl⟩).property⟩

private theorem oriented_supply (H : Retire.Ports G D label A R K E) {a b : I} {e : Sym2 V}
    (he : e ∈ H.pool s(a, b)) :
    ∃ u v : V, s(u, v) = e ∧ G.Adj u v ∧ u ∈ D a ∧ v ∈ D b ∧
      (u ∉ A ∧ u ∉ R) ∧ (v ∉ A ∧ v ∉ R) := by
  obtain ⟨heG, hmap, hout⟩ := H.spec _ _ he
  obtain ⟨u, v, rfl, hu, hv⟩ := exists_orientation label hmap
  obtain ⟨huA, huR, huD⟩ := hout u (Sym2.mem_mk_left _ _)
  obtain ⟨hvA, hvR, hvD⟩ := hout v (Sym2.mem_mk_right _ _)
  exact ⟨u, v, rfl, heG, hu ▸ huD, hv ▸ hvD, ⟨huA, huR⟩, hvA, hvR⟩

/-- Allocate distinct oriented return edges, in the pool of the exact consecutive
block pair. This version does not need the section property of `label` on `D`. -/
theorem exists_routes_in_pools (H : Retire.Ports G D label A R K E)
    (hA : ∀ v ∈ A, v ∈ D (label v)) (hK : Fintype.card J ≤ K)
    (p : (j : J) → G.Walk (x j) (y j)) (hpA : ∀ j v, v ∈ (p j).support → v ∈ A)
    (hd : Pairwise fun j j' ↦ Disjoint (p j).edgeSet (p j').edgeSet) :
    ∃ d : (j : J) → Retire.Route G D label A R (y j) (x j),
      Injective (fun h : Σ j, Fin (d j).k ↦ (d h.1).edge h.2) ∧
      ∀ j i, (d j).edge i ∈ H.pool s((d j).box i.castSucc, (d j).box i.succ) := by
  choose t hfirst hlast hrep using fun j ↦ exists_chain label (p j)
  obtain ⟨f, hf⟩ := allocate_pairs H hK t (requests_le_fiber p hpA hd t fun a ↦ hrep a.1 a.2)
  choose src dst he hadj hs_mem ht_mem hs_out ht_out using fun (j : J) (i : Fin (t j).k) ↦
    oriented_supply H (a := (t j).box i.castSucc) (b := (t j).box i.succ) (hf ⟨j, i⟩)
  let d (j : J) : Retire.Route G D label A R (y j) (x j) := {
    k := (t j).k
    box := (t j).box
    box_inj := (t j).box.injective
    start := hfirst j ▸ hA _ (hpA j _ (p j).end_mem_support)
    stop := hlast j ▸ hA _ (hpA j _ (p j).start_mem_support)
    src := src j
    dst := dst j
    adj := hadj j
    src_mem := hs_mem j
    dst_mem := ht_mem j
    src_out := hs_out j
    dst_out := ht_out j }
  have hedge (a : Slot t) : (d a.1).edge a.2 = f a := he a.1 a.2
  refine ⟨d, ?_, ?_⟩
  · intro a b hab
    exact f.injective ((hedge a).symm.trans (hab.trans (hedge b)))
  · intro j i
    rw [hedge ⟨j, i⟩]
    exact hf ⟨j, i⟩

/-- Allocate return routes for any pairwise edge-disjoint family of walks in `A`.
The return direction is from `y j` to `x j`; zero-length returns are allowed. -/
theorem exists_routes (H : Retire.Ports G D label A R K E)
    (hA : ∀ v ∈ A, v ∈ D (label v)) (_hlabel : ∀ i v, v ∈ D i → label v = i)
    (hK : Fintype.card J ≤ K) (p : (j : J) → G.Walk (x j) (y j))
    (hpA : ∀ j v, v ∈ (p j).support → v ∈ A)
    (hd : Pairwise fun j j' ↦ Disjoint (p j).edgeSet (p j').edgeSet) :
    ∃ d : (j : J) → Retire.Route G D label A R (y j) (x j),
      Injective (fun h : Σ j, Fin (d j).k ↦ (d h.1).edge h.2) ∧
      ∀ j i, (d j).edge i ∈ univ.biUnion H.pool := by
  obtain ⟨d, hd', hm⟩ := exists_routes_in_pools H hA hK p hpA hd
  exact ⟨d, hd', fun j i ↦ mem_biUnion.mpr ⟨_, mem_univ _, hm j i⟩⟩

end Erdos184.RouteAlloc
