import Submission.DirectInduct
import Submission.HostSchedule
import Submission.ProxyConcrete
import Submission.ProxyRealize
import Submission.TriplePay

/-! # Paying the outer part of a dense host

All vertices outside the healthy block survive in the quotient. Only the
unpaired spokes are incident to its proxy. The induction hypothesis bounds the
payment, while the distinct sites of the proxy edges bound routing traffic.
-/

namespace EG15

universe u
open EGJobs EGPackGlue EGProxy.Model EGShell EGScale.Scale Finset SimpleGraph

/-- Two distinct jobs cannot use the same proxy edge: they belong to distinct
pieces of the quotient edge partition. -/
private lemma proxy_site_injective {V W : Type*} [Fintype V] [Fintype W]
    {M : EGProxy.Model V W} (P : M.Plan) (t : P.Job → W)
    (ht : ∀ j : P.Job, j.val.val.Adj none (some (t j))) : Function.Injective t := by
  intro i j hij
  by_contra hn
  have hd := P.partition.1 i.val.property j.val.property
    (fun h ↦ hn (Subtype.ext (Subtype.ext h)))
  have hi : s(none, some (t i)) ∈ i.val.val.edgeSet := ht i
  have hj : s(none, some (t i)) ∈ j.val.val.edgeSet := by rw [hij]; exact ht j
  exact Set.disjoint_left.mp hd hi hj

open scoped Classical in
/-- Count terminals by their distinct sites, not by the possibly repeated
physical ports and not by the induction hypothesis's piece allowance. -/
private lemma proxy_limits {V W : Type*} [Fintype V] [Fintype W] {M : EGProxy.Model V W}
    (P : M.Plan) {n D : ℕ} (hn : Fintype.card W ≤ n)
    (hf : ∀ v, (univ.filter (fun t : W ↦ t ∈ M.A ∧ M.port t = v)).card ≤ D) :
    Limits (Family.mk P.src P.dst id (fun _ ↦ ∅)) n (2 * D) 1 0 := by
  classical
  have count (t : P.Job → W) (ht : ∀ j : P.Job, j.val.val.Adj none (some (t j))) (v : V) :
      (univ.filter (fun j ↦ M.port (t j) = v)).card ≤ D := by
    refine le_trans (Finset.card_le_card_of_injOn t (t := univ.filter
      (fun x : W ↦ x ∈ M.A ∧ M.port x = v)) ?_ (proxy_site_injective P t ht).injOn) (hf v)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, M.adj_none_some.mp (j.val.val.adj_sub (ht j)),
      (mem_filter.mp hj).2⟩
  rw [two_mul]
  exact limits_private ((Fintype.card_le_of_injective _
    (proxy_site_injective P _ (fun j ↦ (P.data j).ha))).trans hn)
    (count _ (fun j ↦ (P.data j).hb)) (count _ (fun j ↦ (P.data j).ha))

open scoped Classical in
/-- Replacing the healthy block by one vertex strictly reduces the order.
The survivor type here is the very finset subtype used by `ofRem`. -/
private theorem proxy_order_lt {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}
    (t : EGHost.Data G univ A) :
    Fintype.card (Option ↥(univ \ (t.B \ t.Z))) < Fintype.card V := by
  classical
  let C := t.B \ t.Z
  have hs : EGScale.Scale (univ : Finset V).card t.L := ⟨t.large, t.room⟩
  have hcard : Fintype.card (Option ↥(univ \ C)) + C.card = Fintype.card V + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    have h := card_sdiff_add_card_eq_card (Finset.subset_univ C)
    rw [card_univ] at h
    omega
  exact (EGDenseAllowance.shrink (card_sdiff_add_card_eq_card t.Z_subset)
    (hs.smallD t.block_large) (hs.posTier (e := 32) (by decide)) t.busy_le_D hcard.le).2

open scoped Classical in
/-- A packing on the one-proxy graph pays for the surviving edges, the unpaired
spokes of `w`, and exactly the reserve edges used to reconnect its open pieces. -/
theorem outer_part {V : Type u} [Fintype V] {G : SimpleGraph V} {A coef : ℕ}
    (t : EGHost.Data G Finset.univ A) {U : Finset V} (hU : U ⊆ t.B \ t.Z)
    (w : EGWithin.Plan (EGLocalEdges.links G (t.B \ t.Z) t.lowExt))
    (ih : EGDirect.Smaller.{u} coef (Fintype.card V)) :
    let d := EGPackGlue.shell G t.B t.Z t.X U w.Q.rem Finset.sdiff_subset
    let r := Fintype.card (Option ↥(Finset.univ \ d.C))
    ∃ (J : Type u) (_ : Fintype J) (k : ℕ) (pq : EG8.Part G d d.outer J J k),
      k ≤ EGOverlap.allowance coef r ∧
      EGJobs.Limits pq.jobs (Fintype.card V) (2 * EGScale.Scale.D (Fintype.card V) t.L) 1 0 ∧
      pq.jobs.Compatible ∧ pq.jobs.Inside (d.C : Set V) := by
  classical
  intro d r
  let Y := univ \ d.C
  have hrem (e) (he : e ∈ d.T) : e.2 ∈ Y ∧ e.1 ∉ Y ∧ G.Adj e.1 e.2 := by
    obtain ⟨ha, hx⟩ := d.sides (d.sub he)
    exact ⟨mem_sdiff.mpr ⟨mem_univ _, hx⟩, fun h ↦ (mem_sdiff.mp h).2 ha,
      (EGLocalEdges.mem_links.mp (d.sub he)).2.2⟩
  let M := ofRem G Y d.T hrem
  obtain ⟨P, hcost⟩ := M.plan_of_bounded (ih (W := Option ↥Y) M.Q (proxy_order_lt t))
  let jobs : Family V P.Job P.Job := ⟨P.src, P.dst, id, fun _ ↦ ∅⟩
  have hport {t : ↥Y} (ht : t ∈ M.A) : M.port t ∈ d.C :=
    (d.sides (d.sub (ofRem_port_mem G Y d.T hrem ht))).1
  have inside : jobs.Inside (d.C : Set V) := fun j ↦
    ⟨hport (M.adj_none_some.mp (j.val.val.adj_sub (P.data j).hb)),
      hport (M.adj_none_some.mp (j.val.val.adj_sub (P.data j).ha)),
      notMem_empty _, notMem_empty _⟩
  let pq : EG8.Part G d d.outer P.Job P.Job P.pieces.card := {
    jobs := jobs
    pay q := by
      let hKG := reserve_le G d.C d.U
      let p := q.mapLe hKG
      have hav (j : P.Job) (x : V) (hx : x ∈ (p.path j).support) : x ∉ Set.range M.site := by
        have hxC : x ∈ d.C := by
          rcases p.uses j x hx with rfl | rfl | hu
          · exact (inside j).1
          · exact (inside j).2.1
          · exact hU hu
        rintro ⟨t, rfl⟩
        exact (mem_sdiff.mp t.property).2 hxC
      obtain ⟨H, hHG, hbound, he⟩ := P.realize p.path p.isPath hav p.disjEdges
      refine ⟨of_outer d q.path hHG hbound (F := M.phys M.Q.edgeSet) ?_ ?_⟩
      · rw [he]
        apply congrArg (fun S ↦ M.phys M.Q.edgeSet ∪ S)
        exact Set.iUnion_congr fun j ↦ Walk.edgeSet_mapLe_eq_edgeSet hKG (q.path j)
      · intro a b
        simpa only [Y, EGPackGlue.spoke, mem_sdiff, mem_univ, true_and, and_left_comm, and_comm, and_assoc]
          using ofRem_mem_phys_edgeSet G Y d.T hrem (fun _ _ _ ↦ w.Q.sparse) a b }
  refine ⟨P.Job, inferInstance, P.pieces.card, pq, hcost, ?_, compatible_private, inside⟩
  apply proxy_limits P
  · simpa only [Fintype.card_coe] using Y.card_le_univ
  · intro v
    have hfull : EGSpokes.rowDegree d.S v ≤ D (univ : Finset V).card t.L :=
      (EGLocalEdges.link_bounds G t.B t.lowExt _ _ t.forward_bound).2 v
    apply (ofRem_port_fiber_card_le G Y d.T hrem v).trans
    apply (card_le_card (filter_subset_filter _ d.sub)).trans
    simpa only [card_univ, EGSpokes.rowDegree] using hfull

end EG15
