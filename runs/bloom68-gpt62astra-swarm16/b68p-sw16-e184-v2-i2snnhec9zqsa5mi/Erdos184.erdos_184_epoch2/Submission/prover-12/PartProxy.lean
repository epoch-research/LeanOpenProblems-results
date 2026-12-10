import Submission.TriplePay
import Submission.ProxyConcrete
import Submission.ProxyRealize

/-! # Paying the outside of a shell through one proxy

All sites outside `C` survive in the quotient. Only `d.T`, the unpaired spokes,
are incident to the proxy. Lifting a quotient cycle may request a connection
between its two physical ports, including when those ports coincide.
-/

namespace EG8

universe u
open EGJobs EGPackGlue EGProxy.Model EGShell Finset SimpleGraph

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
  refine ⟨(Fintype.card_le_of_injective _ (proxy_site_injective P _ (fun j ↦ (P.data j).ha))).trans hn,
    ?_, ?_, fun _ ↦ by simp⟩
  · intro v
    simp only [Family.load, Finset.sum_add_distrib, ← Finset.card_filter, two_mul]
    exact add_le_add (count _ (fun j ↦ (P.data j).hb) v) (count _ (fun j ↦ (P.data j).ha) v)
  · intro j
    unfold Family.batchCard
    rw [sum_eq_single j]
    · simp
    · exact fun i _ hij ↦ if_neg hij
    · simp

open scoped Classical in
/-- A smaller packing on the one-proxy graph pays for the outer region and
exactly the reserve edges used to reconnect its open pieces. -/
theorem proxy_part {V : Type u} [Fintype V] (G : SimpleGraph V) (d : EGPackGlue.Index V)
    (hUC : d.U ⊆ d.C) (D coef : ℕ) (hT : ∀ e ∈ d.T, G.Adj e.1 e.2)
    (hun : ∀ a b x, (a,x) ∈ d.T → (b,x) ∈ d.T → a=b)
    (hrow : ∀ v, (d.T.filter fun e ↦ e.1 = v).card ≤ D)
    (hr : Fintype.card (Option ↥(Finset.univ \ d.C)) < Fintype.card V)
    (ih : ∀ {W : Type u} [Fintype W] (Q : SimpleGraph W), Fintype.card W < Fintype.card V →
      EGCyclePacking.Bounded Q (EGOverlap.allowance coef (Fintype.card W))) :
    ∃ (I : Type u) (_ : Fintype I) (k : ℕ) (pq : Part G d d.outer I I k),
      k ≤ EGOverlap.allowance coef (Fintype.card (Option ↥(Finset.univ \ d.C))) ∧
      EGJobs.Limits pq.jobs (Fintype.card V) (2 * D) 1 0 ∧ pq.jobs.Compatible ∧
      pq.jobs.Inside (d.C : Set V) := by
  classical
  let Y := univ \ d.C
  have hrem (e) (he : e ∈ d.T) : e.2 ∈ Y ∧ e.1 ∉ Y ∧ G.Adj e.1 e.2 := by
    obtain ⟨ha, hx⟩ := d.sides (d.sub he)
    exact ⟨mem_sdiff.mpr ⟨mem_univ _, hx⟩, fun h ↦ (mem_sdiff.mp h).2 ha, hT e he⟩
  let M := ofRem G Y d.T hrem
  obtain ⟨P, hcost⟩ := M.plan_of_bounded (ih M.Q hr)
  let jobs : Family V P.Job P.Job := ⟨P.src, P.dst, id, fun _ ↦ ∅⟩
  have hport {t : ↥Y} (ht : t ∈ M.A) : M.port t ∈ d.C :=
    (d.sides (d.sub (ofRem_port_mem G Y d.T hrem ht))).1
  have inside : jobs.Inside (d.C : Set V) := fun j ↦
    ⟨hport (M.adj_none_some.mp (j.val.val.adj_sub (P.data j).hb)),
      hport (M.adj_none_some.mp (j.val.val.adj_sub (P.data j).ha)),
      notMem_empty _, notMem_empty _⟩
  let pq : Part G d d.outer P.Job P.Job P.pieces.card := {
    jobs := jobs
    pay q := by
      let hKG := reserve_le G d.C d.U
      let r (j : P.Job) : M.G.Walk (P.src j) (P.dst j) := (q.path j).mapLe hKG
      have hav (j : P.Job) (x : V) (hx : x ∈ (r j).support) : x ∉ Set.range M.site := by
        rw [show (r j).support = (q.path j).support from Walk.support_mapLe_eq_support hKG _] at hx
        have hxC : x ∈ d.C := by
          rcases q.uses j x hx with rfl | rfl | hu
          · exact (inside j).1
          · exact (inside j).2.1
          · exact hUC hu
        rintro ⟨t, rfl⟩
        exact (mem_sdiff.mp t.property).2 hxC
      have hE (j : P.Job) : (r j).edgeSet = (q.path j).edgeSet :=
        Walk.edgeSet_mapLe_eq_edgeSet hKG (q.path j)
      have hd : Pairwise (fun i j ↦ Disjoint (r i).edgeSet (r j).edgeSet) := by
        intro i j hij
        rw [hE, hE]
        exact q.disjEdges hij
      obtain ⟨H, hHG, hbound, he⟩ := P.realize r (fun j ↦ (q.isPath j).mapLe hKG) hav hd
      refine ⟨of_outer d q.path hHG hbound (F := M.phys M.Q.edgeSet) ?_ ?_⟩
      · rw [he]
        apply congrArg (fun S ↦ M.phys M.Q.edgeSet ∪ S)
        exact Set.iUnion_congr hE
      · intro a b
        simpa only [Y, EGPackGlue.spoke, mem_sdiff, mem_univ, true_and, and_left_comm, and_comm, and_assoc]
          using ofRem_mem_phys_edgeSet G Y d.T hrem hun a b }
  refine ⟨P.Job, inferInstance, P.pieces.card, pq, hcost, ?_, fun _ _ hn he ↦ (hn he).elim, inside⟩
  apply proxy_limits P
  · simpa only [Fintype.card_coe] using Y.card_le_univ
  · exact fun v ↦ (ofRem_port_fiber_card_le G Y d.T hrem v).trans (hrow v)

end EG8
