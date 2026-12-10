import Submission.DemandFinish
import Submission.ReservoirPool

/-! Close the packed data requests using the reservoir's batch of paired links. -/

open Finset SimpleGraph

namespace Erdos184.Highmin.DataRequests

variable {V : Type*} {G : SimpleGraph V}

private theorem four_ends {r : Req G} {P : V → Prop} (h : ∀ x ∈ r.ends, P x) :
    P r.a ∧ P r.b ∧ P r.e ∧ P r.f := by
  classical
  simpa only [Req.ends_eq, forall_mem_insert, mem_singleton, forall_eq] using h

private theorem mem_inner {U : Finset V} {a b x : V} (p : Link G U a b)
    (ha : a ∉ U) (hb : b ∉ U) (hx : x ∈ U) (hp : x ∈ p.walk.support) : x ∈ p.inner := by
  classical
  have hxa : x ≠ a := fun h => ha (h ▸ hx)
  have hxb : x ≠ b := fun h => hb (h ▸ hx)
  simp [Link.inner, hp, hxa, hxb]

variable [Fintype V] {E : Finset (Sym2 V)} {c : V → Finset V}

open scoped Classical in
/-- Passing to the subtype of requests counts each request once, even for a repeated endpoint. -/
private theorem index_endLoad (D : DataRequests G E c) (x : V) :
    (univ.filter fun i : D.T => x = i.1.a ∨ x = i.1.b ∨ x = i.1.e ∨ x = i.1.f).card ≤ 32 := by
  rw [univ_eq_attach, filter_attach (fun r : Req G => x = r.a ∨ x = r.b ∨ x = r.e ∨ x = r.f),
    card_map, card_attach]
  simpa only [Req.ends_eq, mem_insert, mem_singleton] using D.endLoad x

open scoped Classical in
/-- Route every packed request and assemble the resulting edge-disjoint cycles and orphan edges.
Only data-edge endpoints need valid host labels; in particular no label on an exception unused
by the data is constrained. For a `RouterPool`, take `fresh := pool.fresh hk hN`. -/
theorem route (D : DataRequests G E c) {Cs : Finset (Finset V)} {U : Finset V} {k : ℕ}
    (fresh : FreshOracle G Cs U k) (hk : 10 ^ 7 ≤ k)
    (hEG : E ⊆ G.edgeFinset) (hU : ∀ e ∈ E, ∀ x ∈ U, x ∉ e)
    (hhost : ∀ e ∈ E, ∀ x ∈ e, c x ∈ Cs ∧ x ∈ c x) : Nonempty (PaidFamily G E U) := by
  classical
  have hout (i : D.T) : i.1.a ∉ U ∧ i.1.b ∉ U ∧ i.1.e ∉ U ∧ i.1.f ∉ U := by
    apply four_ends (r := i.1) (P := fun x => x ∉ U)
    intro x hx
    exact Finset.disjoint_left.mp (DataRequests.avoid_verts D i.property hU) (i.1.ends_subset_verts hx)
  have hosts (i : D.T) : (∃ C ∈ Cs, i.1.a ∈ C ∧ i.1.b ∈ C) ∧
      (∃ C ∈ Cs, i.1.e ∈ C ∧ i.1.f ∈ C) := by
    have h (x : V) (hx : x ∈ i.1.ends) : c x ∈ Cs ∧ x ∈ c x := by
      obtain ⟨z, hz, hxz⟩ := Req.exists_edge_of_mem_verts (i.1.ends_subset_verts hx)
      exact hhost z (D.data_sub i.property hz) x hxz
    obtain ⟨ha, hb, he, hf⟩ := four_ends h
    obtain ⟨hab, hef⟩ := Req.hosts_eq (D.ok _ i.property)
    exact ⟨⟨_, ha.1, ha.2, hab.symm ▸ hb.2⟩, ⟨_, he.1, he.2, hef.symm ▸ hf.2⟩⟩
  obtain ⟨P, Q, _, hinner, hsep⟩ := fresh.batch hk (fun i : D.T => i.1.a) (fun i => i.1.b)
    (fun i => i.1.e) (fun i => i.1.f) (by simpa using D.card_le) (index_endLoad D) hout hosts
  refine D.assemble hEG hU (fun i => (P i).walk) (fun i => (Q i).walk)
    (fun i => (P i).path) (fun i => (Q i).path) (fun i => (P i).body) (fun i => (Q i).body) ?_
    (fun i => (P i).touch) (fun i => (Q i).touch) hsep
  intro i x hx hp hq
  obtain ⟨ha, hb, he, hf⟩ := hout i
  exact Finset.disjoint_left.mp (hinner i) (mem_inner (P i) ha hb hx hp) (mem_inner (Q i) he hf hx hq)

end Erdos184.Highmin.DataRequests
