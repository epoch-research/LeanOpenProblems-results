import FormalConjecturesUtil

/-! # Extracting a cycle partition from a simple-circuit permutation -/

noncomputable section
namespace Erdos184Aux
open Equiv Equiv.Perm SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A permutation of oriented edges respecting endpoints and having vertex-simple orbits
    gives a decomposition into connected 2-regular subgraphs. -/
theorem decomposition_of_simple_circuits
    (a b : G.edgeSet → V) (σ : Perm G.edgeSet)
    (hE : ∀ e : G.edgeSet, s(a e, b e) = e.val)
    (hc : ∀ e, b e = a (σ e))
    (hs : ∀ e f, σ.SameCycle e f → b e = b f → e = f) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧ IsDecomposition G D ∧
      D.card ≤ Nat.card (Quotient (SameCycle.setoid σ)) := by
  classical
  let Q := Quotient (SameCycle.setoid σ)
  let c (e : G.edgeSet) : Q := Quotient.mk (SameCycle.setoid σ) e
  have hq {e f : G.edgeSet} : c e = c f ↔ σ.SameCycle e f := @Quotient.eq _ (SameCycle.setoid σ) e f
  have hσ (e : G.edgeSet) : c (σ e) = c e := hq.mpr (SameCycle.refl σ e).apply_right.symm
  have hσ' (e : G.edgeSet) : c (σ.symm e) = c e := by simpa using (hσ (σ.symm e)).symm
  have hc' (e : G.edgeSet) : b (σ.symm e) = a e := by simpa using hc (σ.symm e)
  have hab (e : G.edgeSet) : G.Adj (a e) (b e) := G.mem_edgeSet.mp (hE e ▸ e.property)
  have happ (e : G.edgeSet) : a e ≠ b (σ e) := by
    intro he
    have ee : e = σ e := Subtype.ext <| (hE e).symm.trans <|
      (Sym2.eq_iff.mpr <| Or.inr ⟨he, hc e⟩).trans (hE _)
    exact (hab e).ne ((congrArg a ee).trans (hc e).symm)
  let H (q : Q) : G.Subgraph := {
    verts := {v | ∃ e, c e = q ∧ b e = v}
    Adj := fun u v ↦ ∃ e, c e = q ∧ s(u,v) = e.val
    adj_sub := by
      intro u v h
      obtain ⟨e, _, hv⟩ := h
      exact G.mem_edgeSet.mp (hv ▸ e.property)
    edge_vert := by
      intro u v h
      obtain ⟨e, he, hv⟩ := h
      rcases Sym2.eq_iff.mp (hv.trans (hE e).symm) with hin | hout
      · exact ⟨σ.symm e, (hσ' e).trans he, (hc' e).trans hin.1.symm⟩
      · exact ⟨e, he, hout.1.symm⟩
    symm := ⟨by
      intro u v h
      obtain ⟨e, he, hv⟩ := h
      exact ⟨e, he, Sym2.eq_swap.trans hv⟩⟩ }
  have edge {q : Q} (e : G.edgeSet) (he : c e = q) : (H q).Adj (a e) (b e) :=
    ⟨e, he, hE _⟩
  have vertex {q : Q} (e : G.edgeSet) (he : c e = q) : b e ∈ (H q).verts := ⟨e, he, rfl⟩
  have hneigh {q : Q} (e : G.edgeSet) (he : c e = q) :
      (H q).neighborSet (b e) = {a e, b (σ e)} := by
    ext w
    change (∃ f, c f = q ∧ s(b e,w) = f.val) ↔ w ∈ ({a e, b (σ e)} : Set V)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, hx⟩
      rcases Sym2.eq_iff.mp (hx.trans (hE f).symm) with hin | hout
      · have eq' : σ e = f := σ.symm.injective <| by
          rw [symm_apply_apply]
          exact hs _ _ (hq.mp ((he.trans hf.symm).trans (hσ' f).symm)) (hin.1.trans (hc' f).symm)
        exact Or.inr (hin.2.trans (congrArg b eq'.symm))
      · obtain rfl : e = f := hs _ _ (hq.mp (he.trans hf.symm)) hout.1
        exact Or.inl hout.2
    · rintro (rfl | rfl)
      · exact ⟨e, he, Sym2.eq_swap.trans (hE _)⟩
      · exact ⟨σ e, (hσ _).trans he, by rw [hc e]; exact hE _⟩
  have hreg (q : Q) : (H q).coe.IsRegularOfDegree 2 := by
    intro v
    obtain ⟨e, he, h⟩ := v.property
    rw [Subgraph.coe_degree, Subgraph.degree]
    have := Set.ncard_eq_toFinset_card' ((H q).neighborSet v.val)
    rw [Set.toFinset_card] at this
    rw [← this, ← h, hneigh e he, Set.ncard_pair (happ e)]
  have hconn (q : Q) : (H q).coe.Connected := by
    have hnon : Nonempty (H q).verts := by
      induction q using Quotient.inductionOn with
      | h e => exact ⟨⟨_, vertex e rfl⟩⟩
    refine ⟨?_⟩
    · intro v w
      obtain ⟨e, he, hve⟩ := v.property
      obtain ⟨f, hf, hwf⟩ := w.property
      have hsc := hq.mp (he.trans hf.symm)
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      have hr (k : ℕ) : ∃ hmem : b ((σ^k) e) ∈ (H q).verts,
          (H q).coe.Reachable v ⟨_, hmem⟩ := by
        induction k with
        | zero =>
          simp only [pow_zero, Perm.one_apply]
          exact ⟨vertex e he, by convert (Reachable.refl v) using 1; exact Subtype.ext hve⟩
        | succ k ih =>
          obtain ⟨_, hprev⟩ := ih
          simp only [pow_succ', mul_apply]
          have hqk : c ((σ ^ k) e) = q := (hq.mpr (SameCycle.refl σ e).pow_right).symm.trans he
          have ha := edge (σ ((σ^k) e)) ((hσ _).trans hqk)
          rw [← hc] at ha
          exact ⟨vertex _ ((hσ _).trans hqk), hprev.trans (SimpleGraph.Adj.reachable (G := (H q).coe) ha)⟩
      obtain ⟨hm, h⟩ := hr n
      convert h using 1
      exact Subtype.ext (by simpa [hn] using hwf.symm)
  have hmem (q : Q) (e : Sym2 V) : e ∈ (H q).edgeSet ↔ ∃ f, c f = q ∧ e = f.val := by
    induction e using Sym2.ind with | h u v => exact Iff.rfl
  let D := Finset.univ.image H
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨hconn q, by convert! hreg q⟩
  · intro K hK L hL hne
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hL
    apply Set.disjoint_left.mpr
    intro e he he'
    obtain ⟨f, hf, hfe⟩ := (hmem _ _).mp he
    obtain ⟨g, hg, hge⟩ := (hmem _ _).mp he'
    obtain rfl : f = g := Subtype.ext (hfe.symm.trans hge)
    exact hne (congrArg H (hf.symm.trans hg))
  · ext e
    constructor
    · intro h
      obtain ⟨K, _, h⟩ := Set.mem_iUnion₂.mp h
      exact K.edgeSet_subset h
    · intro he
      let f : G.edgeSet := ⟨_, he⟩
      exact Set.mem_iUnion₂.mpr ⟨H (c f), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (hmem _ _).mpr ⟨f, rfl, rfl⟩⟩
  · simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using
      (Finset.card_image_le (f := H) (s := Finset.univ))

end Erdos184Aux
