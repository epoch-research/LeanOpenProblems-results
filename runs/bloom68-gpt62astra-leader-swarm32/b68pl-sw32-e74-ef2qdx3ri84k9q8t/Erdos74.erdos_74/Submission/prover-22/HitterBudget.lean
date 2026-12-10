import Submission.FiniteObstruction

/-! A local bipartizing budget supplies bounded transversals of short odd walks. -/

open SimpleGraph Filter
namespace Erdos74
variable {V : Type*} {G : SimpleGraph V}

private theorem local_hit (S : Finset V) (D : Finset (Sym2 V))
    (h : ((G.deleteEdges (D : Set _)).induce (S : Set V)).IsBipartite)
    (v : V) (p : G.Walk v v) (hs : ∀ x ∈ p.support, x ∈ S) (ho : Odd p.length) :
    ∃ e ∈ p.edges, e ∈ D := by
  classical
  by_contra! hn
  let q := p.toDeleteEdges (D : Set _) hn
  have hq : ∀ x ∈ q.support, x ∈ (S : Set V) := by
    simpa only [q,Walk.toDeleteEdges,Walk.support_transfer,Finset.mem_coe] using hs
  let w := q.induce (S : Set V) hq
  have heven := two_colorable_iff_forall_loop_even.mp h _ w
  have hw : (w.map (Embedding.induce _).toHom).length = w.length := Walk.length_map ..
  rw [show w.map (Embedding.induce _).toHom = q from q.map_induce hq] at hw
  rw [← hw] at heven
  have hq_len : q.length = p.length := p.length_transfer _
  exact (Nat.not_odd_iff_even.mpr (hq_len ▸ heven)) ho

structure ShortOddLoop (G : SimpleGraph V) (L : ℕ) where
  v : V
  p : G.Walk v v
  hlen : p.length ≤ L
  hodd : Odd p.length

theorem boundedHitter (G : SimpleGraph V) {f : ℕ → ℕ} (L t : ℕ)
    (hf : ∀ n, n ≤ (L+1)^(t+2) → f n ≤ t)
    (hg : ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
        ((G.deleteEdges (D:Set _)).induce (S:Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ t ∧ ∀ v (p : (G.deleteEdges (E : Set _)).Walk v v),
        p.length ≤ L → ¬Odd p.length := by
  classical
  let b : ShortOddLoop G L → Finset (Sym2 V) := fun w => w.p.edges.toFinset
  have hlen (w : ShortOddLoop G L) : (b w).card ≤ L :=
    w.p.edges.toFinset_card_le.trans (w.p.length_edges.trans_le w.hlen)
  obtain ⟨E,hE,he⟩ := smallHitter b L t hlen (by
    intro F hF
    let support := fun (w : ShortOddLoop G L) ↦ w.p.support.toFinset
    let S := F.biUnion support
    have hs : S.card ≤ (L+1)^(t+2) := calc
      S.card ≤ F.card * (L+1) := Finset.card_biUnion_le_card_mul F support _ fun w _ ↦ by
        apply (w.p.support.toFinset_card_le).trans
        rw [w.p.length_support]
        exact Nat.add_le_add_right w.hlen 1
      _ ≤ (L+1)^(t+1) * (L+1) := Nat.mul_le_mul_right _ hF
      _ = _ := (pow_succ _ _).symm
    obtain ⟨D,hD,hb⟩ := hg S
    refine ⟨D,hD.trans (hf _ hs),?_⟩
    intro w hw
    obtain ⟨e,he,hem⟩ := local_hit S D hb w.v w.p (fun x hx ↦
      Finset.mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr hx⟩) w.hodd
    exact ⟨e,List.mem_toFinset.mpr he,hem⟩)
  refine ⟨E,hE,?_⟩
  intro v p hp ho
  let q := p.mapLe (G.deleteEdges_le (E : Set _))
  have hq : q.length = p.length := p.length_mapLe _
  obtain ⟨e,hew,heE⟩ := he ⟨v,q,hq.trans_le hp,hq.symm ▸ ho⟩
  have he' : e ∈ q.edges := List.mem_toFinset.mp hew
  rw [show q.edges = p.edges from p.edges_mapLe_eq_edges _] at he'
  have hh := p.edges_subset_edgeSet he'
  rw [G.edgeSet_deleteEdges] at hh
  exact hh.2 heE

/-- A budget which stays below a chosen cost on every specified initial segment. -/
theorem slow_budget (B : ℕ → ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ r n, n ≤ B r → f n ≤ r / d := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ k + B k := ⟨n,Nat.le_add_right ..⟩
  let q (n : ℕ) := Nat.find (ex n)
  have hq (n) : n ≤ q n+B (q n) := Nat.find_spec (ex n)
  refine ⟨fun n => q n / d, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro b
    let T := (Finset.range (b*d)).sup (fun k => k+B k)
    filter_upwards [eventually_ge_atTop (T+1)] with n hn
    apply (Nat.le_div_iff_mul_le hd).2
    by_contra! hsmall
    have hmem : q n ∈ Finset.range (b*d) := Finset.mem_range.2 hsmall
    have hle : q n+B (q n) ≤ T := Finset.le_sup (f := fun k => k+B k) hmem
    have := hq n
    omega
  · intro r n hn
    have h : q n ≤ r := Nat.find_min' (ex n) (show n ≤ r+B r by omega)
    exact Nat.div_le_div_right h
end Erdos74
