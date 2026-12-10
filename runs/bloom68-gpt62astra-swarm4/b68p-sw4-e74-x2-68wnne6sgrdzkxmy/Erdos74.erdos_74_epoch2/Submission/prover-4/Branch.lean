import Submission.Local

/-!
# Finite witnesses for the failure of a short-walk edge cover

All finite walks of bounded length give a hypergraph of bounded rank on the edges of
a graph. A failure of its transversal number to be at most `k` is witnessed on a
bounded number of hyperedges, by branching on a hyperedge missed by the edges
chosen so far. This permits us to convert a sufficiently slowly growing local
edge-bipartization bound into global bounds on a sequence of transversals.
-/

open Filter SimpleGraph

namespace E74

/-- Size bound for a rooted search tree of depth `k` branching at most `L` ways. -/
private def nodes (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => L * nodes L k + 1

/-- No `k` additional edges cover the obstructions missed by `B`:
this has a certificate made up of at most `nodes L k` obstructions. -/
private theorem certificate {α I : Type*} [DecidableEq α] (s : I → Finset α) (L : ℕ)
    (hs : ∀ i, (s i).card ≤ L) (k : ℕ) (B : Finset α)
    (bad : ∀ D : Finset α, D.card ≤ k → ∃ i, ∀ a ∈ s i, a ∉ B ∪ D) :
    ∃ J : Finset I, J.card ≤ nodes L k ∧ ∀ D : Finset α, D.card ≤ k →
      ∃ i ∈ J, ∀ a ∈ s i, a ∉ B ∪ D := by
  classical
  induction k generalizing B with
  | zero =>
    obtain ⟨i, hi⟩ := bad ∅ (by simp)
    refine ⟨{i}, by simp [nodes], ?_⟩
    intro D hD
    obtain rfl : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    exact ⟨i, by simp, hi⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := bad ∅ (by simp)
    have branches (a : α) : ∃ J : Finset I, J.card ≤ nodes L k ∧
        ∀ D : Finset α, D.card ≤ k → ∃ j ∈ J, ∀ b ∈ s j, b ∉ insert a B ∪ D := by
      apply ih
      intro D hD
      obtain ⟨j, hj⟩ := bad (insert a D) ((Finset.card_insert_le a D).trans (by omega))
      exact ⟨j, by simpa [Finset.insert_union, Finset.union_insert] using hj⟩
    choose J hcard hcert using branches
    refine ⟨insert i ((s i).biUnion J), ?_, ?_⟩
    · calc
        _ ≤ ((s i).biUnion J).card + 1 := Finset.card_insert_le ..
        _ ≤ (∑ a ∈ s i, (J a).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
        _ ≤ (s i).card * nodes L k + 1 := by
          gcongr
          simpa using (s i).sum_le_card_nsmul (fun a => (J a).card) _ (fun a _ => hcard a)
        _ ≤ nodes L (k+1) := by change _ ≤ L * nodes L k + 1; gcongr; exact hs i
    · intro D hD
      by_cases h : ∃ a ∈ s i, a ∈ D
      · obtain ⟨a, ha, haD⟩ := h
        have hsmall : (D.erase a).card ≤ k := by rw [Finset.card_erase_of_mem haD]; omega
        obtain ⟨j, hj, hjD⟩ := hcert a _ hsmall
        refine ⟨j, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hj⟩), ?_⟩
        intro b hb hmem
        apply hjD b hb
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at *
        tauto
      · refine ⟨i, by simp, ?_⟩
        intro a ha ham
        rcases Finset.mem_union.mp ham with hb | hd
        · exact hi a ha (Finset.mem_union_left _ hb)
        · exact h ⟨a, ha, hd⟩

/-- For any prescribed finite-size windows there is a single diverging function
which on the `i`-th window is bounded by `i`. -/
private theorem slow_function (R : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ R i → f n ≤ i := by
  have h (n : ℕ) : ∃ i, n ≤ i + R i := ⟨n, by omega⟩
  let f (n : ℕ) := Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr (fun b => ?_), fun i n hr => Nat.find_min' (h n) (by omega)⟩
  refine ⟨(∑ i ∈ Finset.range b, (i + R i)) + 1, fun n hn => ?_⟩
  by_contra! hlt
  have hmem : f n ∈ Finset.range b := Finset.mem_range.mpr hlt
  have hle : f n + R (f n) ≤ ∑ i ∈ Finset.range b, (i + R i) :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (i + R i)) hmem
  have : n ≤ f n + R (f n) := Nat.find_spec (h n)
  omega

private structure Obstruction {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  base : V
  walk : G.Walk base base
  short : walk.length ≤ L
  bad : ¬ Even walk.length

/-- A slowly growing local edge-deletion bound produces small sets hitting all short odd walks,
at each of any prescribed sequence of length scales. -/
theorem slow_blockers.{u} (L : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ {V : Type u} (G : SimpleGraph V), LocalDel f G → ∀ i : ℕ,
        ∃ E : Finset (Sym2 V), E.card ≤ i ∧
          ∀ a (w : (G.deleteEdges (E : Set (Sym2 V))).Walk a a),
            w.length ≤ L i → Even w.length := by
  classical
  obtain ⟨f, hlim, hslow⟩ := slow_function (fun i => nodes (L i) i * (L i + 1))
  refine ⟨f, hlim, ?_⟩
  intro V G hlocal i
  let I := Obstruction G (L i)
  let s (p : I) := p.walk.edges.toFinset
  have hs (p : I) : (s p).card ≤ L i :=
    List.toFinset_card_le _ |>.trans (p.walk.length_edges ▸ p.short)
  have cover : ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ p : I, ∃ a ∈ s p, a ∈ E := by
    by_contra! hnc
    have bad (D : Finset (Sym2 V)) (hD : D.card ≤ i) : ∃ p : I, ∀ a ∈ s p, a ∉ ∅ ∪ D := by
      simpa using hnc D hD
    obtain ⟨J, hJ, hj⟩ := certificate s (L i) hs i ∅ bad
    let W := J.biUnion (fun p => p.walk.support.toFinset)
    have smallW : W.card ≤ nodes (L i) i * (L i + 1) := by
      apply le_trans Finset.card_biUnion_le
      calc
        _ ≤ J.card * (L i + 1) := by
          apply Finset.sum_le_card_nsmul
          intro p _
          exact (List.toFinset_card_le _).trans (p.walk.length_support ▸ Nat.add_le_add_right p.short 1)
        _ ≤ _ := Nat.mul_le_mul_right _ hJ
    obtain ⟨D, hD, hbip⟩ := hlocal W
    obtain ⟨p, hp, hav⟩ := hj D (hD.trans (hslow _ _ smallW))
    have havoid (e) (he : e ∈ p.walk.edges) : e ∉ (D : Set _) := by
      simpa using hav _ (List.mem_toFinset.mpr he)
    let w := p.walk.toDeleteEdges (D : Set _) havoid
    have hwS : w.support = p.walk.support := p.walk.support_transfer _
    have hwin (a) (ha : a ∈ w.support) : a ∈ (W : Set V) := by
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr (hwS ▸ ha)⟩
    have heven := two_colorable_iff_forall_loop_even.mp hbip _ (w.induce (W : Set V) hwin)
    have hwi : (w.induce (W : Set V) hwin).length = w.length := by
      have h := congrArg Walk.length (w.map_induce (s := (W : Set V)) (hw := hwin))
      rw [Walk.length_map] at h
      exact h
    rw [hwi] at heven
    exact p.bad ((p.walk.length_transfer _) ▸ heven)
  obtain ⟨E, hE, hit⟩ := cover
  refine ⟨E, hE, fun a w hw => ?_⟩
  by_contra hnot
  let v := w.mapLe (G.deleteEdges_le (E : Set _))
  have hlen : v.length = w.length := w.length_map ..
  let p : I := ⟨a, v, hlen.symm ▸ hw, hlen.symm ▸ hnot⟩
  obtain ⟨e, he, heE⟩ := hit p
  have hmem : e ∈ w.edges := (w.edges_mapLe_eq_edges _ ▸ List.mem_toFinset.mp he)
  have := w.edges_subset_edgeSet hmem
  exact (G.edgeSet_deleteEdges (E : Set _) ▸ this).2 heE

end E74
