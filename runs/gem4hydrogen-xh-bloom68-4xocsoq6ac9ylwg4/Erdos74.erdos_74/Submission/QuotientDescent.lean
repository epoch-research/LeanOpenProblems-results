import Submission.FourStepSwap

/-!
# Quotient Descent and Refutation of Bad Graphs

This file proves:
- For any minimal counterexample `(bStar, NStar, H)` in `InClassF`, a contradiction follows by
  analyzing the hitting set `T` at scale `tStar = bStar - 1`:
  - If `T = ∅`, Voronoi-Tree and the 4-step swap directly 3-color `H`.
  - If `T ≠ ∅`, contracting `V(H) \ B_{r-1}(W)` into `Fin 2` yields a graph `H_hat` in `InClassF`
    with `bDist H_hat ≤ tStar < bStar`, contradicting minimality of `bStar`.
- Combining with `reduce_to_fin` and `tree_branching_hitting_sets` yields `no_bad_graph.{u}` for
  arbitrary universes `u`.
-/

open SimpleGraph

namespace Erdos74Disproof

/- Helper lemmas for deleting edges inside `W` -/

private lemma exists_shorter_walk_of_edge_in_T {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {T : Finset (Sym2 V)} {W : Finset V}
    (hTW : ∀ e ∈ T, ∀ x ∈ sym2Endpoints e, x ∈ W) :
    ∀ {u v : V} (w : H.Walk u v), (∃ e ∈ w.edges, e ∈ T) →
      ∃ w' ∈ W, ∃ q : H.Walk w' v, q.length < w.length := by
  intro u v w
  induction w with
  | nil =>
    rintro ⟨e, he, _⟩
    simp at he
  | @cons a x b hadj q ih =>
    rintro ⟨e, he, heT⟩
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · have hxW : x ∈ W := hTW s(a, x) heT x (by simp [mem_sym2Endpoints_iff])
      exact ⟨x, hxW, q, by simp⟩
    · obtain ⟨w', hw'W, q', hlen⟩ := ih ⟨e, hq, heT⟩
      exact ⟨w', hw'W, q', by simp; omega⟩

private lemma walk_lift_deleteEdges_of_disjoint {V : Type*} {H : SimpleGraph V}
    {T : Set (Sym2 V)} :
    ∀ {u v : V} (w : H.Walk u v), (∀ e ∈ w.edges, e ∉ T) →
      ∃ q : (H.deleteEdges T).Walk u v, q.length = w.length := by
  intro u v w
  induction w with
  | nil =>
    intro _
    exact ⟨Walk.nil, rfl⟩
  | @cons a x b hadj q ih =>
    intro hno
    have ha : s(a, x) ∉ T := hno s(a, x) (by simp)
    have hq : ∀ e ∈ q.edges, e ∉ T := fun e he => hno e (by simp [he])
    obtain ⟨q', hq'len⟩ := ih hq
    exact ⟨Walk.cons (deleteEdges_adj.mpr ⟨hadj, ha⟩) q', by simp [hq'len]⟩

private lemma ballSet_deleteEdges_subset_eq {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {T : Finset (Sym2 V)} {W : Finset V}
    (hTW : ∀ e ∈ T, ∀ x ∈ sym2Endpoints e, x ∈ W) (D : ℕ) :
    ballSet (H.deleteEdges (T : Set (Sym2 V))) W D = ballSet H W D := by
  ext v
  constructor
  · rintro ⟨w, hw, hle⟩
    have hne : (H.deleteEdges (T : Set (Sym2 V))).edist w v ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top D)).not_ge hle
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ D := by
      have : (p.length : ℕ∞) ≤ D := hp ▸ hle
      exact ENat.natCast_le_natCast.mp this
    let pH : H.Walk w v := p.map ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
    refine ⟨w, hw, (edist_le pH).trans ?_⟩
    simpa [pH] using ENat.natCast_le_natCast.mpr hplen
  · rintro ⟨w, hw, hle⟩
    have hne : H.edist w v ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top D)).not_ge hle
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ D := by
      have : (p.length : ℕ∞) ≤ D := hp ▸ hle
      exact ENat.natCast_le_natCast.mp this
    have hstrong : ∀ (n : ℕ) {u : V} (p₀ : H.Walk u v),
        p₀.length ≤ n → u ∈ W →
        ∃ w' ∈ W, ∃ q : (H.deleteEdges (T : Set (Sym2 V))).Walk w' v, q.length ≤ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro u p₀ hp₀len huW
        by_cases hex : ∃ e ∈ p₀.edges, e ∈ T
        · obtain ⟨w', hw'W, q₀, hq₀lt⟩ := exists_shorter_walk_of_edge_in_T hTW p₀ hex
          have hq₀_le : q₀.length ≤ p₀.length - 1 := by omega
          have hlt : q₀.length < n := lt_of_lt_of_le hq₀lt hp₀len
          obtain ⟨w'', hw''W, q'', hlen''⟩ := ih q₀.length hlt q₀ le_rfl hw'W
          exact ⟨w'', hw''W, q'', hlen''.trans (le_of_lt hlt)⟩
        · push Not at hex
          obtain ⟨q, hqlen⟩ := walk_lift_deleteEdges_of_disjoint p₀ hex
          exact ⟨u, huW, q, hqlen ▸ hp₀len⟩
    obtain ⟨w', hw'W, q, hqlen⟩ := hstrong D p hplen hw
    exact ⟨w', hw'W, (edist_le q).trans (ENat.natCast_le_natCast.mpr hqlen)⟩

private lemma ballSet_Z_deleteEdges_eq {N : ℕ} {H : SimpleGraph (Fin N)}
    {T : Finset (Sym2 (Fin N))} {W Z : Finset (Fin N)}
    (hTW : ∀ e ∈ T, ∀ x ∈ sym2Endpoints e, x ∈ W)
    (hreachW : ∀ v : Fin N, ∃ w ∈ W, H.Reachable w v)
    (hZ_pos : ∀ z ∈ Z, 4 ≤ layerDist H W z) :
    ballSet (H.deleteEdges (T : Set (Sym2 (Fin N)))) Z 3 = ballSet H Z 3 := by
  ext v
  constructor
  · rintro ⟨z, hz, hle⟩
    have hne : (H.deleteEdges (T : Set (Sym2 (Fin N)))).edist z v ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top 3)).not_ge hle
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ 3 := by
      have : (p.length : ℕ∞) ≤ 3 := hp ▸ hle
      exact ENat.natCast_le_natCast.mp this
    let pH : H.Walk z v := p.map ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
    exact ⟨z, hz, (edist_le pH).trans (by simpa [pH] using ENat.natCast_le_natCast.mpr hplen)⟩
  · intro hv
    obtain ⟨z, hz, hle⟩ := hv
    have hne : H.edist z v ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top 3)).not_ge hle
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ 3 := by
      have : (p.length : ℕ∞) ≤ 3 := hp ▸ hle
      exact ENat.natCast_le_natCast.mp this
    have hnoT : ∀ e ∈ p.edges, e ∉ (T : Set (Sym2 (Fin N))) := by
      intro e he heT
      induction e using Sym2.ind with | _ x y =>
      have hxW : x ∈ W := hTW s(x, y) heT x (by simp [mem_sym2Endpoints_iff])
      have hx0 : layerDist H W x = 0 := (layerDist_eq_zero_iff (hreachW x)).mpr hxW
      have hxsupp : x ∈ p.support := p.fst_mem_support_of_mem_edges he
      let p₁ : H.Walk z x := p.takeUntil x hxsupp
      have hp₁len : p₁.length ≤ p.length := p.length_takeUntil_le_length hxsupp
      have hwalk := layerDist_le_add_walk_length hreachW p₁
      have hz4 := hZ_pos z hz
      omega
    obtain ⟨q, hqlen⟩ := walk_lift_deleteEdges_of_disjoint p hnoT
    exact ⟨z, hz, (edist_le q).trans (hqlen ▸ ENat.natCast_le_natCast.mpr hplen)⟩

private lemma fin3_normalize :
    ∀ a b : Fin 3, a ≠ b →
      ∃ τ : Fin 3 → Fin 3, (∀ x y : Fin 3, x ≠ y → τ x ≠ τ y) ∧ τ a = 0 ∧ τ b = 1 := by
  intro a b hab
  refine ⟨fun x => if x = a then 0 else if x = b then 1 else 2, ?_, ?_, ?_⟩
  · intro x y hxy
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all
  · simp
  · simp [hab.symm]

private lemma walk_lift_deleteEdges_of_support {V : Type*} {G : SimpleGraph V}
    {E : Set (Sym2 V)} {a b : V} (w : G.Walk a b) (hno : ∀ e ∈ w.edges, e ∉ E) :
    ∃ w' : (G.deleteEdges E).Walk a b, w'.length = w.length :=
  walk_lift_deleteEdges_of_disjoint w hno

private lemma layer_diff_walk {V : Type*} {G : SimpleGraph V} (d : V → ℕ)
    (hd : ∀ {u v : V}, G.Adj u v → d u ≤ d v + 1 ∧ d v ≤ d u + 1) :
    ∀ {a b : V} (w : G.Walk a b), d a ≤ d b + w.length ∧ d b ≤ d a + w.length := by
  intro a b w
  induction w with
  | nil => simp
  | @cons x y z hxy q ih =>
    have h1 := hd hxy
    rw [Walk.length_cons]
    omega

/- Minimal counterexample descent contradiction -/

/-- No minimal counterexample `(bStar, NStar, H)` in `InClassF` can exist. -/
theorem descent_contradiction {N₀ : ℕ} (H₀ : SimpleGraph (Fin N₀)) (hH₀ : InClassF H₀) : False := by
  classical
  obtain ⟨bStar, NStar, H, hHF, hHb, h2le, hconn, hb_min, _⟩ :=
    exists_minimal_inClassF H₀ hH₀
  let tStar := bStar - 1
  have htStar_ge : 1 ≤ tStar := by omega
  have htStar_succ : tStar + 1 = bStar := by omega
  let s := tStar - 1
  have hs_succ : s + 1 = tStar := by omega
  have hs_succ2 : s + 2 = bStar := by omega
  let r := L s + 1
  have hr_ge11 : 11 ≤ r := by
    have := ten_le_L s
    dsimp [r]
    omega
  obtain ⟨T, hTsub, hTcard, hTcyc⟩ := hHF.2 tStar
  let H' : SimpleGraph (Fin NStar) := H.deleteEdges (T : Set (Sym2 (Fin NStar)))
  obtain ⟨E₀, hE₀sub, hE₀bip, hE₀card⟩ := exists_bDist_witness H
  have hE₀_le : E₀.card ≤ bStar := by omega
  obtain ⟨q_out_col⟩ := hE₀bip
  let q_out : Fin NStar → Fin 2 := q_out_col
  have hq_out : ∀ u v : Fin NStar, H.Adj u v → s(u, v) ∉ E₀ → q_out u ≠ q_out v := by
    intro u v huv hn
    exact q_out_col.valid (deleteEdges_adj.mpr ⟨huv, hn⟩)
  have hL_bound : (30 * bStar + 3 * (L s + 1) + 25) * (2 * tStar) ≤ L tStar := by
    have hdef : L (s + 1) = max (L s + 1) ((30 * (s + 2) + 3 * (L s + 1) + 25) * (2 * (s + 1))) :=
      rfl
    have hmax : (30 * (s + 2) + 3 * (L s + 1) + 25) * (2 * (s + 1)) ≤ L (s + 1) :=
      hdef ▸ le_max_right _ _
    rw [hs_succ, hs_succ2] at hmax
    exact hmax
  have hL_Z_bound : 14 * bStar ≤ L tStar := by
    have h1 : 14 * bStar ≤ (30 * bStar + 3 * (L s + 1) + 25) * (2 * tStar) := by
      have ht1 : 2 ≤ 2 * tStar := by omega
      have h2 : 14 * bStar ≤ 30 * bStar + 3 * (L s + 1) + 25 := by omega
      nlinarith
    exact h1.trans hL_bound
  have hnonempty : Nonempty (Fin NStar) := hconn.nonempty
  by_cases hT_empty : T = ∅
  · let v₀ : Fin NStar := Classical.arbitrary (Fin NStar)
    let W : Finset (Fin NStar) := {v₀}
    have hW_ne : W.Nonempty := Finset.singleton_nonempty v₀
    have hW_card : W.card ≤ 2 * tStar := by
      simp [W]
      omega
    have hreachW : ∀ v : Fin NStar, ∃ w ∈ W, H.Reachable w v := fun v =>
      ⟨v₀, Finset.mem_singleton_self v₀, hconn.preconnected v₀ v⟩
    obtain ⟨k, hrk, hk_le, hgap⟩ := exists_layer_gap (Γ := H) W E₀ hE₀_le r
    have hTW : ∀ e ∈ T, ∀ x ∈ sym2Endpoints e, x ∈ W := by
      intro e he
      rw [hT_empty] at he
      exact (Finset.notMem_empty e he).elim
    have hH'_eq : H' = H := by
      dsimp [H']
      rw [hT_empty, Finset.coe_empty, deleteEdges_empty]
    have hBW_bip : (H'.induce (ballSet H W (k + 3))).IsBipartite := by
      by_contra hnb
      have heq := ballSet_deleteEdges_subset_eq (H := H) hTW (k + 3)
      change ballSet H' W (k + 3) = ballSet H W (k + 3) at heq
      have hnb' : ¬ (H'.induce (ballSet H' W (k + 3))).IsBipartite := by
        rwa [heq]
      obtain ⟨a, c, hc, hodd, hclen⟩ := voronoi_tree_odd_cycle H' W (k + 3) hnb'
      have hmul : (2 * (k + 3) + 1) * W.card ≤ L tStar := by
        have h2k : 2 * (k + 3) + 1 ≤ 30 * bStar + 3 * (L s + 1) + 25 := by
          dsimp [r] at hk_le
          omega
        calc (2 * (k + 3) + 1) * W.card
            ≤ (30 * bStar + 3 * (L s + 1) + 25) * (2 * tStar) := Nat.mul_le_mul h2k hW_card
          _ ≤ L tStar := hL_bound
      have hgt := hTcyc a c hc hodd
      omega
    obtain ⟨p_col⟩ := hBW_bip
    let p : Fin NStar → Fin 2 := fun v =>
      if hv : v ∈ ballSet H W (k + 3) then p_col ⟨v, hv⟩ else 0
    have hp : ∀ u v : Fin NStar, H.Adj u v →
        u ∈ ballSet H W (k + 3) → v ∈ ballSet H W (k + 3) →
        0 ≤ layerDist H W u → 0 ≤ layerDist H W v → p u ≠ p v := by
      intro u v huv hu hv _ _
      dsimp only [p]
      rw [dif_pos hu, dif_pos hv]
      have huv' : H'.Adj u v := hH'_eq ▸ huv
      exact p_col.valid huv'
    let Z : Finset (Fin NStar) :=
      (edgeEndpoints E₀).filter (fun z => k + 7 ≤ layerDist H W z)
    have hZ_mem : ∀ z : Fin NStar, z ∈ Z ↔ z ∈ edgeEndpoints E₀ ∧ k + 7 ≤ layerDist H W z := by
      intro z
      simp [Z]
    have hZ_pos : ∀ z ∈ Z, 4 ≤ layerDist H W z := by
      intro z hz
      have := (hZ_mem z).mp hz
      omega
    have hZ_card : Z.card ≤ 2 * bStar := by
      calc Z.card ≤ (edgeEndpoints E₀).card := Finset.card_filter_le _ _
        _ ≤ 2 * E₀.card := edgeEndpoints_card_le E₀
        _ ≤ 2 * bStar := Nat.mul_le_mul_left 2 hE₀_le
    have hBZ_bip : (H.induce (ballSet H Z 3)).IsBipartite := by
      by_contra hnb
      have hnb' : ¬ (H'.induce (ballSet H' Z 3)).IsBipartite := by
        rwa [hH'_eq]
      obtain ⟨a, c, hc, hodd, hclen⟩ := voronoi_tree_odd_cycle H' Z 3 hnb'
      have hmul : (2 * 3 + 1) * Z.card ≤ L tStar := by
        have h1 : (2 * 3 + 1) * Z.card ≤ 14 * bStar := by omega
        exact h1.trans hL_Z_bound
      have hgt := hTcyc a c hc hodd
      omega
    obtain ⟨pZ_col⟩ := hBZ_bip
    let p_Z : Fin NStar → Fin 2 := fun v =>
      if hv : v ∈ ballSet H Z 3 then pZ_col ⟨v, hv⟩ else 0
    have hp_Z : ∀ u v : Fin NStar, H.Adj u v →
        u ∈ ballSet H Z 3 → v ∈ ballSet H Z 3 → p_Z u ≠ p_Z v := by
      intro u v huv hu hv
      dsimp only [p_Z]
      rw [dif_pos hu, dif_pos hv]
      exact pZ_col.valid huv
    have hcol3 : H.Colorable 3 :=
      colorable_three_of_four_step_swap hconn W hW_ne 0 k (Nat.zero_le k) E₀ q_out hq_out hgap
        p hp (fun _ => 0) (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
        (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) Z hZ_mem p_Z hp_Z
    exact hHF.1 hcol3
  · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
    let W : Finset (Fin NStar) := edgeEndpoints T
    have hW_ne : W.Nonempty := edgeEndpoints_nonempty_of_nonempty hT_ne
    have hW_card : W.card ≤ 2 * tStar := by
      calc W.card ≤ 2 * T.card := edgeEndpoints_card_le T
        _ ≤ 2 * tStar := Nat.mul_le_mul_left 2 hTcard
    have hTW : ∀ e ∈ T, ∀ x ∈ sym2Endpoints e, x ∈ W := by
      intro e he x hx
      exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    have hreachW : ∀ v : Fin NStar, ∃ w ∈ W, H.Reachable w v := by
      intro v
      obtain ⟨w, hw⟩ := hW_ne
      exact ⟨w, hw, hconn.preconnected w v⟩
    obtain ⟨k, hrk, hk_le, hgap⟩ := exists_layer_gap (Γ := H) W E₀ hE₀_le r
    have hBW_bip : (H'.induce (ballSet H W (k + 3))).IsBipartite := by
      by_contra hnb
      have heq := ballSet_deleteEdges_subset_eq (H := H) hTW (k + 3)
      change ballSet H' W (k + 3) = ballSet H W (k + 3) at heq
      have hnb' : ¬ (H'.induce (ballSet H' W (k + 3))).IsBipartite := by
        rwa [heq]
      obtain ⟨a, c, hc, hodd, hclen⟩ := voronoi_tree_odd_cycle H' W (k + 3) hnb'
      have hmul : (2 * (k + 3) + 1) * W.card ≤ L tStar := by
        have h2k : 2 * (k + 3) + 1 ≤ 30 * bStar + 3 * (L s + 1) + 25 := by
          dsimp [r] at hk_le
          omega
        calc (2 * (k + 3) + 1) * W.card
            ≤ (30 * bStar + 3 * (L s + 1) + 25) * (2 * tStar) := Nat.mul_le_mul h2k hW_card
          _ ≤ L tStar := hL_bound
      have hgt := hTcyc a c hc hodd
      omega
    obtain ⟨p_col⟩ := hBW_bip
    let p : Fin NStar → Fin 2 := fun v =>
      if hv : v ∈ ballSet H W (k + 3) then p_col ⟨v, hv⟩ else 0
    have hp_outside_W : ∀ u v : Fin NStar, H.Adj u v →
        u ∈ ballSet H W (k + 3) → v ∈ ballSet H W (k + 3) →
        1 ≤ layerDist H W u → 1 ≤ layerDist H W v → p u ≠ p v := by
      intro u v huv hu hv hu1 hv1
      have hnoT : s(u, v) ∉ (T : Set (Sym2 (Fin NStar))) := by
        intro hmem
        have huW : u ∈ W := hTW s(u, v) hmem u (by simp [mem_sym2Endpoints_iff])
        have hu0 := (layerDist_eq_zero_iff (hreachW u)).mpr huW
        omega
      dsimp only [p]
      rw [dif_pos hu, dif_pos hv]
      exact p_col.valid (deleteEdges_adj.mpr ⟨huv, hnoT⟩)
    have hp : ∀ u v : Fin NStar, H.Adj u v →
        u ∈ ballSet H W (k + 3) → v ∈ ballSet H W (k + 3) →
        r ≤ layerDist H W u → r ≤ layerDist H W v → p u ≠ p v :=
      fun u v huv hu hv hur hvr => hp_outside_W u v huv hu hv (by omega) (by omega)
    have hp_H' : ∀ u v : Fin NStar, H'.Adj u v →
        u ∈ ballSet H W (k + 3) → v ∈ ballSet H W (k + 3) → p u ≠ p v := by
      intro u v huv hu hv
      dsimp only [p]
      rw [dif_pos hu, dif_pos hv]
      exact p_col.valid huv
    let Z : Finset (Fin NStar) :=
      (edgeEndpoints E₀).filter (fun z => k + 7 ≤ layerDist H W z)
    have hZ_mem : ∀ z : Fin NStar, z ∈ Z ↔ z ∈ edgeEndpoints E₀ ∧ k + 7 ≤ layerDist H W z := by
      intro z
      simp [Z]
    have hZ_pos : ∀ z ∈ Z, 4 ≤ layerDist H W z := by
      intro z hz
      have := (hZ_mem z).mp hz
      omega
    have hZ_card : Z.card ≤ 2 * bStar := by
      calc Z.card ≤ (edgeEndpoints E₀).card := Finset.card_filter_le _ _
        _ ≤ 2 * E₀.card := edgeEndpoints_card_le E₀
        _ ≤ 2 * bStar := Nat.mul_le_mul_left 2 hE₀_le
    have hBZ_ge4 : ∀ {v : Fin NStar}, v ∈ ballSet H Z 3 → 4 ≤ layerDist H W v := by
      intro v hv
      obtain ⟨z, hzZ, hle⟩ := layerDist_le_add_three_of_mem_ballSet hreachW hv
      have hz := ((hZ_mem z).mp hzZ).2
      omega
    have hBZ_bip : (H.induce (ballSet H Z 3)).IsBipartite := by
      have hH'_ind_bip : (H'.induce (ballSet H' Z 3)).IsBipartite := by
        by_contra hnb
        obtain ⟨a, c, hc, hodd, hclen⟩ := voronoi_tree_odd_cycle H' Z 3 hnb
        have hmul : (2 * 3 + 1) * Z.card ≤ L tStar := by
          have h1 : (2 * 3 + 1) * Z.card ≤ 14 * bStar := by omega
          exact h1.trans hL_Z_bound
        have hgt := hTcyc a c hc hodd
        omega
      rw [ballSet_Z_deleteEdges_eq hTW hreachW hZ_pos] at hH'_ind_bip
      obtain ⟨cZ⟩ := hH'_ind_bip
      refine ⟨Coloring.mk cZ ?_⟩
      intro u v huv
      have hu4 := hBZ_ge4 u.2
      have hnoT : s(u.1, v.1) ∉ (T : Set (Sym2 (Fin NStar))) := by
        intro hmem
        have huW : u.1 ∈ W := hTW s(u.1, v.1) hmem u.1 (by simp [mem_sym2Endpoints_iff])
        have hu0 := (layerDist_eq_zero_iff (hreachW u.1)).mpr huW
        omega
      exact cZ.valid (deleteEdges_adj.mpr ⟨huv, hnoT⟩)
    obtain ⟨pZ_col⟩ := hBZ_bip
    let p_Z : Fin NStar → Fin 2 := fun v =>
      if hv : v ∈ ballSet H Z 3 then pZ_col ⟨v, hv⟩ else 0
    have hp_Z : ∀ u v : Fin NStar, H.Adj u v →
        u ∈ ballSet H Z 3 → v ∈ ballSet H Z 3 → p_Z u ≠ p_Z v := by
      intro u v huv hu hv
      dsimp only [p_Z]
      rw [dif_pos hu, dif_pos hv]
      exact pZ_col.valid huv
    -- Construct the quotient graph `G_hat` on `B_{r-1}(W) ⊕ Fin 2`
    let B : Set (Fin NStar) := ballSet H W (r - 1)
    have hB_iff : ∀ {v : Fin NStar}, v ∈ B ↔ layerDist H W v < r := by
      intro v
      dsimp only [B]
      rw [layerDist_le_iff]
      refine ⟨fun h => by omega, fun h => ⟨hreachW v, by omega⟩⟩
    let V_hat := {x : Fin NStar // x ∈ B} ⊕ Fin 2
    let G_hat : SimpleGraph V_hat :=
      { Adj := fun a b => match a, b with
          | Sum.inl x, Sum.inl y => H.Adj x.1 y.1
          | Sum.inl x, Sum.inr i => ∃ u : Fin NStar, u ∉ B ∧ H.Adj x.1 u ∧ p u = i
          | Sum.inr i, Sum.inl y => ∃ u : Fin NStar, u ∉ B ∧ H.Adj y.1 u ∧ p u = i
          | Sum.inr i, Sum.inr j => i ≠ j
        symm := ⟨by
          rintro (x | i) (y | j) h
          · exact h.symm
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨by
          rintro (x | i) h
          · exact H.loopless.irrefl x.1 h
          · exact h rfl⟩ }
    have hGhat_nc : ¬ G_hat.Colorable 3 := by
      intro hcol
      obtain ⟨c_hat⟩ := hcol
      have hadj01 : G_hat.Adj (Sum.inr 0) (Sum.inr 1) := show (0 : Fin 2) ≠ 1 by decide
      have hne01 : c_hat (Sum.inr 0) ≠ c_hat (Sum.inr 1) := c_hat.valid hadj01
      obtain ⟨τ, hτinj, hτ0, hτ1⟩ := fin3_normalize _ _ hne01
      let c'_hat : V_hat → Fin 3 := fun x => τ (c_hat x)
      have hc'_valid : ∀ {a b : V_hat}, G_hat.Adj a b → c'_hat a ≠ c'_hat b :=
        fun hab => hτinj _ _ (c_hat.valid hab)
      have hc'_inr : ∀ i : Fin 2, c'_hat (Sum.inr i) = castFin3 i := by
        intro i
        fin_cases i
        · exact hτ0
        · exact hτ1
      let c_in : Fin NStar → Fin 3 := fun v =>
        if hv : v ∈ B then c'_hat (Sum.inl ⟨v, hv⟩) else 0
      have hc_in : ∀ u v : Fin NStar, H.Adj u v →
          layerDist H W u < r → layerDist H W v < r → c_in u ≠ c_in v := by
        intro u v huv hu hv
        have huB : u ∈ B := hB_iff.mpr hu
        have hvB : v ∈ B := hB_iff.mpr hv
        dsimp only [c_in]
        rw [dif_pos huB, dif_pos hvB]
        exact hc'_valid (show G_hat.Adj (Sum.inl ⟨u, huB⟩) (Sum.inl ⟨v, hvB⟩) from huv)
      have hc_bdry : ∀ u v : Fin NStar, H.Adj u v →
          layerDist H W u < r → r ≤ layerDist H W v → c_in u ≠ castFin3 (p v) := by
        intro u v huv hu hv
        have huB : u ∈ B := hB_iff.mpr hu
        have hvnB : v ∉ B := fun h => by have := hB_iff.mp h; omega
        dsimp only [c_in]
        rw [dif_pos huB, ← hc'_inr (p v)]
        exact hc'_valid (show G_hat.Adj (Sum.inl ⟨u, huB⟩) (Sum.inr (p v)) from ⟨v, hvnB, huv, rfl⟩)
      have hcol3 : H.Colorable 3 :=
        colorable_three_of_four_step_swap hconn W hW_ne r k hrk E₀ q_out hq_out hgap
          p hp c_in hc_in hc_bdry Z hZ_mem p_Z hp_Z
      exact hHF.1 hcol3
    let π_V : Fin NStar → V_hat := fun v =>
      if hv : v ∈ B then Sum.inl ⟨v, hv⟩ else Sum.inr (p v)
    let T_hat : Finset (Sym2 V_hat) := T.image (Sym2.map π_V)
    have hT_hat_card : T_hat.card ≤ tStar := (Finset.card_image_le).trans hTcard
    have hT_hat_bip : (G_hat.deleteEdges (T_hat : Set (Sym2 V_hat))).IsBipartite := by
      let col2 : V_hat → Fin 2 := fun a => match a with
        | Sum.inl x => p x.1
        | Sum.inr i => i
      refine ⟨Coloring.mk col2 ?_⟩
      rintro (x | i) (y | j) hadj
      · rw [deleteEdges_adj] at hadj
        have hHxy : H.Adj x.1 y.1 := hadj.1
        have hxB : x.1 ∈ ballSet H W (k + 3) := ballSet_mono (by omega : r - 1 ≤ k + 3) x.2
        have hyB : y.1 ∈ ballSet H W (k + 3) := ballSet_mono (by omega : r - 1 ≤ k + 3) y.2
        have hnoT : s(x.1, y.1) ∉ T := by
          intro hmem
          apply hadj.2
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨s(x.1, y.1), hmem, ?_⟩
          simp [π_V, x.2, y.2]
        exact hp_H' x.1 y.1 (deleteEdges_adj.mpr ⟨hHxy, hnoT⟩) hxB hyB
      · rw [deleteEdges_adj] at hadj
        obtain ⟨u, hunB, hHxu, rfl⟩ := hadj.1
        have hxℓ : layerDist H W x.1 < r := hB_iff.mp x.2
        have huℓ : r ≤ layerDist H W u := by
          by_contra hlt
          exact hunB (hB_iff.mpr (by omega))
        have huℓ_le : layerDist H W u ≤ layerDist H W x.1 + 1 :=
          layerDist_le_add_one_of_adj (hreachW x.1) hHxu
        have hxB : x.1 ∈ ballSet H W (k + 3) :=
          layerDist_le_iff.mpr ⟨hreachW x.1, by omega⟩
        have huB : u ∈ ballSet H W (k + 3) :=
          layerDist_le_iff.mpr ⟨hreachW u, by omega⟩
        have hnoT : s(x.1, u) ∉ (T : Set (Sym2 (Fin NStar))) := by
          intro hmem
          have huW : u ∈ W := hTW s(x.1, u) hmem u (by simp [mem_sym2Endpoints_iff])
          have hu0 := (layerDist_eq_zero_iff (hreachW u)).mpr huW
          omega
        exact hp_H' x.1 u (deleteEdges_adj.mpr ⟨hHxu, hnoT⟩) hxB huB
      · rw [deleteEdges_adj] at hadj
        obtain ⟨u, hunB, hHyu, rfl⟩ := hadj.1
        have hyℓ : layerDist H W y.1 < r := hB_iff.mp y.2
        have huℓ : r ≤ layerDist H W u := by
          by_contra hlt
          exact hunB (hB_iff.mpr (by omega))
        have huℓ_le : layerDist H W u ≤ layerDist H W y.1 + 1 :=
          layerDist_le_add_one_of_adj (hreachW y.1) hHyu
        have hyB : y.1 ∈ ballSet H W (k + 3) :=
          layerDist_le_iff.mpr ⟨hreachW y.1, by omega⟩
        have huB : u ∈ ballSet H W (k + 3) :=
          layerDist_le_iff.mpr ⟨hreachW u, by omega⟩
        have hnoT : s(y.1, u) ∉ (T : Set (Sym2 (Fin NStar))) := by
          intro hmem
          have huW : u ∈ W := hTW s(y.1, u) hmem u (by simp [mem_sym2Endpoints_iff])
          have hu0 := (layerDist_eq_zero_iff (hreachW u)).mpr huW
          omega
        exact (hp_H' y.1 u (deleteEdges_adj.mpr ⟨hHyu, hnoT⟩) hyB huB).symm
      · rw [deleteEdges_adj] at hadj
        exact hadj.1
    have hGhat_cyc : ∀ s' : ℕ, ∃ E' : Finset (Sym2 V_hat),
        (E' : Set (Sym2 V_hat)) ⊆ G_hat.edgeSet ∧ E'.card ≤ s' ∧
        NoShortOddCycles (G_hat.deleteEdges (E' : Set (Sym2 V_hat))) (L s') := by
      intro s'
      by_cases hs' : tStar ≤ s'
      · let E' := T_hat.filter (fun e => e ∈ G_hat.edgeSet)
        refine ⟨E', ?_, (Finset.card_filter_le _ _).trans (hT_hat_card.trans hs'), ?_⟩
        · intro e he
          exact (Finset.mem_filter.mp he).2
        · have hdel_eq : G_hat.deleteEdges (E' : Set (Sym2 V_hat)) =
              G_hat.deleteEdges (T_hat : Set (Sym2 V_hat)) := by
            ext a b
            simp only [deleteEdges_adj, Finset.mem_coe, E', Finset.mem_filter, mem_edgeSet]
            tauto
          rw [hdel_eq]
          exact IsBipartite.noShortOddCycles hT_hat_bip (L s')
      · have hs'_le : s' ≤ s := by omega
        have hLs'_lt : L s' < r := lt_of_le_of_lt (L_mono hs'_le) (Nat.lt_succ_self (L s))
        obtain ⟨Ts', hTs'sub, hTs'card, hTs'cyc⟩ := hHF.2 s'
        let E' := (Ts'.image (Sym2.map π_V)).filter (fun e => e ∈ G_hat.edgeSet)
        refine ⟨E', ?_, (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans hTs'card), ?_⟩
        · intro e he
          exact (Finset.mem_filter.mp he).2
        · intro a c hc hodd
          by_contra! hcle
          by_cases hvisit : ∃ i : Fin 2, Sum.inr i ∈ c.support
          · obtain ⟨i, hi_supp⟩ := hvisit
            have hexT : ∃ e ∈ c.edges, e ∈ T_hat := by
              by_contra hnoT
              push Not at hnoT
              let cG : G_hat.Walk a a := c.map ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
              have hcG_noT : ∀ e ∈ cG.edges, e ∉ (T_hat : Set (Sym2 V_hat)) := by
                intro e he
                rw [Walk.edges_map, List.mem_map] at he
                obtain ⟨e', he', rfl⟩ := he
                simpa using hnoT e' he'
              obtain ⟨w_bip, hw_len⟩ := walk_lift_deleteEdges_of_support cG hcG_noT
              have hodd_bip : Odd w_bip.length := by rw [hw_len]; simpa [cG] using hodd
              exact not_isBipartite_of_walk_odd w_bip hodd_bip hT_hat_bip
            obtain ⟨e₀, he₀c, he₀T⟩ := hexT
            rw [Finset.mem_image] at he₀T
            obtain ⟨e, heT, he_eq⟩ := he₀T
            induction e using Sym2.ind with | _ x y =>
            have hxW : x ∈ W := hTW s(x, y) heT x (by simp [mem_sym2Endpoints_iff])
            have hx0 : layerDist H W x = 0 := (layerDist_eq_zero_iff (hreachW x)).mpr hxW
            have hxB : x ∈ B := hB_iff.mpr (by rw [hx0]; omega)
            let u₀ : V_hat := Sum.inl ⟨x, hxB⟩
            have hyW : y ∈ W := hTW s(x, y) heT y (by simp [mem_sym2Endpoints_iff])
            have hy0 : layerDist H W y = 0 := (layerDist_eq_zero_iff (hreachW y)).mpr hyW
            have hyB : y ∈ B := hB_iff.mpr (by rw [hy0]; omega)
            have he₀_eq : s(u₀, Sum.inl ⟨y, hyB⟩) = e₀ := by
              rw [← he_eq]
              simp [π_V, u₀, hxB, hyB]
            have hu₀_supp : u₀ ∈ c.support := c.fst_mem_support_of_mem_edges (he₀_eq ▸ he₀c)
            let c' := c.rotate u₀ hu₀_supp
            have hi_supp' : Sum.inr i ∈ c'.support :=
              (Walk.mem_support_rotate_iff c u₀ hu₀_supp).mpr hi_supp
            let d_hat : V_hat → ℕ := fun v => match v with
              | Sum.inl z => layerDist H W z.1
              | Sum.inr _ => r
            have hd_adj : ∀ {u v : V_hat}, G_hat.Adj u v →
                d_hat u ≤ d_hat v + 1 ∧ d_hat v ≤ d_hat u + 1 := by
              rintro (u | iu) (v | iv) huv
              · exact ⟨layerDist_le_add_one_of_adj (hreachW v.1) huv.symm,
                  layerDist_le_add_one_of_adj (hreachW u.1) huv⟩
              · obtain ⟨w, hwnB, hHuw, _⟩ := huv
                have huℓ : layerDist H W u.1 < r := hB_iff.mp u.2
                have hwℓ : r ≤ layerDist H W w := by
                  by_contra hlt
                  exact hwnB (hB_iff.mpr (by omega))
                have hw_le := layerDist_le_add_one_of_adj (hreachW u.1) hHuw
                dsimp only [d_hat]
                omega
              · obtain ⟨w, hwnB, hHvw, _⟩ := huv
                have hvℓ : layerDist H W v.1 < r := hB_iff.mp v.2
                have hwℓ : r ≤ layerDist H W w := by
                  by_contra hlt
                  exact hwnB (hB_iff.mpr (by omega))
                have hw_le := layerDist_le_add_one_of_adj (hreachW v.1) hHvw
                dsimp only [d_hat]
                omega
              · dsimp only [d_hat]
                omega
            let c'G : G_hat.Walk u₀ u₀ := c'.map ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
            have hc'G_len : c'G.length = c.length := by
              simp [c'G, c', Walk.length_rotate]
            have hi_suppG : Sum.inr i ∈ c'G.support := by
              simpa [c'G] using hi_supp'
            let w₁ := c'G.takeUntil (Sum.inr i) hi_suppG
            let w₂ := c'G.dropUntil (Sum.inr i) hi_suppG
            have hspec : w₁.append w₂ = c'G := c'G.take_spec hi_suppG
            have hlen_sum : w₁.length + w₂.length = c'G.length := by
              rw [← Walk.length_append, hspec]
            have hw₁_bound := layer_diff_walk d_hat hd_adj w₁
            have hw₂_bound := layer_diff_walk d_hat hd_adj w₂
            have hdu₀ : d_hat u₀ = 0 := hx0
            have hdinr : d_hat (Sum.inr i) = r := rfl
            omega
          · push Not at hvisit
            let unInl : V_hat → Fin NStar := fun v => match v with
              | Sum.inl x => x.1
              | Sum.inr _ => Classical.arbitrary (Fin NStar)
            have hlift_walk : ∀ {u v : V_hat} (w : (G_hat.deleteEdges (E' : Set (Sym2 V_hat))).Walk u v),
                (∀ z ∈ w.support, ∀ i : Fin 2, z ≠ Sum.inr i) →
                ∃ q : (H.deleteEdges (Ts' : Set (Sym2 (Fin NStar)))).Walk (unInl u) (unInl v),
                  q.length = w.length := by
              intro u v w
              induction w with
              | nil =>
                intro _
                exact ⟨Walk.nil, rfl⟩
              | @cons u₁ u₂ u₃ hadj q ih =>
                intro hnsupp
                have hu₁ : ∀ i, u₁ ≠ Sum.inr i := hnsupp u₁ (Walk.start_mem_support _)
                have hu₂ : ∀ i, u₂ ≠ Sum.inr i := hnsupp u₂ (by simp [Walk.support_cons])
                rcases u₁ with x₁ | i₁
                · rcases u₂ with x₂ | i₂
                  · have hq_nsupp : ∀ z ∈ q.support, ∀ i : Fin 2, z ≠ Sum.inr i := fun z hz =>
                      hnsupp z (List.mem_cons_of_mem _ hz)
                    obtain ⟨q', hq'len⟩ := ih hq_nsupp
                    rw [deleteEdges_adj] at hadj
                    have hHx : H.Adj x₁.1 x₂.1 := hadj.1
                    have hnTs' : s(x₁.1, x₂.1) ∉ (Ts' : Set (Sym2 (Fin NStar))) := by
                      intro hmem
                      apply hadj.2
                      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
                      refine ⟨⟨s(x₁.1, x₂.1), hmem, ?_⟩, ?_⟩
                      · simp [π_V, x₁.2, x₂.2]
                      · exact hHx
                    exact ⟨Walk.cons (deleteEdges_adj.mpr ⟨hHx, hnTs'⟩) q', by simp [unInl, hq'len]⟩
                  · exact (hu₂ i₂ rfl).elim
                · exact (hu₁ i₁ rfl).elim
            obtain ⟨qH, hqHlen⟩ := hlift_walk c (fun z hz i heq => hvisit i (heq ▸ hz))
            have hoddH : Odd qH.length := hqHlen ▸ hodd
            obtain ⟨v₀, cH, hcH, hcHodd, hcHlen, _, _⟩ :=
              exists_isCycle_odd_of_walk_odd qH.length qH rfl hoddH
            have hgt := hTs'cyc v₀ cH hcH hcHodd
            omega
    let M' := Fintype.card V_hat
    let e_hat : V_hat ≃ Fin M' := Fintype.equivFin V_hat
    let H_hat : SimpleGraph (Fin M') := G_hat.comap e_hat.symm
    have hH_hat_iso : G_hat ≃g H_hat :=
      ⟨e_hat, fun {a b} => by simp [H_hat]⟩
    have hH_hat_in : InClassF H_hat := by
      refine ⟨fun hcol => hGhat_nc (hcol.of_hom hH_hat_iso.toHom), fun s' => ?_⟩
      obtain ⟨E', hE'sub, hE'card, hE'cyc⟩ := hGhat_cyc s'
      let E'' := E'.image (Sym2.map e_hat)
      refine ⟨E'', ?_, (Finset.card_image_le).trans hE'card, ?_⟩
      · intro e he
        rw [Finset.mem_coe, Finset.mem_image] at he
        obtain ⟨y, hy, rfl⟩ := he
        induction y using Sym2.ind with | _ u v =>
        have hy' : G_hat.Adj u v := hE'sub hy
        change H_hat.Adj (e_hat u) (e_hat v)
        simpa [H_hat] using hy'
      · let hom : H_hat.deleteEdges (E'' : Set (Sym2 (Fin M'))) →g
            G_hat.deleteEdges (E' : Set (Sym2 V_hat)) :=
          ⟨e_hat.symm, by
            intro u v huv
            rw [deleteEdges_adj] at huv ⊢
            refine ⟨huv.1, fun hmem => huv.2 ?_⟩
            rw [Finset.mem_coe, Finset.mem_image]
            refine ⟨s(e_hat.symm u, e_hat.symm v), hmem, ?_⟩
            simp⟩
        have hinj : Function.Injective hom := fun _ _ h => e_hat.symm.injective (by simpa [hom] using h)
        exact noShortOddCycles_of_hom hom hinj hE'cyc
    have hbDist_hat : bDist H_hat ≤ tStar := by
      let T_hat' := T_hat.image (Sym2.map e_hat)
      have hcard' : T_hat'.card ≤ tStar := (Finset.card_image_le).trans hT_hat_card
      have hbip' : (H_hat.deleteEdges (T_hat' : Set (Sym2 (Fin M')))).IsBipartite := by
        obtain ⟨c2⟩ := hT_hat_bip
        refine ⟨c2.comap ⟨e_hat.symm, ?_⟩⟩
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        refine ⟨huv.1, fun hmem => huv.2 ?_⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨s(e_hat.symm u, e_hat.symm v), hmem, ?_⟩
        simp
      exact (bDist_le_of_isBipartite T_hat' hbip').trans hcard'
    have hmin_le := hb_min M' H_hat hH_hat_in
    omega

/-- There is no graph `G : SimpleGraph V` (`V : Type u`) with `¬ G.Colorable 3` such that
every finite subgraph `A` of `G` can be made bipartite by deleting at most `f A.verts.ncard` edges. -/
theorem no_bad_graph {V : Type*} (G : SimpleGraph V) (hnc : ¬ G.Colorable 3)
    (hbound : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ (A.deleteEdges E).coe.IsBipartite ∧
        E.ncard ≤ f A.verts.ncard) : False := by
  obtain ⟨N₀, H₀, hH₀nc, hH₀bound⟩ := reduce_to_fin hnc hbound
  exact descent_contradiction H₀ ⟨hH₀nc, tree_branching_hitting_sets H₀ hH₀bound⟩

end Erdos74Disproof
