import FormalConjecturesUtil

open SimpleGraph Filter

namespace Erdos74

private theorem finite_obstruction_aux {W E : Type*}
    (b : W → Finset E) (L : ℕ) (hs : ∀ w, (b w).card ≤ L) (t : ℕ) (A : Set W)
    (bad : ¬∃ T : Finset E, T.card ≤ t ∧ ∀ w ∈ A, ∃ e ∈ b w, e ∈ T) :
    ∃ F : Finset W, (↑F : Set W) ⊆ A ∧ F.card ≤ (L + 1) ^ t ∧
      ¬∃ T : Finset E, T.card ≤ t ∧ ∀ w ∈ F, ∃ e ∈ b w, e ∈ T := by
  classical
  obtain ⟨w, hw⟩ : A.Nonempty := by
    by_contra! h
    exact bad ⟨∅, by simp, fun w hw => (Set.notMem_empty w (h ▸ hw)).elim⟩
  induction t generalizing A w with
  | zero =>
    refine ⟨{w}, by simpa, by simp, ?_⟩
    rintro ⟨T, hT, h⟩
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    simpa using h w (by simp)
  | succ t ih =>
    have branch (e : E) : ∃ F : Finset W,
        (↑F : Set W) ⊆ {u ∈ A | e ∉ b u} ∧ F.card ≤ (L+1)^t ∧
          ¬∃ T : Finset E, T.card ≤ t ∧ ∀ u ∈ F, ∃ i ∈ b u, i ∈ T := by
      have hbad : ¬∃ T : Finset E, T.card ≤ t ∧
          ∀ u ∈ {u ∈ A | e ∉ b u}, ∃ i ∈ b u, i ∈ T := by
        rintro ⟨T, hcard, hh⟩
        apply bad
        refine ⟨insert e T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
        intro u hu
        by_cases he : e ∈ b u
        · exact ⟨e, he, Finset.mem_insert_self _ _⟩
        · obtain ⟨i, hbi, hiT⟩ := hh u ⟨hu, he⟩
          exact ⟨i, hbi, Finset.mem_insert_of_mem hiT⟩
      have hne : ({u ∈ A | e ∉ b u} : Set W).Nonempty := by
        by_contra! h
        exact hbad ⟨∅, by simp, fun u hu => (Set.notMem_empty u (h ▸ hu)).elim⟩
      exact ih _ hbad _ hne.choose_spec
    choose Fs hFs hsize hbad using branch
    refine ⟨insert w ((b w).biUnion Fs), ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hb
      · exact hw
      · obtain ⟨e, _, hu'⟩ := Finset.mem_biUnion.mp hb
        exact (hFs e hu').1
    · calc
        _ ≤ ((b w).biUnion Fs).card + 1 := Finset.card_insert_le _ _
        _ ≤ (b w).card * ((L+1)^t) + 1 := by
          gcongr
          exact Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => hsize e)
        _ ≤ L * ((L+1)^t) + ((L+1)^t) := by gcongr; exacts [hs w, Nat.one_le_pow _ _ (by omega)]
        _ = (L+1)^(t+1) := by ring
    · rintro ⟨T, hcard, hh⟩
      obtain ⟨e, he, hem⟩ := hh w (Finset.mem_insert_self _ _)
      apply hbad e
      refine ⟨T.erase e, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hem]; omega
      · intro u hu
        have emit : u ∈ insert w ((b w).biUnion Fs) :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, hu⟩)
        obtain ⟨i, hbi, hiT⟩ := hh u emit
        refine ⟨i, hbi, Finset.mem_erase.mpr ⟨?_, hiT⟩⟩
        rintro rfl
        exact (hFs i hu).2 hbi

theorem smallHitter {W E : Type*}
    (edges : W → Finset E) (L t : ℕ) (hL : ∀ w, (edges w).card ≤ L)
    (good : ∀ F : Finset W, F.card ≤ (L+1)^(t+1) →
        ∃ T : Finset E, T.card ≤ t ∧ ∀ w ∈ F, ∃ e ∈ edges w, e ∈ T) :
    ∃ T : Finset E, T.card ≤ t ∧ ∀ w, ∃ e ∈ edges w, e ∈ T := by
  by_contra h
  obtain ⟨F, -, hc, ha⟩ := finite_obstruction_aux edges L hL t Set.univ (by simpa using h)
  apply ha (good F (hc.trans ?_))
  exact (Nat.pow_le_pow_right (by omega : 0 < L+1) (by omega))

theorem slow_budget (B : ℕ → ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ r n, n ≤ B r → f n ≤ r / d := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ k + B k := ⟨n, Nat.le_add_right ..⟩
  let q (n : ℕ) := Nat.find (ex n)
  have hq (n) : n ≤ q n + B (q n) := Nat.find_spec (ex n)
  refine ⟨fun n => q n / d, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro b
    let T := (Finset.range (b * d)).sup (fun k => k + B k)
    filter_upwards [eventually_ge_atTop (T + 1)] with n hn
    apply (Nat.le_div_iff_mul_le hd).2
    by_contra! hsmall
    have hmem : q n ∈ Finset.range (b * d) := Finset.mem_range.2 hsmall
    have hle : q n + B (q n) ≤ T := Finset.le_sup (f := fun k => k + B k) hmem
    have := hq n
    omega
  · intro r n hn
    have h : q n ≤ r := Nat.find_min' (ex n) (show n ≤ r + B r by omega)
    exact Nat.div_le_div_right h

variable {V : Type*}

theorem subgraph_edgeSet_bound {G : SimpleGraph V} (A : G.Subgraph)
    (h : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard + 1).choose 2 := by
  classical
  have hincl : A.edgeSet ⊆ (h.toFinset.sym2 : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_sym2_iff.mpr (fun x hx => h.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hx))
  refine ⟨h.toFinset.sym2.finite_toSet.subset hincl, ?_⟩
  calc
    A.edgeSet.ncard ≤ (h.toFinset.sym2 : Set (Sym2 V)).ncard := Set.ncard_le_ncard hincl h.toFinset.sym2.finite_toSet
    _ = h.toFinset.sym2.card := Set.ncard_coe_finset _
    _ = _ := by rw [Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ h]

theorem local_walk_hit {G : SimpleGraph V} {S : Set V} {E : Set (Sym2 V)}
    (h : ((G.deleteEdges E).induce S).IsBipartite) {v : V} (p : G.Walk v v)
    (hs : ∀ x ∈ p.support, x ∈ S) (ho : Odd p.length) : ∃ e ∈ p.edges, e ∈ E := by
  classical
  by_contra! he
  let q := p.toDeleteEdges E he
  have hqs : ∀ x ∈ q.support, x ∈ S := by
    simpa only [q, SimpleGraph.Walk.toDeleteEdges, SimpleGraph.Walk.support_transfer] using hs
  have hlen : (q.induce S hqs).length = p.length := by
    calc
      _ = ((q.induce S hqs).map (SimpleGraph.Embedding.induce S).toHom).length := by
        simp only [SimpleGraph.Walk.length_map]
      _ = q.length := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_induce (s := S) q hqs)
      _ = _ := by simp [q, SimpleGraph.Walk.toDeleteEdges]
  have hev := two_colorable_iff_forall_loop_even.mp h _ (q.induce S hqs)
  exact (Nat.not_odd_iff_even.mpr (hlen ▸ hev)) ho

structure ShortOddLoop (G : SimpleGraph V) (L : ℕ) where
  v : V
  p : G.Walk v v
  hlen : p.length ≤ L
  hodd : Odd p.length

variable {G : SimpleGraph V} {L t : ℕ}

namespace ShortOddLoop

noncomputable def edges (w : ShortOddLoop G L) : Finset (Sym2 V) := by
  classical
  exact w.p.edges.toFinset

@[simp] theorem mem_edges {w : ShortOddLoop G L} {e : Sym2 V} :
    e ∈ w.edges ↔ e ∈ w.p.edges := by
  classical
  simp [edges]

theorem card_edges_le (w : ShortOddLoop G L) : w.edges.card ≤ L := by
  classical
  calc
    w.edges.card ≤ w.p.edges.length := w.p.edges.toFinset_card_le
    _ = w.p.length := w.p.length_edges
    _ ≤ L := w.hlen

end ShortOddLoop

theorem shortOddFamily_local {f : ℕ → ℕ}
    (hloc : ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
      ∀ v (p : G.Walk v v), (∀ x ∈ p.support, x ∈ S) → Odd p.length →
        ∃ e ∈ p.edges, e ∈ D)
    (hf : ∀ n, n ≤ (L + 1) ^ (t + 2) → f n ≤ t)
    (F : Finset (ShortOddLoop G L)) (hF : F.card ≤ (L + 1) ^ (t + 1)) :
    ∃ D : Finset (Sym2 V), D.card ≤ t ∧ ∀ w ∈ F, ∃ e ∈ ShortOddLoop.edges w, e ∈ D := by
  classical
  let support := fun (w : ShortOddLoop G L) ↦ w.p.support.toFinset
  let S := F.biUnion support
  have hs : S.card ≤ (L + 1) ^ (t + 2) := calc
    S.card ≤ F.card * (L + 1) := Finset.card_biUnion_le_card_mul F support (L + 1) fun w _ ↦ by
      apply (w.p.support.toFinset_card_le).trans
      rw [w.p.length_support]
      exact Nat.add_le_add_right w.hlen 1
    _ ≤ (L + 1) ^ (t + 1) * (L + 1) := Nat.mul_le_mul_right _ hF
    _ = _ := (pow_succ _ _).symm
  obtain ⟨D, hD, hhit⟩ := hloc S
  refine ⟨D, hD.trans (hf _ hs), ?_⟩
  intro w hw
  obtain ⟨e, he, heD⟩ := hhit w.v w.p (fun x hx ↦
    Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hx⟩) w.hodd
  exact ⟨e, ShortOddLoop.mem_edges.mpr he, heD⟩

end Erdos74
