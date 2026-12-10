import Submission.Basic

/-!
# Short-path tools for bounded-radius compression

After deleting finitely many edges, each vertex reached by a short root walk
is still reached by a short walk from the root or a deleted-edge endpoint.
Retaining one failed edge and its two paths for each bit assignment to these
centers gives a bounded obstruction to bipartiteness.
-/

namespace Erdos74Proof
open SimpleGraph
universe u
variable {V : Type u}

namespace Compression

/-- A proper bit coloring alternates along a walk. -/
theorem walk_color {H : SimpleGraph V} {c : V → ℕ} (hc : IsBit c)
    {u v : V} (p : H.Walk u v)
    (hp : ∀ ⦃x y⦄, H.Adj x y → x ∈ p.support → y ∈ p.support → c x ≠ c y) :
    c v = (c u + p.length) % 2 := by
  induction p with
  | @nil u =>
      have := hc u
      simp only [Walk.length_nil, Nat.add_zero]
      omega
  | @cons u v w h p ih =>
      have huv : c u ≠ c v := hp h (by simp) (by simp)
      have hvw := ih (fun {x y} h hx hy => hp h (by simp [hx]) (by simp [hy]))
      have hu := hc u
      have hv := hc v
      simp only [Walk.length_cons]
      omega

/-- All endpoints of a finite edge set, together with a root. -/
noncomputable def centers (z : V) (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact insert z (D.biUnion Sym2.toFinset)

theorem mem_centers_root (z : V) (D : Finset (Sym2 V)) : z ∈ centers z D := by
  classical
  simp [centers]

theorem mem_centers_right (z : V) (D : Finset (Sym2 V)) {x y : V}
    (h : s(x,y) ∈ D) : y ∈ centers z D := by
  classical
  simp only [centers, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨s(x,y), h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)⟩

theorem card_centers (z : V) (D : Finset (Sym2 V)) :
    (centers z D).card ≤ 2 * D.card + 1 := by
  classical
  calc
    (centers z D).card ≤ (D.biUnion Sym2.toFinset).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ e ∈ D, e.toFinset.card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _e ∈ D, 2) + 1 := by
      gcongr with e he
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = 2 * D.card + 1 := by simp [Nat.mul_comm]

/-- A suffix after the last deleted edge is short and starts at a center. -/
theorem walk_to_center {H : SimpleGraph V} (D : Finset (Sym2 V))
    {z v : V} (p : H.Walk z v) :
    ∃ a ∈ centers z D, ∃ q : (H.deleteEdges (D : Set (Sym2 V))).Walk a v,
      q.length ≤ p.length := by
  classical
  induction p using Walk.concatRec with
  | @Hnil z =>
      exact ⟨z, mem_centers_root z D, Walk.nil, le_rfl⟩
  | @Hconcat z u v p h ih =>
      by_cases hd : s(u,v) ∈ D
      · exact ⟨v, mem_centers_right z D hd, Walk.nil, Nat.zero_le _⟩
      · obtain ⟨a, ha, q, hq⟩ := ih
        refine ⟨a, ha, q.concat (deleteEdges_adj.mpr ⟨h, hd⟩), ?_⟩
        simpa using Nat.add_le_add_right hq 1

/-- Deleting fewer than `tau` edges cannot give a proper bit coloring. -/
theorem deleted_not_colorable [Finite V] (H : SimpleGraph V) (D : Finset (Sym2 V))
    (hD : D.card < tau H) {c : V → ℕ} (hc : IsBit c) :
    ∃ x y, (H.deleteEdges (D : Set (Sym2 V))).Adj x y ∧ c x = c y := by
  classical
  by_contra! hn
  have hsub : badEdges H c ⊆ (D : Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
        obtain ⟨hxy, heq⟩ := mem_badEdges.mp he
        by_contra hd
        exact hn x y (deleteEdges_adj.mpr ⟨hxy, hd⟩) heq
  have hcost : cutCost H c ≤ D.card := by
    simpa [cutCost] using Set.ncard_le_ncard hsub D.finite_toSet
  have := tau_le_cutCost H hc
  omega

/-- Finitely many center assignments suffice to detect failure of bipartiteness.
For each assignment we retain the two short paths ending at one bad edge. -/
theorem obstruction_of_cover [Finite V] (H : SimpleGraph V) (S : Set V)
    (r : ℕ) (C : Finset V)
    (hs : ∀ ⦃x y⦄, H.Adj x y → x ∈ S ∧ y ∈ S)
    (hpaths : ∀ v : S, ∃ a ∈ C, ∃ p : H.Walk a v, p.length ≤ r)
    (hn : ∀ c : V → ℕ, IsBit c → ∃ x y, H.Adj x y ∧ c x = c y) :
    ∃ U : Finset V, U.card ≤ 2 ^ C.card * (2 * r + 2) ∧
      ∀ c : V → ℕ, IsBit c →
        ∃ x y, (restrict H (U : Set V)).Adj x y ∧ c x = c y := by
  classical
  choose a ha p hp using hpaths
  let extend (b : C → Fin 2) (v : V) : ℕ :=
    if hv : v ∈ S then
      ((b ⟨a ⟨v, hv⟩, ha ⟨v, hv⟩⟩).val + (p ⟨v, hv⟩).length) % 2
    else 0
  have hext (b : C → Fin 2) : IsBit (extend b) := by
    intro v
    dsimp [extend]
    split <;> omega
  choose x y hxy hbad using (fun b : C → Fin 2 => hn (extend b) (hext b))
  let X (b : C → Fin 2) : S := ⟨x b, (hs (hxy b)).1⟩
  let Y (b : C → Fin 2) : S := ⟨y b, (hs (hxy b)).2⟩
  let P (b : C → Fin 2) : Finset V :=
    (p (X b)).support.toFinset ∪ (p (Y b)).support.toFinset
  let U : Finset V := Finset.univ.biUnion P
  have hP (b : C → Fin 2) : P b ⊆ U := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩
  have hxU (b : C → Fin 2) : x b ∈ U :=
    hP b (Finset.mem_union_left _ (by simp [X]))
  have hyU (b : C → Fin 2) : y b ∈ U :=
    hP b (Finset.mem_union_right _ (by simp [Y]))
  refine ⟨U, ?_, ?_⟩
  · calc
      U.card ≤ ∑ b : C → Fin 2, (P b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : C → Fin 2, (2 * r + 2) := by
        apply Finset.sum_le_sum
        intro b hb
        calc
          (P b).card ≤ (p (X b)).support.toFinset.card +
              (p (Y b)).support.toFinset.card := Finset.card_union_le _ _
          _ ≤ (p (X b)).support.length + (p (Y b)).support.length :=
            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
          _ = (p (X b)).length + 1 + ((p (Y b)).length + 1) := by simp
          _ ≤ 2 * r + 2 := by have := hp (X b); have := hp (Y b); omega
      _ = 2 ^ C.card * (2 * r + 2) := by simp
  · intro c hc
    let b : C → Fin 2 := fun v => ⟨c v, Nat.lt_succ_of_le (hc v)⟩
    by_cases hproper : ∀ ⦃u v⦄, (restrict H (U : Set V)).Adj u v → c u ≠ c v
    · have hpx := walk_color hc (p (X b)) (by
        intro u v huv hu hv
        apply hproper
        exact ⟨huv, hP b (Finset.mem_union_left _ (by simpa using hu)),
          hP b (Finset.mem_union_left _ (by simpa using hv))⟩)
      have hpy := walk_color hc (p (Y b)) (by
        intro u v huv hu hv
        apply hproper
        exact ⟨huv, hP b (Finset.mem_union_right _ (by simpa using hu)),
          hP b (Finset.mem_union_right _ (by simpa using hv))⟩)
      have hx : extend b (x b) = c (x b) := by
        simpa only [extend, dif_pos (hs (hxy b)).1] using hpx.symm
      have hy : extend b (y b) = c (y b) := by
        simpa only [extend, dif_pos (hs (hxy b)).2] using hpy.symm
      exact False.elim (hproper ⟨hxy b, hxU b, hyU b⟩ (hx.symm.trans ((hbad b).trans hy)))
    · push Not at hproper
      exact hproper

/-- A deliberately generous bound for a local obstruction after at most `t` deletions. -/
def coverBound (r t : ℕ) : ℕ := 2 ^ (2 * t + 1) * (2 * r + 2)

/-- Bounded-radius graphs have bounded obstructions after fewer than `tau` deletions. -/
theorem radius_obstruction [Finite V] (G : SimpleGraph V) (S : Set V)
    (r : ℕ) (hr : HasRadius G S r) (D : Finset (Sym2 V))
    (hD : D.card < tau (restrict G S)) :
    ∃ U : Finset V, U.card ≤ coverBound r (tau (restrict G S)) ∧
      ∀ c : V → ℕ, IsBit c →
        ∃ x y, (restrict ((restrict G S).deleteEdges (D : Set (Sym2 V)))
          (U : Set V)).Adj x y ∧ c x = c y := by
  classical
  obtain ⟨z, hz, hr⟩ := hr
  have hpaths : ∀ v : S, ∃ a ∈ centers z D,
      ∃ p : ((restrict G S).deleteEdges (D : Set (Sym2 V))).Walk a v, p.length ≤ r := by
    intro v
    have hd := hr v v.property
    have htop : (restrict G S).edist z v ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hd (by simp))
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    have hlen : p.length ≤ r := by exact_mod_cast (hp ▸ hd)
    obtain ⟨a, ha, q, hq⟩ := walk_to_center D p
    exact ⟨a, ha, q, hq.trans hlen⟩
  obtain ⟨U, hU, hn⟩ := obstruction_of_cover
    ((restrict G S).deleteEdges (D : Set (Sym2 V))) S r (centers z D)
    (fun {x y} h => ((deleteEdges_adj.mp h).1).2) hpaths
    (fun _ hc => deleted_not_colorable (restrict G S) D hD hc)
  refine ⟨U, hU.trans ?_, hn⟩
  dsimp [coverBound]
  gcongr
  · norm_num
  · exact (card_centers z D).trans (by omega)

end Compression
end Erdos74Proof
