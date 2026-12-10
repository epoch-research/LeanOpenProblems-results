import Submission.GraphTools

/-!
# The multiscale five-coloring construction

The radius lemma is an explicit hypothesis.  All neighborhoods in the band
construction itself are measured in the original graph.
-/

open SimpleGraph

namespace Erdos74Proof

universe u
variable {V : Type u}

private theorem ms_endpoints_left {D : Finset (Sym2 V)} {v w : V}
    (he : s(v, w) ∈ D) : v ∈ endpoints D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩

private theorem ms_endpoints_right {D : Finset (Sym2 V)} {v w : V}
    (he : s(v, w) ∈ D) : w ∈ endpoints D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩

private theorem ms_card_endpoints (D : Finset (Sym2 V)) :
    (endpoints D).card ≤ 2 * D.card := by
  classical
  calc
    (endpoints D).card ≤ ∑ e ∈ D, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 2 := by
      apply Finset.sum_le_sum
      intro e he
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = 2 * D.card := by simp [Nat.mul_comm]

private theorem ms_nbhd_mono (G : SimpleGraph V) {Z T : Finset V} {r s : ℕ}
    (hZT : Z ⊆ T) (hrs : r ≤ s) : nbhd G Z r ⊆ nbhd G T s := by
  rintro v ⟨z, hz, p, hp⟩
  exact ⟨z, hZT hz, p, hp.trans hrs⟩

private theorem ms_mem_nbhd (G : SimpleGraph V) {Z : Finset V} {v : V}
    (hv : v ∈ Z) (r : ℕ) : v ∈ nbhd G Z r :=
  ⟨v, hv, .nil, Nat.zero_le _⟩

private theorem ms_nbhd_step {G : SimpleGraph V} {Z : Finset V} {r : ℕ} {v w : V}
    (hv : v ∈ nbhd G Z r) (hvw : G.Adj v w) : w ∈ nbhd G Z (r + 1) := by
  obtain ⟨z, hz, p, hp⟩ := hv
  exact ⟨z, hz, p.concat hvw, by simpa using Nat.add_le_add_right hp 1⟩

/-- When every deleted-edge endpoint is a root, deleting edges does not
increase distance to the root set. -/
private theorem ms_nbhd_deleteEdges (G : SimpleGraph V) (D : Finset (Sym2 V))
    (Z : Finset V) (hDZ : endpoints D ⊆ Z) (r : ℕ) :
    nbhd G Z r ⊆ nbhd (G.deleteEdges (D : Set (Sym2 V))) Z r := by
  classical
  have hwalk {a b : V} (p : G.Walk a b) : a ∈ Z →
      ∃ z ∈ Z, ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk z b,
        q.length ≤ p.length := by
    induction p using SimpleGraph.Walk.concatRec with
    | Hnil =>
        intro ha
        exact ⟨_, ha, .nil, le_rfl⟩
    | @Hconcat a b c p hbc ih =>
        intro ha
        by_cases he : s(b, c) ∈ D
        · exact ⟨c, hDZ (ms_endpoints_right he), .nil, Nat.zero_le _⟩
        · obtain ⟨z, hz, q, hq⟩ := ih ha
          exact ⟨z, hz, q.concat (SimpleGraph.deleteEdges_adj.mpr ⟨hbc, he⟩),
            by simpa using Nat.add_le_add_right hq 1⟩
  rintro v ⟨z, hz, p, hp⟩
  obtain ⟨z', hz', q, hq⟩ := hwalk p hz
  exact ⟨z', hz', q, hq.trans hp⟩

private theorem ms_radiusBound_mono {q Q r : ℕ} (hq : q ≤ Q) :
    radiusBound q r ≤ radiusBound Q r := by
  unfold radiusBound
  exact Nat.add_le_add hq
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq))

private theorem ms_scale_lower (j : ℕ) : 2 * (j + 1) ≤ scale j := by
  unfold scale
  omega

/-- A bipartite set containing the endpoints of the remaining bad edges
supplies one independent class whose removal makes a band bipartite. -/
private theorem ms_split_band (G : SimpleGraph V) (D : Finset (Sym2 V))
    (S W : Set V) (hW : (onSet G W).IsBipartite)
    (hD : (onSet (G.deleteEdges (D : Set (Sym2 V))) S).IsBipartite)
    (hcover : ∀ v w, v ∈ S → w ∈ S → s(v, w) ∈ D → v ∈ W ∧ w ∈ W) :
    ∃ X : Set V, X ⊆ S ∩ W ∧
      (∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w) ∧
      (onSet G (S \ X)).IsBipartite := by
  classical
  let c : (onSet G W).Coloring (Fin 2) := Classical.choice hW
  let X : Set V := {v | v ∈ S ∧ v ∈ W ∧ c v = 0}
  refine ⟨X, fun v hv => ⟨hv.1, hv.2.1⟩, ?_, ?_⟩
  · intro v hv w hw hadj
    exact c.valid ⟨hadj, hv.2.1, hw.2.1⟩ (hv.2.2.trans hw.2.2.symm)
  · apply SimpleGraph.Colorable.mono_left (G' := onSet (G.deleteEdges (D : Set (Sym2 V))) S) ?_ hD
    intro v w hadj
    refine ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hadj.1, ?_⟩, hadj.2.1.1, hadj.2.2.1⟩
    intro he
    obtain ⟨hvW, hwW⟩ := hcover v w hadj.2.1.1 hadj.2.2.1 he
    have hv0 : (c v).val ≠ 0 := by
      intro h0
      exact hadj.2.1.2 ⟨hadj.2.1.1, hvW, Fin.ext h0⟩
    have hw0 : (c w).val ≠ 0 := by
      intro h0
      exact hadj.2.2.2 ⟨hadj.2.2.1, hwW, Fin.ext h0⟩
    apply c.valid ⟨hadj.1, hvW, hwW⟩
    apply Fin.ext
    have hvlt := (c v).isLt
    have hwlt := (c w).isLt
    omega

/-- Adjacent levels use opposite two-color palettes; the independent set
uses the remaining color. -/
private theorem ms_color_levels (G : SimpleGraph V) (level : V → ℕ) (X : Set V)
    (hX : ∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w)
    (hlevel : ∀ {v w}, G.Adj v w → level v ≤ level w + 1)
    (hbi : ∀ j, (onSet G {v | level v = j ∧ v ∉ X}).IsBipartite) :
    G.Colorable 5 := by
  classical
  let c (j : ℕ) : (onSet G {v | level v = j ∧ v ∉ X}).Coloring (Fin 2) :=
    Classical.choice (hbi j)
  let f (v : V) : Fin 5 :=
    if v ∈ X then ⟨4, by omega⟩
    else ⟨2 * (level v % 2) + (c (level v) v).val, by
      have := Nat.mod_lt (level v) (by decide : 0 < 2)
      have := (c (level v) v).isLt
      omega⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro v w hadj heq
  have he := congrArg Fin.val heq
  by_cases hv : v ∈ X <;> by_cases hw : w ∈ X
  · exact hX v hv w hw hadj
  · have := Nat.mod_lt (level w) (by decide : 0 < 2)
    have := (c (level w) w).isLt
    simp only [f, if_pos hv, if_neg hw] at he
    omega
  · have := Nat.mod_lt (level v) (by decide : 0 < 2)
    have := (c (level v) v).isLt
    simp only [f, if_neg hv, if_pos hw] at he
    omega
  · simp only [f, if_neg hv, if_neg hw] at he
    have hvlt := (c (level v) v).isLt
    have hwlt := (c (level w) w).isLt
    have hp : level v % 2 = level w % 2 := by omega
    have hvw := hlevel hadj
    have hwv := hlevel hadj.symm
    have hl : level v = level w := by omega
    apply (c (level w)).valid ⟨hadj, ⟨hl, hv⟩, ⟨rfl, hw⟩⟩
    apply Fin.ext
    rw [hl] at he
    omega

/-- An abstract band-coloring lemma, with a final bipartite residual band. -/
private theorem ms_color_bands (G : SimpleGraph V) (A : ℕ → Set V) (M : ℕ)
    (hzero : A 0 = ∅) (hmono : Monotone A)
    (hstep : ∀ j v w, v ∈ A j → G.Adj v w → w ∈ A (j + 1))
    (hband : ∀ j, j < M → ∃ X : Set V,
      X ⊆ A (j + 1) \ A j ∧
      (∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w) ∧
      (∀ v ∈ X, ∀ w, G.Adj v w → w ∈ A (j + 1)) ∧
      (onSet G ((A (j + 1) \ A j) \ X)).IsBipartite)
    (hout : (onSet G (A M)ᶜ).IsBipartite) : G.Colorable 5 := by
  classical
  have hex (v : V) : ∃ j, v ∈ A (j + 1) ∨ j = M := ⟨M, Or.inr rfl⟩
  let level (v : V) : ℕ := Nat.find (hex v)
  have hbound (v : V) : level v ≤ M := Nat.find_min' (hex v) (Or.inr rfl)
  have hfirst (v : V) (j : ℕ) (hv : v ∈ A (j + 1)) : level v ≤ j :=
    Nat.find_min' (hex v) (Or.inl hv)
  have hnot (v : V) : v ∉ A (level v) := by
    intro hv
    by_cases h0 : level v = 0
    · simp [h0, hzero] at hv
    · have he : level v - 1 + 1 = level v := by omega
      have := hfirst v (level v - 1) (by rwa [he])
      omega
  have hmem (v : V) (hv : level v < M) : v ∈ A (level v + 1) := by
    have hs := Nat.find_spec (hex v)
    change v ∈ A (level v + 1) ∨ level v = M at hs
    exact hs.resolve_right (by omega)
  have hlevel {v w : V} (hadj : G.Adj v w) : level v ≤ level w + 1 := by
    by_cases hw : level w < M
    · exact hfirst v (level w + 1) (hstep (level w + 1) w v (hmem w hw) hadj.symm)
    · have := hbound v
      have := hbound w
      omega
  let T (j : ℕ) : Set V := if j < M then A (j + 1) \ A j else (A M)ᶜ
  have hT (v : V) : v ∈ T (level v) := by
    by_cases hv : level v < M
    · simpa only [T, if_pos hv, Set.mem_sdiff] using And.intro (hmem v hv) (hnot v)
    · have he : level v = M := by have := hbound v; omega
      simpa [T, hv, ← he] using hnot v
  have hpieces (j : ℕ) : ∃ X : Set V,
      X ⊆ T j ∧ (∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w) ∧
      (∀ v ∈ X, ∀ w, G.Adj v w → w ∈ A (j + 1)) ∧
      (onSet G (T j \ X)).IsBipartite := by
    by_cases hj : j < M
    · simpa only [T, if_pos hj] using hband j hj
    · refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simpa only [T, if_neg hj, Set.sdiff_empty] using hout
  choose X _hXsub hXind hXnear hXbi using hpieces
  let Y : Set V := {v | v ∈ X (level v)}
  apply ms_color_levels G level Y
  · intro v hv w hw hadj
    rcases lt_trichotomy (level v) (level w) with hlt | he | hgt
    · exact hnot w (hmono (by omega : level v + 1 ≤ level w)
        (hXnear (level v) v hv w hadj))
    · exact hXind (level w) v (by simpa only [Y, Set.mem_ofPred_eq, he] using hv) w hw hadj
    · exact hnot v (hmono (by omega : level w + 1 ≤ level v)
        (hXnear (level w) w hw v hadj.symm))
  · exact fun hadj => hlevel hadj
  · intro j
    apply SimpleGraph.Colorable.mono_left (G' := onSet G (T j \ X j)) ?_ (hXbi j)
    intro v w hadj
    refine ⟨hadj.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa only [hadj.2.1.1] using hT v
    · simpa only [Y, Set.mem_ofPred_eq, hadj.2.1.1] using hadj.2.1.2
    · simpa only [hadj.2.2.1] using hT w
    · simpa only [Y, Set.mem_ofPred_eq, hadj.2.2.1] using hadj.2.2.2

/-- Cumulative roots: including index zero makes the formula uniform. -/
private noncomputable def ms_roots (D : ℕ → Finset (Sym2 V)) (j : ℕ) : Finset V := by
  classical
  exact (Finset.range (j + 1)).biUnion fun i => endpoints (D i)

private theorem ms_roots_contains (D : ℕ → Finset (Sym2 V)) (j : ℕ) :
    endpoints (D j) ⊆ ms_roots D j := by
  classical
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hv⟩

private theorem ms_roots_mono (D : ℕ → Finset (Sym2 V)) : Monotone (ms_roots D) := by
  classical
  intro i j hij v hv
  obtain ⟨k, hk, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨k,
    Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hij 1)), hv⟩

private theorem ms_roots_card (D : ℕ → Finset (Sym2 V))
    (hcard : ∀ j, (D j).card ≤ j) (j : ℕ) :
    (ms_roots D j).card ≤ 2 * j * (j + 1) := by
  classical
  calc
    (ms_roots D j).card ≤ ∑ i ∈ Finset.range (j + 1), (endpoints (D i)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (j + 1), 2 * j := by
      apply Finset.sum_le_sum
      intro i hi
      apply (ms_card_endpoints (D i)).trans
      exact Nat.mul_le_mul_left 2 ((hcard i).trans (by simpa using Finset.mem_range.mp hi))
    _ = 2 * j * (j + 1) := by simp [Nat.mul_comm]

/-- Produce the independent exceptional class of a single band.  The
previous deletion controls its small endpoint set, while the next deletion
controls the whole band. -/
private theorem ms_construct_band (G : SimpleGraph V) (D E : Finset (Sym2 V))
    (A B : Set V) (j : ℕ)
    (hlocal : LocallyBipartite (G.deleteEdges (D : Set (Sym2 V))) (scale j))
    (hcard : E.card ≤ j + 1) (hprev : (endpoints D : Set V) ⊆ A)
    (hnear : ∀ v ∈ endpoints E, ∀ w, G.Adj v w → w ∈ B)
    (hB : (onSet (G.deleteEdges (E : Set (Sym2 V))) B).IsBipartite) :
    ∃ X : Set V, X ⊆ B \ A ∧
      (∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w) ∧
      (∀ v ∈ X, ∀ w, G.Adj v w → w ∈ B) ∧
      (onSet G ((B \ A) \ X)).IsBipartite := by
  classical
  let W : Finset V := (endpoints E).filter fun v => v ∈ B \ A
  have hWcard : W.card ≤ scale j := by
    calc
      W.card ≤ (endpoints E).card := Finset.card_filter_le _ _
      _ ≤ 2 * E.card := ms_card_endpoints E
      _ ≤ 2 * (j + 1) := Nat.mul_le_mul_left 2 hcard
      _ ≤ scale j := ms_scale_lower j
  have hW : (onSet G (W : Set V)).IsBipartite := by
    apply SimpleGraph.Colorable.mono_left
      (G' := onSet (G.deleteEdges (D : Set (Sym2 V))) (W : Set V)) ?_ (hlocal W hWcard)
    intro v w hadj
    refine ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hadj.1, ?_⟩, hadj.2.1, hadj.2.2⟩
    intro he
    exact (Finset.mem_filter.mp hadj.2.1).2.2 (hprev (ms_endpoints_left he))
  have hband : (onSet (G.deleteEdges (E : Set (Sym2 V))) (B \ A)).IsBipartite := by
    apply SimpleGraph.Colorable.mono_left ?_ hB
    intro v w hadj
    exact ⟨hadj.1, hadj.2.1.1, hadj.2.2.1⟩
  obtain ⟨X, hXsub, hXind, hXbi⟩ := ms_split_band G E (B \ A) (W : Set V) hW hband
    (fun v w hv hw he => ⟨Finset.mem_filter.mpr ⟨ms_endpoints_left he, hv⟩,
      Finset.mem_filter.mpr ⟨ms_endpoints_right he, hw⟩⟩)
  refine ⟨X, fun v hv => (hXsub hv).1, hXind, ?_, hXbi⟩
  intro v hv w hadj
  exact hnear v (Finset.mem_filter.mp (hXsub hv).2).1 w hadj

/-- The multiscale deletion hypothesis gives a five-coloring.  The radius
statement is passed explicitly, so this theorem is independent of its proof. -/
theorem five_colorable [Fintype V] (G : SimpleGraph V)
    (hradius : ∀ D : Finset (Sym2 V), ∀ Z : Finset V, ∀ r : ℕ,
      endpoints D ⊆ Z →
      LocallyBipartite (G.deleteEdges (D : Set (Sym2 V))) (radiusBound Z.card r) →
      (onSet (G.deleteEdges (D : Set (Sym2 V)))
        (nbhd (G.deleteEdges (D : Set (Sym2 V))) Z r)).IsBipartite)
    (h : ∀ j : ℕ, SmallDeletion G (scale j) j) : G.Colorable 5 := by
  classical
  choose D hcard hlocal using h
  let Z : ℕ → Finset V := ms_roots D
  let A (j : ℕ) : Set V := nbhd G (Z j) j
  let M : ℕ := Fintype.card V + 1
  have hZcard (j : ℕ) : (Z j).card ≤ 2 * j * (j + 1) := ms_roots_card D hcard j
  have hZzero : Z 0 = ∅ := by
    apply Finset.card_eq_zero.mp
    have := hZcard 0
    omega
  have hzero : A 0 = ∅ := by
    ext v
    simp [A, hZzero, nbhd]
  have hmono : Monotone A := by
    intro i j hij
    exact ms_nbhd_mono G (ms_roots_mono D hij) hij
  have hstep (j : ℕ) (v w : V) (hv : v ∈ A j) (hadj : G.Adj v w) :
      w ∈ A (j + 1) :=
    ms_nbhd_mono G (ms_roots_mono D (Nat.le_succ j)) le_rfl (ms_nbhd_step hv hadj)
  have hroot (j : ℕ) : (endpoints (D j) : Set V) ⊆ A j := by
    intro v hv
    exact ms_mem_nbhd G (ms_roots_contains D j hv) j
  have hscale (j : ℕ) : radiusBound (Z j).card j ≤ scale j := by
    apply (ms_radiusBound_mono (hZcard j)).trans
    unfold scale
    omega
  have hbi (j : ℕ) :
      (onSet (G.deleteEdges (D j : Set (Sym2 V))) (A j)).IsBipartite := by
    have hb := hradius (D j) (Z j) j (ms_roots_contains D j)
      (fun S hS => hlocal j S (hS.trans (hscale j)))
    apply SimpleGraph.Colorable.mono_left ?_ hb
    exact onSet_mono le_rfl (ms_nbhd_deleteEdges G (D j) (Z j) (ms_roots_contains D j) j)
  apply ms_color_bands G A M hzero hmono hstep
  · intro j _hj
    apply ms_construct_band G (D j) (D (j + 1)) (A j) (A (j + 1)) j
      (hlocal j) (hcard (j + 1)) (hroot j) ?_ (hbi (j + 1))
    intro v hv w hadj
    exact ms_nbhd_step (ms_mem_nbhd G (ms_roots_contains D (j + 1) hv) j) hadj
  · have hbig : (G.deleteEdges (D M : Set (Sym2 V))).IsBipartite := by
      have hc : (Finset.univ : Finset V).card ≤ scale M := by
        have := ms_scale_lower M
        simp only [Finset.card_univ]
        dsimp [M] at *
        omega
      simpa only [Finset.coe_univ, onSet_univ] using hlocal M Finset.univ hc
    apply SimpleGraph.Colorable.mono_left ?_ hbig
    intro v w hadj
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj.1, ?_⟩
    intro he
    exact hadj.2.1 (hroot M (ms_endpoints_left he))

end Erdos74Proof
