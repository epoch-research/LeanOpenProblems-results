import Submission.Geometry

/-! # Coloring using strata around the short odd walk blockers -/

open SimpleGraph

namespace E74

universe u

variable {V : Type u}

private def Near (G : SimpleGraph V) (C : Finset V) (r : ℕ) : Set V :=
  {x | ∃ c ∈ C, ∃ w : G.Walk c x, w.length ≤ r}

private theorem near_self {G : SimpleGraph V} {C : Finset V} {x : V} {r : ℕ}
    (h : x ∈ C) : x ∈ Near G C r :=
  ⟨x, h, .nil, Nat.zero_le _⟩

private theorem near_step {G : SimpleGraph V} {C C' : Finset V} {x y : V} {r : ℕ}
    (h : x ∈ Near G C r) (h' : C ⊆ C') (hxy : G.Adj x y) : y ∈ Near G C' (r + 1) := by
  obtain ⟨c, hc, w, hw⟩ := h
  exact ⟨c, h' hc, w.concat hxy, by simpa using Nat.succ_le_succ hw⟩

/-- Deletion of edges whose endpoints are centers cannot increase the distance to the set
of centers.  Follow the original walk from its last visit to a deleted edge. -/
private theorem near_delete {G : SimpleGraph V} {C : Finset V} {E : Finset (Sym2 V)}
    (he : ∀ a b, s(a, b) ∈ E → b ∈ C) {r : ℕ} {x : V} (hx : x ∈ Near G C r) :
    x ∈ Near (G.deleteEdges (E : Set (Sym2 V))) C r := by
  obtain ⟨a, ha, w, hw⟩ := hx
  suffices aux : ∀ {a x : V} (w : G.Walk a x), a ∈ C →
      x ∈ Near (G.deleteEdges (E : Set (Sym2 V))) C w.length by
    obtain ⟨b, hb, v, hv⟩ := aux w ha
    exact ⟨b, hb, v, hv.trans hw⟩
  intro a x w
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => exact fun ha => near_self ha
  | @Hconcat a z x w hzx ih =>
    intro ha
    by_cases hz : s(z, x) ∈ E
    · exact near_self (he z x hz)
    · rw [Walk.length_concat]
      exact near_step (ih ha) (fun _ h => h) (deleteEdges_adj.mpr ⟨hzx, hz⟩)

/-- All endpoints of blockers up to and including time `i`. -/
private noncomputable def centers (D : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (Finset.range (i + 1)).biUnion (fun j => (D j).biUnion Sym2.toFinset)

private lemma centers_mono (D : ℕ → Finset (Sym2 V)) {i j : ℕ} (h : i ≤ j) :
    centers D i ⊆ centers D j := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ h))

private lemma mem_centers {D : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V}
    (h : s(x,y) ∈ D i) : x ∈ centers D i := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _),
    Finset.mem_biUnion.mpr ⟨s(x,y), h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩⟩

private lemma card_centers (D : ℕ → Finset (Sym2 V)) (hD : ∀ i, (D i).card ≤ i) (i : ℕ) :
    (centers D i).card ≤ (i+1)*(2*i) := by
  classical
  unfold centers
  grw [Finset.card_biUnion_le_card_mul _ _ (2*i) ?_, Finset.card_range]
  intro j hj
  grw [Finset.card_biUnion_le_card_mul _ _ 2 ?_, hD, ← Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  · omega
  · intro e _
    rw [Sym2.card_toFinset]
    split <;> decide

/-- A nested sequence whose layers are bipartite and not skipped by edges can be colored
with alternating pairs of colors.  Vertices reached by no layer form a separate component
union. -/
private lemma layer_gluing (G : SimpleGraph V) (T : ℕ → Set V) (h0 : T 0 = ∅)
    (hstep : ∀ {i x y}, x ∈ T i → G.Adj x y → y ∈ T (i+1))
    (hshell : ∀ i, ∃ c : V → Fin 2, ∀ {x y},
      x ∈ T (i+1) → x ∉ T i → y ∈ T (i+1) → y ∉ T i → G.Adj x y → c x ≠ c y)
    (htail : (G.induce {x | ¬∃ i, x ∈ T (i+1)}).Colorable 2) : G.Colorable 4 := by
  classical
  choose c hc using hshell
  obtain ⟨ctail⟩ := htail
  let Hit (x : V) := ∃ i, x ∈ T (i+1)
  have injumping {x : V} (h : Hit x) : x ∉ T (Nat.find h) := by
    cases hn : Nat.find h with
    | zero => rw [h0]; simp
    | succ n =>
      apply Nat.find_min h
      omega
  have atlevel {x : V} (h : Hit x) : x ∈ T (Nat.find h + 1) := Nat.find_spec h
  have adjHit {x y : V} (h : Hit x) (hxy : G.Adj x y) : Hit y :=
    ⟨Nat.find h + 1, hstep (atlevel h) hxy⟩
  have level_bound {x y : V} (hx : Hit x) (hy : Hit y) (hxy : G.Adj x y) :
      Nat.find hy ≤ Nat.find hx + 1 := Nat.find_min' hy (hstep (atlevel hx) hxy)
  let col (x : V) : Fin 2 × Fin 2 :=
    if hx : Hit x then
      (Fin.ofNat 2 (Nat.find hx), c (Nat.find hx) x)
    else (0, ctail ⟨x, hx⟩)
  refine ⟨Coloring.mk (G := G) (fun x => finProdFinEquiv (col x)) ?_⟩
  intro x y hxy heq
  have he : col x = col y := finProdFinEquiv.injective heq
  by_cases hx : Hit x
  · have hy := adjHit hx hxy
    simp only [col, dif_pos hx, dif_pos hy, Prod.mk.injEq] at he
    have hm := congrArg Fin.val he.1
    simp only [Fin.ofNat, Fin.val_mk] at hm
    have h1 := level_bound hx hy hxy
    have h2 := level_bound hy hx hxy.symm
    have hsame : Nat.find hx = Nat.find hy := by omega
    rw [← hsame] at he
    apply hc (Nat.find hx) (atlevel hx) (injumping hx) _ _ hxy he.2
    · simpa only [hsame] using atlevel hy
    · simpa only [hsame] using injumping hy
  · have hy : ¬ Hit y := fun h => hx (adjHit h hxy.symm)
    simp only [col, dif_neg hx, dif_neg hy, Prod.mk.injEq, true_and] at he
    exact ctail.valid (show (G.induce {x | ¬∃ i, x ∈ T (i+1)}).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy) he

/-- Sparse blockers for successively larger odd walks force four-colorability. -/
theorem colorable_of_blockers (G : SimpleGraph V)
    (hh : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧
      ∀ a (w : (G.deleteEdges (D : Set (Sym2 V))).Walk a a),
        w.length ≤ 100*(i+2)^5 → Even w.length) : G.Colorable 4 := by
  classical
  choose D hcard hev using hh
  let X := centers D
  let T (i : ℕ) := Near G (X i) i
  have h0 : T 0 = ∅ := by
    have hcent : X 0 = ∅ := Finset.card_eq_zero.mp (by simpa [X] using card_centers D hcard 0)
    simp [T, Near, hcent]
  apply layer_gluing G T h0 (fun {i x y} hx hxy => near_step hx (centers_mono D (by omega)) hxy)
  · intro i
    let H := G.deleteEdges (D i : Set (Sym2 V))
    have hbound : (2*(i+1)+1)*(2*(X (i+1)).card+1) ≤ 100*(i+2)^5 := by
      have hX := card_centers D hcard (i+1)
      change (2*(i+1)+1)*(2*(centers D (i+1)).card+1) ≤ _
      grw [hX]
      nlinarith [Nat.zero_le (i^2), Nat.zero_le (i^3), Nat.zero_le (i^4), Nat.zero_le (i^5)]
    obtain ⟨c, hc⟩ := color_ballUnion H (X (i+1)) (i+1) _ (hev i) hbound
    use c
    intro x y hx hx' hy _ hxy
    have hhxy : H.Adj x y := by
      apply deleteEdges_adj.mpr
      refine ⟨hxy, fun he => hx' ?_⟩
      exact near_self (mem_centers he)
    have hends : ∀ a b, s(a,b) ∈ D i → b ∈ X (i+1) := by
      intro a b hab
      apply centers_mono D (Nat.le_succ i)
      rw [Sym2.eq_swap] at hab
      exact mem_centers hab
    exact hc hhxy (near_delete hends hx) (near_delete hends hy)
  · let U : Set V := {x | ¬ ∃ i, x ∈ T (i+1)}
    apply two_colorable_iff_forall_loop_even.mpr
    intro u w
    let i := w.length
    let H := G.deleteEdges (D i : Set (Sym2 V))
    let phi : G.induce U →g H :=
      { toFun := Subtype.val
        map_rel' := by
          intro x y hxy
          apply deleteEdges_adj.mpr
          refine ⟨hxy, fun he => x.property ?_⟩
          exact ⟨i, near_self (centers_mono D (Nat.le_succ i) (mem_centers he))⟩ }
    have hlen : i ≤ 100*(i+2)^5 := by
      nlinarith [Nat.zero_le (i^2), Nat.zero_le (i^3), Nat.zero_le (i^4), Nat.zero_le (i^5)]
    simpa using hev i _ (w.map phi) (by simpa [i] using hlen)

end E74
