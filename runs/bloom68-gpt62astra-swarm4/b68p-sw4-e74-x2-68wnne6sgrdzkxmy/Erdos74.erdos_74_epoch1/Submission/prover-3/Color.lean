import Submission.Geom

/-! A multiscale coloring: centers of short oddness at growing scales define layers.
Every layer is bipartite, and only consecutive layers can be adjacent. -/
namespace E74Color

open SimpleGraph E74Geom

variable {V : Type*}

/-- Combine bicolorings of the layers of a graph. Vertices that belong to some `X i` are
classified by the *first* such `i`. The hypotheses say that edges change this level by at
most one, that each layer is bipartite, and that the unclassified part is bipartite as well.
The two parities of the levels can use disjoint pairs of colors. -/
private theorem coloring_of_layers (G : SimpleGraph V) (X : ℕ → V → Prop)
    (hstep : ∀ i {x y}, X i x → G.Adj x y → X (i+1) y)
    (hlayers : ∀ i, ∃ c : V → Fin 2, ∀ {x y}, X i x → (∀ j < i, ¬ X j x) →
      X i y → (∀ j < i, ¬ X j y) → G.Adj x y → c x ≠ c y)
    (hout : (G.induce {x | ¬ ∃ i, X i x}).Colorable 2) : G.Colorable 4 := by
  classical
  choose c hc using hlayers
  obtain ⟨d⟩ := hout
  let par (i : ℕ) : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  let col (x : V) : Fin 2 × Fin 2 := if hx : ∃ i, X i x then
      (par (Nat.find hx), c (Nat.find hx) x) else (0, d ⟨x, hx⟩)
  have valid {x y} (hxy : G.Adj x y) : col x ≠ col y := by
    by_cases hx : ∃ i, X i x
    · have hy : ∃ j, X j y := ⟨Nat.find hx + 1, hstep _ (Nat.find_spec hx) hxy⟩
      intro hEq
      simp only [col, dif_pos hx, dif_pos hy, Prod.mk.injEq] at hEq
      have h1 := Nat.find_min' hy (hstep _ (Nat.find_spec hx) hxy)
      have h2 := Nat.find_min' hx (hstep _ (Nat.find_spec hy) hxy.symm)
      have hpar : Nat.find hx % 2 = Nat.find hy % 2 := congrArg Fin.val hEq.1
      have hlevel : Nat.find hx = Nat.find hy := by omega
      apply (hc (Nat.find hx) (Nat.find_spec hx) (fun _ hlt => Nat.find_min hx hlt)
        (hlevel ▸ Nat.find_spec hy) (fun j hj => Nat.find_min hy (hlevel ▸ hj)) hxy)
      simpa only [hlevel] using hEq.2
    · have hy : ¬ ∃ j, X j y := fun ⟨j, hj⟩ => hx ⟨j + 1, hstep j hj hxy.symm⟩
      simp only [col, dif_neg hx, dif_neg hy, ne_eq, Prod.mk.injEq, true_and]
      exact d.valid (show (G.induce {x | ¬ ∃ i, X i x}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  let C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk col fun h ↦ valid h
  simpa using C.colorable

/-- If a graph has a sequence of linearly sized deletion sets removing every short odd
closed walk at the associated polynomial length scales, the graph is four-colorable. -/
theorem four_colorable_of_hits (G : SimpleGraph V)
    (hhit : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i+1 ∧
      ∀ a (w : (G.deleteEdges (D : Set (Sym2 V))).Walk a a),
        w.length ≤ 1000*(i+2)^5 → Even w.length) : G.Colorable 4 := by
  classical
  choose D hcard hshort using hhit
  let ends (i : ℕ) := (D i).biUnion Sym2.toFinset
  let S (i : ℕ) := (Finset.range (i+1)).biUnion ends
  let X (i : ℕ) := Near G (S i) i
  have Smono {i j : ℕ} (hij : i ≤ j) : S i ⊆ S j :=
    Finset.biUnion_subset_biUnion_of_subset_left _ <| Finset.range_mono (by omega)
  have memS {i : ℕ} {a b : V} (h : s(a,b) ∈ D i) : b ∈ S i := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i, by simp, Finset.mem_biUnion.mpr ⟨_, h, ?_⟩⟩
    exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)
  have Ssize (i : ℕ) : (S i).card ≤ (i+1) * ((i+1)*2) := by
    suffices hs : (S i).card ≤ (Finset.range (i+1)).card * ((i+1)*2) by simpa using hs
    apply Finset.card_biUnion_le_card_mul
    intro j hj
    change ((D j).biUnion _).card ≤ _
    calc
      _ ≤ (D j).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e _ => by
        rw [Sym2.card_toFinset]; split <;> decide
      _ ≤ _ := Nat.mul_le_mul_right _ ((hcard j).trans (Finset.mem_range.mp hj))
  have hstep (i : ℕ) {x y : V} (hx : X i x) (hxy : G.Adj x y) : X (i+1) y :=
    (Near.adj hx hxy).mono (Smono (i := i) (Nat.le_succ i)) le_rfl
  have hbefore (i : ℕ) {x y : V} (hxy : G.Adj x y)
      (hy : ¬ X i y) : (G.deleteEdges (D i : Set (Sym2 V))).Adj x y :=
    deleteEdges_adj.mpr ⟨hxy, fun h => hy (near_self (memS h))⟩
  apply coloring_of_layers G X hstep
  · intro i
    cases i with
    | zero =>
      have hSz : Fintype.card (S 0) ≤ 2 := by simpa using Ssize 0
      let e : ↥(S 0) ↪ Fin 2 := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hSz)
      refine ⟨fun x => if hx : x ∈ S 0 then e ⟨x, hx⟩ else 0, ?_⟩
      intro x y hx _ hy _ hxy
      have mem0 {z} (hz : X 0 z) : z ∈ S 0 := by
        obtain ⟨s, hs, p, hp⟩ := hz
        exact p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp) ▸ hs
      simpa only [dif_pos (mem0 hx), dif_pos (mem0 hy), ne_eq, EmbeddingLike.apply_eq_iff_eq,
        Subtype.mk.injEq] using hxy.ne
    | succ i =>
      have hbad {a b} (ha : G.Adj a b) (hb : ¬(G.deleteEdges (D i)).Adj a b) : b ∈ S (i+1) := by
        apply Smono (i := i) (Nat.le_succ i)
        exact memS <| Classical.byContradiction fun hn => hb (deleteEdges_adj.mpr ⟨ha, hn⟩)
      have hbound : 2 * ((2*(i+1)+1)*(S (i+1)).card + (i+1)) + 1 ≤ 1000*(i+2)^5 := by
        calc
          _ ≤ 2 * ((2*(i+1)+1)*((i+1+1)*((i+1+1)*2)) + (i+1)) + 1 := by gcongr; exact Ssize (i+1)
          _ ≤ _ := by nlinarith only [Nat.zero_le i, Nat.zero_le (i^2), Nat.zero_le (i^3),
            Nat.zero_le (i^4), Nat.zero_le (i^5)]
      obtain ⟨c, hc⟩ := color_near (G := G) (H := G.deleteEdges (D i)) (S (i+1))
        (i+1) (1000*(i+2)^5) hbad (hshort i) hbound
      exact ⟨c, fun hx _ hy hprev hxy => hc hx hy (hbefore i hxy (hprev i (by omega)))⟩
  · apply two_colorable_iff_forall_loop_even.mpr
    intro a w
    let i := w.length
    let inj : G.induce {x | ¬ ∃ j, X j x} →g G.deleteEdges (D i) :=
      ⟨Subtype.val, fun {x y} hxy => hbefore i hxy (fun h => y.property ⟨i, h⟩)⟩
    simpa using hshort i _ (w.map inj) (by
      simp only [Walk.length_map, i]
      nlinarith only [Nat.zero_le w.length, Nat.zero_le (w.length^2), Nat.zero_le (w.length^3),
        Nat.zero_le (w.length^4), Nat.zero_le (w.length^5)])

theorem colorable_of_hits (G : SimpleGraph V)
    (hhit : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i+1 ∧
      ∀ a (w : (G.deleteEdges (D : Set (Sym2 V))).Walk a a),
        w.length ≤ 1000*(i+2)^5 → Even w.length) : G.chromaticNumber ≠ ⊤ :=
  chromaticNumber_ne_top_iff_exists.mpr ⟨4, four_colorable_of_hits G hhit⟩

end E74Color
