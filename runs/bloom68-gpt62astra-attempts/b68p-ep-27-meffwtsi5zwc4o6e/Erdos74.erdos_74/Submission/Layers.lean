import Submission.Core

/-! Assemble bounded local edge repairs into a four-coloring. -/

namespace E74

variable {V : Type*}

/-- If all endpoints of deleted edges are centers, a walk in the original ball
can restart at the last deleted edge without increasing its length. -/
private theorem ball_subset_repaired (G : SimpleGraph V) (D : Set (Sym2 V)) (X : Finset V)
    (hend : ∀ ⦃v w : V⦄, s(v, w) ∈ D → w ∈ X) (d : ℕ) :
    ball G X d ⊆ ball (G.deleteEdges D) X d := by
  classical
  have trim {u v : V} (p : G.Walk u v) : u ∈ X → v ∈ ball (G.deleteEdges D) X p.length := by
    induction p using SimpleGraph.Walk.concatRec with
    | Hnil => exact fun hu ↦ ⟨_, hu, .nil, le_rfl⟩
    | @Hconcat u v w p e ih =>
      intro hu
      by_cases hd : s(v, w) ∈ D
      · exact ⟨w, hend hd, .nil, Nat.zero_le _⟩
      · obtain ⟨x, hx, q, hq⟩ := ih hu
        exact ⟨x, hx, q.concat (SimpleGraph.deleteEdges_adj.mpr ⟨e, hd⟩), by
          simpa only [SimpleGraph.Walk.length_concat] using Nat.succ_le_succ hq⟩
  rintro v ⟨x, hx, p, hp⟩
  obtain ⟨y, hy, q, hq⟩ := trim p hx
  exact ⟨y, hy, q, hq.trans hp⟩

/-- The regions used in the coloring: edges advance by at most one region, and
both the new shell and the finite remainder admit two-colorings. -/
private structure RepairLayers (G : SimpleGraph V) where
  region : ℕ → Set V
  start : region 0 = ∅
  step : ∀ i ⦃v w : V⦄, v ∈ region i → G.Adj v w → w ∈ region (i+1)
  shell : ∀ i, TwoOn G (region (i+1) \ region i)
  tail : ∀ s : Finset V, TwoOn G ((s : Set V) \ region s.card)

private noncomputable def buildLayers (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (hD : ∀ i, (D i).card ≤ i)
    (hball : ∀ i (X : Finset V), X.card ≤ centerBound (i+1) →
      TwoOn (G.deleteEdges (D i : Set _)) (ball (G.deleteEdges (D i : Set _)) X (i+1)))
    (hfin : ∀ s : Finset V, TwoOn (G.deleteEdges (D s.card : Set _)) (s : Set V)) :
    RepairLayers G := by
  classical
  let ends (j : ℕ) := (D j).biUnion Sym2.toFinset
  let X (i : ℕ) := (Finset.range (i+1)).biUnion ends
  have hends (j : ℕ) : (ends j).card ≤ j * 2 := by
    refine (Finset.card_biUnion_le_card_mul (D j) Sym2.toFinset 2 ?_).trans
      (Nat.mul_le_mul_right 2 (hD j))
    intro e _
    rw [Sym2.card_toFinset]
    split <;> decide
  have hcard (i : ℕ) : (X i).card ≤ centerBound i := by
    calc
      (X i).card ≤ (Finset.range (i+1)).card * ((i+1) * 2) :=
        Finset.card_biUnion_le_card_mul _ ends _ (fun j hj ↦
          (hends j).trans (Nat.mul_le_mul_right 2 (Finset.mem_range.mp hj).le))
      _ = centerBound i := by rw [Finset.card_range, centerBound]; ring
  have nest (i : ℕ) : X i ⊆ X (i+1) :=
    Finset.biUnion_subset_biUnion_of_subset_left ends (Finset.range_mono (Nat.le_succ _))
  have endpoint (i : ℕ) {e : Sym2 V} {v : V} (he : e ∈ D i) (hv : v ∈ e) : v ∈ X i :=
    Finset.mem_biUnion.mpr ⟨i, Finset.self_mem_range_succ _,
      Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩⟩
  let A (i : ℕ) := ball G (X i) i
  have survives (i : ℕ) {v w : V} (hv : v ∉ A i) (e : G.Adj v w) :
      (G.deleteEdges (D i : Set _)).Adj v w :=
    SimpleGraph.deleteEdges_adj.mpr ⟨e, fun he ↦ hv ⟨v,
      endpoint i he (Sym2.mem_mk_left v w), .nil, Nat.zero_le _⟩⟩
  refine { region := A, start := ?_, step := ?_, shell := ?_, tail := ?_ }
  · have hD₀ : D 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hD 0))
    have hX₀ : X 0 = ∅ := by simp [X, ends, hD₀]
    ext v
    simp [A, ball, hX₀]
  · rintro i v w ⟨x, hx, p, hp⟩ e
    exact ⟨x, nest i hx, p.concat e, by
      simpa only [SimpleGraph.Walk.length_concat] using Nat.succ_le_succ hp⟩
  · intro i
    obtain ⟨c, hc⟩ := hball i (X (i+1)) (hcard _)
    have hsub := ball_subset_repaired G (D i : Set _) (X (i+1))
      (fun {v w} he ↦ nest i (endpoint i he (Sym2.mem_mk_right v w))) (i+1)
    refine ⟨c, ?_⟩
    intro v w hv hw e
    exact hc (hsub hv.1) (hsub hw.1) (survives i hv.2 e)
  · intro s
    obtain ⟨c, hc⟩ := hfin s
    refine ⟨c, ?_⟩
    intro v w hv hw e
    exact hc hv.1 hw.1 (survives s.card hv.2 e)

private def ProperOn {C : Type*} (G : SimpleGraph V) (U : Set V) (f : V → C) : Prop :=
  ∀ ⦃v w : V⦄, v ∈ U → w ∈ U → G.Adj v w → f v ≠ f w

/-- A partial coloring whose boundary vertices all use the indicated palette. -/
private structure Palette (G : SimpleGraph V) (U : Set V) (bit : Bool) where
  color : V → Bool × Bool
  proper : ProperOn G U color
  boundary : ∀ ⦃v w : V⦄, v ∈ U → w ∉ U → G.Adj v w → (color v).1 = bit

/-- Keep the old colors on `U` and use the other palette on the new part of `T`. -/
private theorem extendPalette {G : SimpleGraph V} {U T : Set V} {bit : Bool}
    (P : Palette G U bit) (h : TwoOn G (T \ U)) :
    ∃ f : V → Bool × Bool, ProperOn G T f ∧ ∀ v ∉ U, (f v).1 = !bit := by
  classical
  obtain ⟨c, hc⟩ := h
  let f (v : V) := if v ∈ U then P.color v else (!bit, c v)
  have cross {v w : V} (hv : v ∈ U) (hw : w ∉ U) (e : G.Adj v w) : f v ≠ f w := by
    intro heq
    simpa [f, hv, hw, P.boundary hv hw e] using congrArg Prod.fst heq
  refine ⟨f, ?_, fun v hv ↦ by simp [f, hv]⟩
  intro v w hv hw e
  by_cases hvU : v ∈ U <;> by_cases hwU : w ∈ U
  · simpa only [f, if_pos hvU, if_pos hwU] using P.proper hvU hwU e
  · exact cross hvU hwU e
  · exact (cross hwU hvU e.symm).symm
  · simpa [f, hvU, hwU] using hc ⟨hv, hvU⟩ ⟨hw, hwU⟩ e

private theorem finite_palette {G : SimpleGraph V} (L : RepairLayers G) (s : Finset V) :
    ∃ f : V → Bool × Bool, ProperOn G (s : Set V) f := by
  have regionPalette (i : ℕ) : Nonempty (Palette G (L.region i) i.bodd) := by
    induction i with
    | zero =>
      rw [L.start]
      exact ⟨⟨fun _ ↦ (false, false), by simp [ProperOn], by simp⟩⟩
    | succ i ih =>
      obtain ⟨P⟩ := ih
      obtain ⟨f, hf, hbit⟩ := extendPalette P (L.shell i)
      refine ⟨⟨f, hf, ?_⟩⟩
      intro v w _ hw e
      -- A boundary vertex of the enlarged region cannot be in the old region.
      exact (hbit v (fun hv ↦ hw (L.step i hv e))).trans (Nat.bodd_succ i).symm
  obtain ⟨P⟩ := regionPalette s.card
  obtain ⟨f, hf, _⟩ := extendPalette P (L.tail s)
  exact ⟨f, hf⟩

private theorem four_of_layers {G : SimpleGraph V} (L : RepairLayers G) : G.Colorable 4 := by
  classical
  choose f hf using finite_palette L
  obtain ⟨c, hc⟩ := Finset.rado_selection (β := fun _ : V ↦ Bool × Bool) f
  have proper {v w : V} (e : G.Adj v w) : c v ≠ c w := by
    let s : Finset V := {v, w}
    have hv : v ∈ s := by simp [s]
    have hw : w ∈ s := by simp [s]
    obtain ⟨t, hst, ht⟩ := hc s
    rw [ht v hv, ht w hw]
    exact hf t (hst hv) (hst hw) e
  let C : G.Coloring (Bool × Bool) := SimpleGraph.Coloring.mk c proper
  simpa only [Fintype.card_prod, Fintype.card_bool] using C.colorable

/-- Simultaneous bounded repairs at all scales give a four-coloring of the original graph. -/
theorem four_of_repairs {V : Type*} (G : SimpleGraph V)
    (hball : ∀ (H : SimpleGraph V) (X : Finset V) (m d : ℕ), X.card ≤ m →
      (∀ s : Finset V, s.card ≤ testSize m d → TwoOn H (s : Set V)) → TwoOn H (ball H X d))
    (hr : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧ ∀ s : Finset V, s.card ≤ radius i →
      TwoOn (G.deleteEdges (D : Set (Sym2 V))) (s : Set V)) : G.Colorable 4 := by
  classical
  choose D hcard hloc using hr
  refine four_of_layers (buildLayers G D hcard ?_ ?_)
  · intro i X hX
    exact hball _ X (centerBound (i+1)) (i+1) hX
      (fun s hs ↦ hloc i s (hs.trans (Nat.le_add_left _ _)))
  · exact fun s ↦ hloc s.card s (Nat.le_add_right _ _)

end E74
