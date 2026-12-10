import Submission.Certificate
import Submission.Balls
import Submission.Layers

/-! A diverging edge-deletion budget which forces finite chromatic number. -/

namespace E74

open SimpleGraph Filter

variable {V : Type*}

/-- The endpoints of all deletion sets through index `i`. -/
private noncomputable def centers (D : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i+1)).biUnion fun j => (D j).biUnion Sym2.toFinset

private def centerBound (i : ℕ) : ℕ := (i+1) * (i * 2)

private lemma centers_card (D : ℕ → Finset (Sym2 V)) (hD : ∀ j, (D j).card ≤ j) (i : ℕ) :
    (centers D i).card ≤ centerBound i := by
  classical
  have hEnds (j : ℕ) : ((D j).biUnion Sym2.toFinset).card ≤ (D j).card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    rw [Sym2.card_toFinset]
    split <;> decide
  calc
    _ ≤ (Finset.range (i+1)).card * (i * 2) :=
      Finset.card_biUnion_le_card_mul _ _ _ fun j hj =>
        (hEnds j).trans (Nat.mul_le_mul_right _ ((hD j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    _ = centerBound i := by simp [centerBound]

private lemma centers_mono (D : ℕ → Finset (Sym2 V)) : Monotone (centers D) := by
  classical
  intro i j hij
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hij))

private lemma endpoint_mem (D : ℕ → Finset (Sym2 V)) (i : ℕ) {x y : V}
    (he : s(x,y) ∈ D i) : x ∈ centers D i := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr i.lt_succ_self,
    Finset.mem_biUnion.mpr ⟨s(x,y), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩⟩

private lemma mem_near (G : SimpleGraph V) {S : Finset V} (r : ℕ) {x : V} (hx : x ∈ S) :
    x ∈ near G S r := ⟨x, hx, .nil, Nat.zero_le _⟩

/-- A walk towards `S` can be stopped at the first deleted edge if its endpoint is in `S`. -/
private lemma truncate_walk (G : SimpleGraph V) {D : Set (Sym2 V)} {S : Finset V}
    (h : ∀ ⦃x y : V⦄, s(x,y) ∈ D → x ∈ S) {x a : V} (p : G.Walk x a) (ha : a ∈ S) :
    ∃ b ∈ S, ∃ q : (G.deleteEdges D).Walk x b, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, ha, .nil, le_rfl⟩
  | @cons u v w huv p ih =>
    by_cases he : s(u,v) ∈ D
    · exact ⟨u, h he, .nil, Nat.zero_le _⟩
    · obtain ⟨b, hb, q, hq⟩ := ih ha
      exact ⟨b, hb, .cons (deleteEdges_adj.mpr ⟨huv, he⟩) q, Nat.succ_le_succ hq⟩

private lemma near_delete (G : SimpleGraph V) {D : Set (Sym2 V)} {S : Finset V} (r : ℕ)
    (h : ∀ ⦃x y : V⦄, s(x,y) ∈ D → x ∈ S) : near G S r ⊆ near (G.deleteEdges D) S r := by
  rintro x ⟨a, ha, p, hp⟩
  obtain ⟨b, hb, q, hq⟩ := truncate_walk G h p ha
  exact ⟨b, hb, q, hq.trans hp⟩

private lemma restore {G : SimpleGraph V} {D : Set (Sym2 V)} {W U : Set V}
    (hc : BicolOn (G.deleteEdges D) U) (hsub : W ⊆ U)
    (hmiss : ∀ ⦃x y : V⦄, x ∈ W → s(x,y) ∉ D) : BicolOn G W := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, fun _ _ hx hy hxy => hc (hsub hx) (hsub hy) (deleteEdges_adj.mpr ⟨hxy, hmiss hx⟩)⟩

/-- Index `i` must control a neighborhood of all centers through the *next* index. -/
private def scale (i : ℕ) : ℕ := max i (ballBound (centerBound (i+1)) (i+1))

private theorem finite_chromatic_of_deletions (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (hD : ∀ i, (D i).card ≤ i) (hg : ∀ i, SmallGood (G.deleteEdges (D i : Set _)) (scale i)) :
    G.chromaticNumber ≠ ⊤ := by
  let B (i : ℕ) := near G (centers D i) i
  have hC := centers_mono D
  have hEnd (i : ℕ) {x y : V} (he : s(x,y) ∈ D i) : x ∈ B i :=
    mem_near G i (endpoint_mem D i he)
  apply color_layers G B
  · rintro i j hij x ⟨a, ha, p, hp⟩
    exact ⟨a, hC hij ha, p, hp.trans hij⟩
  · rintro i x y ⟨a, ha, p, hp⟩ hxy
    exact ⟨a, hC i.le_succ ha, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have h₀ : centers D 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (centers_card D hD 0))
    refine ⟨fun _ => 0, ?_⟩
    rintro x y ⟨a, ha, -⟩
    simp [h₀] at ha
  · intro i
    let J := G.deleteEdges (D i : Set (Sym2 V))
    have hc : BicolOn J (near J (centers D (i+1)) (i+1)) :=
      bicolNear J _ _ _ (centers_card D hD _) fun W hW => hg i W (hW.trans (le_max_right _ _))
    apply restore hc
    · intro x hx
      exact near_delete G (i+1) (fun _ _ he => hC i.le_succ (endpoint_mem D i he)) hx.1
    · intro x y hx he
      exact hx.2 (hEnd i he)
  · intro W hW
    apply restore (hg W.card W (le_max_left _ _)) Set.Subset.rfl
    exact fun _ _ hx he => hW _ hx _ (hEnd W.card he)

private lemma threshold_nonempty (T : ℕ → ℕ) (n : ℕ) : ∃ k : ℕ, n ≤ max (T k) k :=
  ⟨n, le_max_right _ _⟩

/-- An inverse to finite thresholds, without needing to prove their monotonicity. -/
private noncomputable def slow (T : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (threshold_nonempty T n)

private lemma slow_le (T : ℕ → ℕ) {k n : ℕ} (hn : n ≤ T k) : slow T n ≤ k :=
  Nat.find_min' _ (hn.trans (le_max_left _ _))

private lemma slow_tendsto (T : ℕ → ℕ) : Tendsto (slow T) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(Finset.range b).sup (fun k => max (T k) k) + 1, ?_⟩
  intro n hn
  by_contra! h
  have h₁ := Nat.find_spec (threshold_nonempty T n)
  have h₂ := Finset.le_sup (f := fun k => max (T k) k) (Finset.mem_range.mpr h)
  change n ≤ max (T (slow T n)) (slow T n) at h₁
  omega

/-- The particular divergent budget yielding the obstruction. -/
noncomputable def budget : ℕ → ℕ := slow fun i => certBound i (scale i)

lemma tendsto_budget : Tendsto budget atTop atTop := slow_tendsto _

theorem finite_chromatic_of_budget (G : SimpleGraph V)
    (h : ∀ U : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ budget U.card ∧
      BicolOn (G.deleteEdges (D : Set (Sym2 V))) (U : Set V)) : G.chromaticNumber ≠ ⊤ := by
  have hglobal (i : ℕ) := globalDeletion G i (scale i) (by
    intro U hU
    obtain ⟨D, hc, hb⟩ := h U
    exact ⟨D, hc.trans (slow_le (fun j => certBound j (scale j)) hU), hb⟩)
  choose D hD hg using hglobal
  exact finite_chromatic_of_deletions G D hD hg

end E74
