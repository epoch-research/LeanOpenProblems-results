import Submission.FrameLower

/-! # The two-edge base frame

The frame is a path rooted at one endpoint. Its `t`-th power has one center,
`t` distinct middle vertices, and one private leaf for each middle vertex.
-/

namespace Erdos571.Frame
open SimpleGraph Function Fintype Finset Asymptotics Filter

/-- The path `inl () — inr false — inr true`, rooted at `inl ()`. -/
def base : Frame Unit Bool (Fin 2) where
  src e := if e = 0 then .inl () else .inr false
  dst e := .inr (decide (e ≠ 0))
  side := Sum.elim (fun _ ↦ true) id

theorem base_good : base.Good where
  loopless := by decide
  simple := by decide
  nonroot_edge := by decide
  noiso := by decide
  roots := inferInstance
  proper := by decide
  both b := ⟨b, rfl⟩
  conn c hc x y := by
    have h₀ : c (.inl ()) = c (.inr false) := hc 0
    have h₁ : c (.inr false) = c (.inr true) := hc 1
    rcases x with ⟨⟩ | (_ | _) <;> rcases y with ⟨⟩ | (_ | _) <;> grind

/-- The numbers of nonroots and edges, respectively, in `base`. -/
theorem base_cardinals : card Bool = 2 ∧ card (Fin 2) = 2 := ⟨card_bool, Fintype.card_fin 2⟩

/-- Greedy choice of distinct representatives: when filling a row there are at
most `t - 1` representatives already in use. -/
private theorem choose_distinct {V : Type} {t : ℕ} (A : Fin t → Finset V)
    (hA : ∀ i, t ≤ #(A i)) : ∃ f : Fin t ↪ V, ∀ i, f i ∈ A i := by
  classical
  induction t with
  | zero => exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih (fun i ↦ A i.succ) (fun i ↦ (Nat.le_succ t).trans (hA i.succ))
    have hcard : #(univ.map f) < #(A 0) := by
      simpa only [card_map, card_univ, Fintype.card_fin] using Nat.lt_of_succ_le (hA 0)
    obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hout : v ∉ Set.range f := fun ⟨i, hi⟩ ↦ hv' (mem_map.mpr ⟨i, mem_univ _, hi⟩)
    refine ⟨Fin.Embedding.cons f hout, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hv
    | succ i => exact hf i

/-- If all degrees exceed `2*t`, one can embed all `t` branches, starting at any root. -/
theorem base_power_isContained_of_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (t : ℕ) (r : V) (hd : ∀ v, 2 * t < G.degree v) :
    base.power (Fin t) ⊑ G := by
  classical
  obtain ⟨m⟩ : Nonempty (Fin t ↪ G.neighborSet r) := Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]
    have := hd r
    omega
  let mid : Fin t ↪ V := m.trans (Embedding.subtype _)
  have adjMid (i) : G.Adj r (mid i) := (m i).property
  let used := insert r (univ.map mid)
  have hused : #used ≤ t + 1 := by
    simpa only [card_map, card_univ, Fintype.card_fin] using card_insert_le r (univ.map mid)
  let A (i : Fin t) := G.neighborFinset (mid i) \ used
  obtain ⟨leaf, hleaf⟩ := choose_distinct A fun i ↦ by
    apply le_trans ?_ (le_card_sdiff used (G.neighborFinset (mid i)))
    rw [card_neighborFinset_eq_degree]
    have := hd (mid i)
    omega
  have adjLeaf (i) : G.Adj (mid i) (leaf i) :=
    (mem_neighborFinset ..).mp (mem_sdiff.mp (hleaf i)).1
  have leafOut (i) : leaf i ∉ used := (mem_sdiff.mp (hleaf i)).2
  have rm (i) : r ≠ mid i := (adjMid i).ne
  have rl (i) : r ≠ leaf i := fun h ↦ leafOut i (h ▸ mem_insert_self r _)
  have ml (i j) : mid i ≠ leaf j := fun h ↦ leafOut j
    (h ▸ mem_insert_of_mem (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
  let f : Sites Unit Bool (Fin t) → V
    | .inl _ => r
    | .inr (i, false) => mid i
    | .inr (i, true) => leaf i
  have hf : Injective f := by
    rintro (⟨⟩ | ⟨i, _ | _⟩) (⟨⟩ | ⟨j, _ | _⟩) h <;>
      simp only [f, EmbeddingLike.apply_eq_iff_eq] at h <;> grind
  refine ⟨base.copyPower ⟨f, hf⟩ (fun i e ↦ ?_)⟩
  fin_cases e
  · exact adjMid i
  · exact adjLeaf i

/-- In a base-power-free graph one can repeatedly delete a vertex costing at
most `2*t` edges. This gives a pointwise (not just asymptotic) upper bound. -/
theorem base_extremalNumber_le (t n : ℕ) :
    extremalNumber n (base.power (Fin t)) ≤ 2 * t * n := by
  classical
  induction n with
  | zero =>
    apply (extremalNumber_le_iff (V := Fin 0) _ _).mpr
    intro G _ _
    simpa using (card_edgeFinset_le_card_choose_two (G := G))
  | succ n ih =>
    nth_rw 1 [← Fintype.card_fin (n + 1)]
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ hfree
    obtain ⟨v, hv⟩ : ∃ v, G.degree v ≤ 2 * t := by
      by_contra! h
      exact hfree (base_power_isContained_of_degree t 0 h)
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
    rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdel
    rw [Nat.mul_succ]
    omega

/-- The required old-power upper bound at the base exponent `2 - 2/2 = 1`. -/
theorem base_power_upper (t : ℕ) (_ht : 0 < t) :
    (fun n : ℕ ↦ (extremalNumber n (base.power (Fin t)) : ℝ)) =O[atTop]
      (fun n ↦ (n : ℝ) ^ ((2 : ℝ) - 2 / 2)) := by
  refine IsBigO.of_bound (2 * t) (Eventually.of_forall fun n ↦ ?_)
  simp only [show (2 : ℝ) - 2 / 2 = 1 by norm_num, Real.rpow_one, Real.norm_natCast]
  exact_mod_cast base_extremalNumber_le t n

end Erdos571.Frame
