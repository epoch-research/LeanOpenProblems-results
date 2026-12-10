import Submission.RootFamily

/-! The base rooted family: a three-vertex path rooted at one endpoint. -/

open Asymptotics Filter SimpleGraph Erdos571.Lower Function Finset
open Fintype (card)

namespace Erdos571.Apex

/-- The root and the far endpoint have color `false`; the middle vertex has color `true`. -/
private def seedSide : Unit ⊕ Bool → Bool
  | .inl _ => false
  | .inr b => b

private def seed : Skel (Unit ⊕ Bool) where
  G.Adj x y := seedSide x ≠ seedSide y
  G.symm.symm _ _ := Ne.symm
  G.loopless.irrefl _ h := h rfl
  side := seedSide
  proper h := h

private theorem seed_connected : seed.G.Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inr true, ?_⟩
  rintro (_ | b)
  · exact (show seed.G.Adj (.inr true) (.inl ()) from Bool.noConfusion).reachable
  · cases b with
    | false => exact (show seed.G.Adj (.inr true) (.inr false) from Bool.noConfusion).reachable
    | true => exact .rfl

private theorem seed_card_edges : Nat.card seed.G.edgeSet = 2 := by
  let : DecidableRel seed.G.Adj := fun x y => inferInstanceAs (Decidable (seedSide x ≠ seedSide y))
  rw [Nat.card_eq_fintype_card]
  decide

/-- Assemble a copy of the power from vertex-disjoint arms at `z`. -/
private theorem contains_seed_power {J V : Type} (G : SimpleGraph V) (z : V)
    (middle leaf : J → V) (hm : Injective middle) (hl : Injective leaf)
    (hzm : ∀ j, G.Adj z (middle j)) (hml : ∀ j, G.Adj (middle j) (leaf j))
    (hlz : ∀ j, leaf j ≠ z) (hlm : ∀ i j, leaf i ≠ middle j) : power seed.G J ⊑ G := by
  let f : PowerV Unit Bool J → V
    | .inl _ => z
    | .inr (j, true) => middle j
    | .inr (j, false) => leaf j
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro v w h
    obtain ⟨j, x, y, hxy, rfl, rfl⟩ := (power_adj_iff _ _).mp h
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _)
    all_goals first | exact (hxy rfl).elim | exact hzm j | exact (hzm j).symm
                    | exact hml j | exact (hml j).symm
  · rintro (r | ⟨i, (_ | _)⟩) (s | ⟨j, (_ | _)⟩) h
    · rfl
    · exact (hlz j h.symm).elim
    · exact ((hzm j).ne h).elim
    · exact (hlz i h).elim
    · exact congrArg (fun j : J => Sum.inr (j, false)) (hl h)
    · exact (hlm i j h).elim
    · exact ((hzm i).ne h.symm).elim
    · exact (hlm j i h.symm).elim
    · exact congrArg (fun j : J => Sum.inr (j, true)) (hm h)

/-- Choose the middle vertices first. Each then has at least `card J` neighbors
outside the center and all the middle vertices, so distinct leaves can be chosen. -/
private theorem contains_seed_power_of_degree {J V : Type} [Fintype J] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v, 2 * card J < G.degree v) :
    power seed.G J ⊑ G := by
  classical
  let z : V := Classical.arbitrary V
  obtain ⟨a⟩ : Nonempty (J ↪ G.neighborSet z) := Embedding.nonempty_of_card_le (by
    rw [G.card_neighborSet_eq_degree]; have := hd z; omega)
  let middle (j : J) : V := (a j).val
  let used := insert z (univ.image middle)
  let choices (j : J) := G.neighborFinset (middle j) \ used
  have hused : used.card ≤ card J + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans_eq card_univ))
  have hchoices (j : J) : card J ≤ (choices j).card := by
    refine le_trans ?_ (le_card_sdiff used (G.neighborFinset (middle j)))
    rw [card_neighborFinset_eq_degree]
    have := hd (middle j)
    omega
  obtain ⟨leaf, hlinj, hl⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp (by
    intro t
    obtain rfl | ⟨i, hi⟩ := t.eq_empty_or_nonempty
    · simp
    · exact t.card_le_univ.trans ((hchoices i).trans (card_le_card (subset_biUnion_of_mem choices hi))))
  apply contains_seed_power G z middle leaf (fun _ _ h => a.injective (Subtype.ext h)) hlinj
  · exact fun j => (a j).property
  · exact fun j => (G.mem_neighborFinset ..).mp (mem_sdiff.mp (hl j)).1
  · intro j hj
    apply (mem_sdiff.mp (hl j)).2
    simp [used, hj]
  · intro i j hij
    apply (mem_sdiff.mp (hl i)).2
    rw [hij]
    exact mem_insert_of_mem (mem_image_of_mem middle (mem_univ j))

/-- In a power-free graph there is a vertex of degree at most `2 * card J`.
Deleting it gives the linear bound by induction on the host order. -/
private theorem seed_power_bound (J : Type) [Fintype J] (n : ℕ) :
    extremalNumber n (power seed.G J) ≤ 2 * card J * n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    simpa using (G.card_edgeFinset_le_card_choose_two)
  | succ n ih =>
    rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff]
    intro G _ hfree
    obtain ⟨v, hv⟩ : ∃ v, G.degree v ≤ 2 * card J := by
      by_contra! h
      exact hfree (contains_seed_power_of_degree G h)
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
    rw [G.card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdel
    have h := hdel.trans ih
    rw [Fintype.card_fin, Nat.mul_succ]
    omega

theorem rootFamily_base : ∃ s : ℕ, 0 < s ∧ Nonempty (RootFamily s s) := by
  refine ⟨2, by decide, ⟨{
    R := Unit
    U := Bool
    S := seed
    rootIndep := fun _ _ h => h rfl
    conn := seed_connected
    both := fun b => ⟨b, rfl⟩
    cardU := by simp
    cardE := seed_card_edges
    pos := by decide
    le := le_rfl
    upper := ?_ }⟩⟩
  intro p
  change Upper (power seed.G (Prefix p)) (2 - (2 : ℝ) / 2)
  rw [show 2 - (2 : ℝ) / 2 = 1 by norm_num]
  refine Asymptotics.IsBigO.of_bound ((2 * card (Prefix p) : ℕ) : ℝ) (.of_forall fun n => ?_)
  simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast seed_power_bound (Prefix p) n

end Erdos571.Apex
