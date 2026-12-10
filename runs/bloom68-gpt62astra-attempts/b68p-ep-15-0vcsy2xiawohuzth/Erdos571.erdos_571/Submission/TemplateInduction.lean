import Submission.TemplateModel

/-! # The rooted edge and induction on template parameters -/

noncomputable section
namespace Erdos571.Template

/-- One edge, with just its left endpoint shared between strands. -/
private def singleEdge : Pattern where
  R := Unit
  U := Unit
  E := Unit
  l _ := .inl ()
  r _ := .inr ()
  side := Sum.elim (fun _ => false) (fun _ => true)
  sl _ := rfl
  sr _ := rfl
  simple := fun _ _ _ => Subsingleton.elim _ _
  indep _ := Or.inr ⟨(), rfl⟩
  incident := by
    rintro (⟨⟩ | ⟨⟩)
    · exact ⟨(), Or.inl rfl⟩
    · exact ⟨(), Or.inr rfl⟩

/-- The root goes to `x`; the other endpoint on each strand goes to a distinct
neighbor. The color of `x` determines the colors on the entire star. -/
private theorem drawStar {V : Type} {t : ℕ} (G : SimpleGraph V) (x : V)
    (leaf : Fin t ↪ G.neighborSet x) :
    Draw G (@singleEdge.L t) (@singleEdge.H t) (@singleEdge.sideT t) := by
  have hadj (i : Fin t) : G.Adj x (leaf i) := (leaf i).property
  let f : singleEdge.Vtx t → V := Sum.elim (fun _ => x) (fun p => (leaf p.1).val)
  have hf : Function.Injective f := by
    rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) hij
    · rfl
    · exact ((hadj j).ne hij).elim
    · exact ((hadj i).ne' hij).elim
    · have he : i = j := leaf.injective (Subtype.ext hij)
      cases he
      rfl
  refine ⟨⟨f, hf⟩, fun e => hadj e.1, ?_⟩
  intro c hc
  have color (i : Fin t) : c (leaf i) = !(c x) :=
    Bool.eq_not_of_ne (hc x _ (hadj i)).symm
  cases hx : c x with
  | false =>
    left
    rintro (u | ⟨i, u⟩)
    · exact hx
    · change c (leaf i) = true
      simp [color, hx]
  | true =>
    right
    rintro (u | ⟨i, u⟩)
    · exact hx
    · change c (leaf i) = false
      simp [color, hx]

/-- The clean powers of the one-edge template are stars, forced at linear density. -/
theorem realized_one : Realized 1 1 := by
  classical
  refine ⟨singleEdge, Fintype.card_unit, Fintype.card_unit, ?_⟩
  intro t _
  refine ⟨t, ?_⟩
  intro V _ G hd
  norm_num at hd
  have hE : t * Fintype.card V < G.edgeFinset.card := by exact_mod_cast hd
  obtain ⟨x, hx⟩ : ∃ x, t ≤ G.degree x := by
    by_contra! h
    have hs : 2 * G.edgeFinset.card ≤ t * Fintype.card V := calc
      _ = ∑ x, G.degree x := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : V, t := Finset.sum_le_sum (fun x _ => (h x).le)
      _ = _ := by simp [Nat.mul_comm]
    omega
  obtain ⟨leaf⟩ : Nonempty (Fin t ↪ G.neighborSet x) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hx)
  exact drawStar G x leaf

/-- Every positive reduced pair in the triangle `a ≤ b` is obtained from
`(1,1)` by the given successor operation. -/
theorem realized_all (base : Realized 1 1)
    (step : ∀ {a b : ℕ}, 0 < a → a ≤ b → Realized a b → ∀ h : ℕ,
      Realized (a + h * b) (a + (h + 1) * b))
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hc : a.Coprime b) : Realized a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    by_cases he : a = b
    · subst b
      obtain rfl : a = 1 := (Nat.coprime_self a).mp hc
      exact base
    let u := b - a
    have hu : 0 < u := Nat.sub_pos_of_lt (lt_of_le_of_ne hab he)
    have hua : u + a = b := Nat.sub_add_cancel hab
    have hub : u < b := by omega
    -- Divide `b-1` so the remainder, shifted by one, lies in `[1,u]`.
    let v := (b - 1) % u + 1
    have hv : 0 < v := Nat.succ_pos _
    have hvu : v ≤ u := Nat.succ_le_of_lt (Nat.mod_lt _ hu)
    obtain ⟨h, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.div_pos (show u ≤ b - 1 by omega) hu).ne'
    change (b - 1) / u = h + 1 at hk
    have eqb : v + (h + 1) * u = b := by
      have hd := Nat.mod_add_div' (b - 1) u
      rw [hk] at hd
      dsimp only [v]
      omega
    have eqa : v + h * u = a := by
      rw [Nat.add_one_mul] at eqb
      omega
    have hvc : v.Coprime u := by
      apply (Nat.coprime_add_mul_right_left v u (h + 1)).mp
      rw [eqb]
      exact (Nat.coprime_self_sub_right hab).2 hc.symm
    simpa only [eqa, eqb] using step hv hvu (ih u hub hv hvu hvc) h

/-- Read the parameters of an exponent from the reduced fraction `2 - α`. -/
theorem rational_data {α : ℚ} (hl : 1 ≤ α) (hu : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a.Coprime b ∧ (α : ℝ) = 2 - (a : ℝ) / (b : ℝ) := by
  let q : ℚ := 2 - α
  have hp : 0 < q.num := Rat.num_pos.mpr (sub_pos.mpr hu)
  have hq : q ≤ 1 := by dsimp [q]; linarith
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hp.le
  refine ⟨q.num.natAbs, q.den, Int.natAbs_pos.mpr hp.ne', ?_, q.reduced, ?_⟩
  · rw [← Int.ofNat_le, hnum]
    exact Rat.num_le_denom_iff.mpr hq
  · rw [← Int.cast_natCast q.num.natAbs, hnum, ← Rat.cast_def q]
    simp [q]

end Erdos571.Template
