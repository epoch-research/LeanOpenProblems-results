import Submission.EGStages

/-! # Iterated extraction rounds

The next residual is the weak part of the current round. Thus the residuals are
nested, and the weak bound at one scale gives the capacity at the next scale.
-/

namespace Erdos184.EG

variable {V : Type*} {E : Edges V} {S : Finset V} {t R : ℕ}

namespace Run

variable (q : Run E S t R)

theorem residual_subset {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R) :
    q.residual j ⊆ q.residual i := by
  classical
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih =>
    obtain ⟨d, _, hw⟩ := q.nextRound k hj
    rw [← hw]
    exact (Finset.union_subset_iff.mp d.kept).2.trans (ih (Nat.le_of_lt hj))

theorem residual_init {j : ℕ} (hj : j ≤ R) : q.residual j ⊆ E := by
  simpa only [q.initial] using q.residual_subset (Nat.zero_le j) hj

theorem weak_small {j : ℕ} (hj : j < R) :
    (q.residual (j + 1)).card ≤ S.card * (param t j)^9995 := by
  obtain ⟨d, _, hw⟩ := q.nextRound j hj
  simpa only [hw] using d.weakSmall

theorem capacity (hcard : E.card ≤ S.card * (2^t)^10000) {j : ℕ} (hj : j ≤ R) :
    (q.residual j).card ≤ S.card * (param t j)^10000 := by
  cases j with
  | zero => simpa only [q.initial, param, Function.iterate_zero_apply] using hcard
  | succ j =>
    apply (q.weak_small hj).trans (Nat.mul_le_mul_left _ ?_)
    simpa only [param, Function.iterate_succ_apply'] using
      pow_down_covers (by decide : 0 < 2) (down^[j] t)

end Run

/-- Extend a prefix one round at a time without changing any earlier round. -/
theorem run_exists {T₀ t R : ℕ} (S : Finset V) (E : Edges V) (hex : Extracts V T₀)
    (hl : Loopless E) (hs : Supported E S) (hcard : E.card ≤ S.card * (2^t)^10000)
    (hscale : ∀ i < R, T₀ ≤ param t i) : Nonempty (Run E S t R) := by
  induction R with
  | zero =>
    exact ⟨{
      residual := fun _ ↦ E
      banks := fun _ ↦ []
      initial := rfl
      nextRound := fun i hi ↦ (Nat.not_lt_zero i hi).elim }⟩
  | succ R ih =>
    obtain ⟨q⟩ := ih (fun i hi ↦ hscale i (Nat.lt_succ_of_lt hi))
    have hsub := q.residual_init (j := R) le_rfl
    obtain ⟨d⟩ := hex _ (hscale R (Nat.lt_succ_self _)) S (q.residual R)
      (hl.mono hsub) (hs.mono_edges hsub) (q.capacity hcard le_rfl)
    refine ⟨{
      residual := Function.update q.residual (R + 1) d.weak
      banks := Function.update q.banks R d.banks
      initial := ?_
      nextRound := ?_ }⟩
    · exact (Function.update_of_ne (Nat.zero_ne_add_one R) _ _).trans q.initial
    · intro i hi
      rw [Function.update_of_ne hi.ne d.weak q.residual]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simpa only [Function.update_of_ne hlt.ne,
          Function.update_of_ne (Nat.succ_lt_succ hlt).ne] using q.nextRound i hlt
      · exact ⟨d, by rw [Function.update_self], by rw [Function.update_self]⟩

namespace Run

variable (q : Run E S t R)

/-- Later residuals are contained in the weak part left by round `j`. -/
theorem peak_disjoint {j r : ℕ} (hjr : j < r) (hr : r ≤ R) :
    Disjoint (bankEdges (q.banks j)) (q.residual r) := by
  obtain ⟨d, hb, hw⟩ := q.nextRound j (hjr.trans_le hr)
  have h : Disjoint (bankEdges (q.banks j)) (q.residual (j + 1)) := by
    simpa only [hb, hw] using d.weakDisj
  exact h.mono_right (q.residual_subset hjr hr)

theorem bankUnion_card {j : ℕ} (hj : j < R) : (bankUnion (q.banks j)).card ≤ S.card := by
  obtain ⟨d, hb, _⟩ := q.nextRound j hj
  rw [← hb]
  exact Finset.card_le_card (bankUnion_subset_iff.mpr d.domains)

open scoped Classical in
/-- Cost of the edges not retained in either part of this round. -/
noncomputable def loss (i : ℕ) : ℕ :=
  cost (q.residual i \ (bankEdges (q.banks i) ∪ q.residual (i + 1)))

theorem loss_bound {j : ℕ} (hj : j < R) : q.loss j * (param t j)^10 ≤ S.card := by
  obtain ⟨d, hb, hw⟩ := q.nextRound j hj
  simpa only [loss, hb, hw] using d.debit

/-- Apply the dense bound to each bank, then charge the total mass to the union
of their vertex sets using the overlap bound of the round. -/
theorem bank_cost {C T₀ : ℕ} (hd : DenseBound V C T₀) (hl : Loopless E) {j : ℕ}
    (hj : j < R) (hsize : T₀ ≤ param t j) :
    cost (bankEdges (q.banks j)) ≤ (8 * C) * (bankUnion (q.banks j)).card := by
  classical
  obtain ⟨d, hb, _⟩ := q.nextRound j hj
  rw [← hb]
  have hsub : bankEdges d.banks ⊆ E :=
    (Finset.union_subset_iff.mp d.kept).1.trans (q.residual_init hj.le)
  have hpow : (param t j)^9595 ≤ (param t j)^9990 :=
    pow_le_pow_right₀ (Nat.pow_pos (by decide : 0 < 2) : 1 ≤ param t j) (by decide)
  calc
    cost (bankEdges d.banks) ≤ C * bankMass d.banks := by
      apply cost_bankEdges_le_mass d.disjoint
      intro b h
      apply hd (param t j) hsize b.verts b.edges
        (hl.mono ((edges_subset_bankEdges h).trans hsub)) (d.supports b h)
        ((d.sizes b h).2.trans (Nat.le_mul_of_pos_left _ (by decide)))
      intro X hX
      exact (Nat.mul_le_mul_right _ hpow).trans (d.strong b h X hX)
    _ ≤ C * (8 * (bankUnion d.banks).card) := Nat.mul_le_mul_left _ d.overlap
    _ = (8 * C) * (bankUnion d.banks).card := by ac_rfl

end Run

end Erdos184.EG
