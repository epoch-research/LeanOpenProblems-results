import FormalConjecturesUtil

/-!
# A marked rectangle in a finite-rank incidence relation

Rows carry vectors and columns carry submodules. A marked pair must be an incidence, but
an incidence need not be marked. All edge counts below count only the marked pairs.
For linear functionals `L b`, take `W b = (L b).ker`.

* `exists_subspace_of_min_degree` grows a common subspace using marked neighbors.
* `exists_subspace_of_density` first restricts to columns with many marked neighbors.
* `exists_marked_rectangle` takes a finite set `E` of marked pairs of density at least `1/q`.
  Writing `d = Module.finrank K V`, its rectangle contains at least
  `|A||B| / (2q (4q)^(d+1))` members of `E`. All bounds are stated without division.
-/

open scoped BigOperators

namespace Erdos104.RankRectangle

open scoped Classical

variable {α β : Type*}

private lemma card_interedges_rows (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    (Rel.interedges R A B).card = ∑ a ∈ A, (B.filter (R a)).card := by
  calc
    _ = ∑ p ∈ A ×ˢ B, if R p.1 p.2 then 1 else 0 := by simp [Rel.interedges]
    _ = _ := by rw [Finset.sum_product]; simp

private lemma card_interedges_cols (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    (Rel.interedges R A B).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, if R a b then 1 else 0 := by simp [card_interedges_rows]
    _ = ∑ b ∈ B, ∑ a ∈ A, if R a b then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

/-- Either the selected rows carry enough weight, or one unselected row has large weight. -/
private lemma mass_or_large_outside (A : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℕ) (q N : ℕ) (h : A.card * N ≤ q * ∑ a ∈ A, f a) :
    A.card * N ≤ (2 * q) * ∑ a ∈ A with p a, f a ∨
      ∃ a ∈ A, ¬ p a ∧ N ≤ (2 * q) * f a := by
  by_cases hlarge : ∃ a ∈ A, ¬ p a ∧ N ≤ (2 * q) * f a
  · exact Or.inr hlarge
  left
  have hout : (2 * q) * (∑ a ∈ A with ¬ p a, f a) ≤ A.card * N := by
    calc
      _ = ∑ a ∈ A with ¬ p a, (2 * q) * f a := Finset.mul_sum ..
      _ ≤ ∑ _a ∈ A with ¬ p _a, N := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨haA, hpa⟩ := Finset.mem_filter.mp ha
        exact (lt_of_not_ge fun hh => hlarge ⟨a, haA, hpa, hh⟩).le
      _ = (A.filter fun a => ¬ p a).card * N := by simp
      _ ≤ A.card * N := Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
  rw [← Finset.sum_filter_add_sum_filter_not A p f, Nat.mul_add] at h
  rw [Nat.mul_assoc] at hout ⊢
  omega

private lemma mass_of_min_degree (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (C : Finset β) (q : ℕ)
    (hdeg : ∀ b ∈ C, A.card ≤ q * (A.filter (fun a => R a b)).card) :
    A.card * C.card ≤ q * (Rel.interedges R A C).card := by
  calc
    _ = ∑ _b ∈ C, A.card := by simp [mul_comm]
    _ ≤ ∑ b ∈ C, q * (A.filter (fun a => R a b)).card := Finset.sum_le_sum hdeg
    _ = _ := by rw [card_interedges_cols, Finset.mul_sum]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Rank-bounded rectangle lemma under a lower bound on *each* marked column degree.
The output rows are exactly the rows in `A` whose vectors belong to `T`. -/
theorem exists_subspace_of_min_degree (A : Finset α) (B : Finset β) (u : α → V)
    (W : β → Submodule K V) (R : α → β → Prop) [DecidableRel R] (q : ℕ) (hq : 0 < q)
    (hinc : ∀ a ∈ A, ∀ b ∈ B, R a b → u a ∈ W b)
    (hdeg : ∀ b ∈ B, A.card ≤ q * (A.filter (fun a => R a b)).card) :
    ∃ (T : Submodule K V) (D : Finset β), D ⊆ B ∧ (∀ b ∈ D, T ≤ W b) ∧
      B.card ≤ (2 * q) ^ Module.finrank K V * D.card ∧
      A.card * D.card ≤ (2 * q) * (Rel.interedges R (A.filter (fun a => u a ∈ T)) D).card := by
  -- `n` bounds the remaining codimension; one successful span extension spends one unit.
  suffices grow : ∀ (n : ℕ) (S : Submodule K V) (C : Finset β),
      Module.finrank K V ≤ Module.finrank K S + n → C ⊆ B → (∀ b ∈ C, S ≤ W b) →
      ∃ (T : Submodule K V) (D : Finset β), D ⊆ C ∧ (∀ b ∈ D, T ≤ W b) ∧
        C.card ≤ (2 * q) ^ n * D.card ∧
        A.card * D.card ≤ (2 * q) * (Rel.interedges R (A.filter (fun a => u a ∈ T)) D).card by
    exact grow (Module.finrank K V) ⊥ B (by simp) (Finset.Subset.refl _) (fun _ _ => bot_le)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S C hcod hC hS
    have hmass := mass_of_min_degree R A C q (fun b hb => hdeg b (hC hb))
    rw [card_interedges_rows] at hmass
    rcases mass_or_large_outside A (fun a => u a ∈ S) (fun a => (C.filter (R a)).card) q C.card
        hmass with hin | ⟨a, ha, hnot, hlarge⟩
    · refine ⟨S, C, Finset.Subset.refl _, hS, ?_, ?_⟩
      · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      · rwa [card_interedges_rows]
    · let T := S ⊔ Submodule.span K {u a}
      let D := C.filter (R a)
      have hD : D ⊆ C := Finset.filter_subset ..
      have hv : u a ∈ T :=
        (show Submodule.span K {u a} ≤ T from le_sup_right) (Submodule.subset_span (by simp))
      have hlt : Module.finrank K S < Module.finrank K T :=
        Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (show S ≤ T from le_sup_left) (fun h => hnot (h hv)))
      have hT := T.finrank_le
      have hn : 1 ≤ n := by omega
      have hTD : ∀ b ∈ D, T ≤ W b := by
        intro b hb
        obtain ⟨hbC, hab⟩ := Finset.mem_filter.mp hb
        exact sup_le (hS b hbC) ((Submodule.span_singleton_le_iff_mem _ _).2
          (hinc a ha b (hC hbC) hab))
      obtain ⟨U, F, hF, hUF, hsize, hmarked⟩ :=
        ih (n - 1) (by omega) T D (by omega) (hD.trans hC) hTD
      refine ⟨U, F, hF.trans hD, hUF, ?_, hmarked⟩
      calc
        C.card ≤ (2 * q) * D.card := hlarge
        _ ≤ (2 * q) * ((2 * q) ^ (n - 1) * F.card) := Nat.mul_le_mul_left _ hsize
        _ = (2 * q) ^ n * F.card := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

/-- Prune the sparse columns, losing a factor of at most `2 * q` in their number. -/
private lemma dense_columns (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) (q : ℕ) (hq : 0 < q) (hm : A.card * B.card ≤ q * (Rel.interedges R A B).card) :
    ∃ C ⊆ B, B.card ≤ (2 * q) * C.card ∧
      ∀ b ∈ C, A.card ≤ (2 * q) * (A.filter (fun a => R a b)).card := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · exact ⟨B, Finset.Subset.refl _, Nat.le_mul_of_pos_left _ (by omega), by simp⟩
  let f (b : β) := (A.filter (fun a => R a b)).card
  let p (b : β) := A.card ≤ (2 * q) * f b
  let C := B.filter p
  have hsum : B.card * A.card ≤ q * ∑ b ∈ B, f b := by
    simpa only [card_interedges_cols, Nat.mul_comm A.card B.card, f] using hm
  refine ⟨C, Finset.filter_subset .., ?_, fun b hb => (Finset.mem_filter.mp hb).2⟩
  rcases mass_or_large_outside B p f q A.card hsum with h | ⟨b, _, hbad, hgood⟩
  · apply Nat.le_of_mul_le_mul_right (c := A.card) _ hA.card_pos
    calc
      B.card * A.card ≤ (2 * q) * ∑ b ∈ C, f b := h
      _ ≤ (2 * q) * ∑ _b ∈ C, A.card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun _ _ => Finset.card_filter_le ..))
      _ = ((2 * q) * C.card) * A.card := by simp [Nat.mul_assoc]
  · exact (hbad hgood).elim

/-- Total marked density at least `1/q` suffices. In the output, all columns contain `T`,
and the rows in `T` retain at least `|A||D|/(4q)` *marked* incidences with `D`. -/
theorem exists_subspace_of_density (A : Finset α) (B : Finset β) (u : α → V)
    (W : β → Submodule K V) (R : α → β → Prop) [DecidableRel R] (q : ℕ) (hq : 0 < q)
    (hinc : ∀ a ∈ A, ∀ b ∈ B, R a b → u a ∈ W b)
    (hm : A.card * B.card ≤ q * (Rel.interedges R A B).card) :
    ∃ (T : Submodule K V) (D : Finset β), D ⊆ B ∧ (∀ b ∈ D, T ≤ W b) ∧
      B.card ≤ ((2 * q) * (4 * q) ^ Module.finrank K V) * D.card ∧
      A.card * D.card ≤ (4 * q) * (Rel.interedges R (A.filter (fun a => u a ∈ T)) D).card := by
  obtain ⟨C, hC, hCsize, hdeg⟩ := dense_columns R A B q hq hm
  obtain ⟨T, D, hD, hTD, hDsize, hmarked⟩ :=
    exists_subspace_of_min_degree A C u W R (2 * q) (by omega)
      (fun a ha b hb => hinc a ha b (hC hb)) hdeg
  have h4 : 2 * (2 * q) = 4 * q := by omega
  rw [h4] at hDsize hmarked
  refine ⟨T, D, hD.trans hC, hTD, ?_, hmarked⟩
  simpa only [Nat.mul_assoc] using hCsize.trans (Nat.mul_le_mul_left (2 * q) hDsize)

/-- Finite edge-set form. If `E ⊆ A × B` has density at least `1/q` and consists of
incidences, there is an incidence rectangle with linear-sized sides that retains an explicit
positive fraction of `|A||B|` marked edges. The bounds also hold for empty sides. -/
theorem exists_marked_rectangle [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (u : α → V)
    (W : β → Submodule K V) (E : Finset (α × β)) (q : ℕ) (hq : 0 < q)
    (hE : E ⊆ A ×ˢ B) (hinc : ∀ e ∈ E, u e.1 ∈ W e.2) (hm : A.card * B.card ≤ q * E.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (∀ a ∈ A', ∀ b ∈ B', u a ∈ W b) ∧
      A.card ≤ (4 * q) * A'.card ∧
      B.card ≤ ((2 * q) * (4 * q) ^ Module.finrank K V) * B'.card ∧
      A.card * B.card ≤ ((2 * q) * (4 * q) ^ (Module.finrank K V + 1)) *
        (E ∩ (A' ×ˢ B')).card := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · exact ⟨A, Finset.Subset.refl _, ∅, Finset.Subset.refl _, by simp,
      Nat.le_mul_of_pos_left _ (by omega), by simp, by simp⟩
  let R (a : α) (b : β) := (a, b) ∈ E
  have hR (X : Finset α) (Y : Finset β) : Rel.interedges R X Y = E ∩ (X ×ˢ Y) := by
    ext ⟨a, b⟩
    simp [Rel.mem_interedges_iff, R, and_comm, and_assoc]
  have hmass : A.card * B.card ≤ q * (Rel.interedges R A B).card := by
    rwa [hR, Finset.inter_eq_left.mpr hE]
  obtain ⟨T, D, hD, hTD, hsize, hmarked⟩ :=
    exists_subspace_of_density A B u W R q hq (fun a _ b _ hab => hinc (a, b) hab) hmass
  let X := A.filter (fun a => u a ∈ T)
  change A.card * D.card ≤ (4 * q) * (Rel.interedges R X D).card at hmarked
  refine ⟨X, Finset.filter_subset .., D, hD,
    fun _ ha b hb => hTD b hb (Finset.mem_filter.mp ha).2, ?_, hsize, ?_⟩
  · have hpos := Nat.pos_of_mul_pos_left (hB.card_pos.trans_le hsize)
    apply Nat.le_of_mul_le_mul_right (c := D.card) _ hpos
    calc
      A.card * D.card ≤ (4 * q) * (Rel.interedges R X D).card := hmarked
      _ ≤ (4 * q) * (X.card * D.card) := Nat.mul_le_mul_left _ (Rel.card_interedges_le_mul ..)
      _ = ((4 * q) * X.card) * D.card := (Nat.mul_assoc ..).symm
  · calc
      A.card * B.card ≤ A.card * (((2 * q) * (4 * q) ^ Module.finrank K V) * D.card) :=
        Nat.mul_le_mul_left _ hsize
      _ = ((2 * q) * (4 * q) ^ Module.finrank K V) * (A.card * D.card) := by ac_rfl
      _ ≤ ((2 * q) * (4 * q) ^ Module.finrank K V) * ((4 * q) * (Rel.interedges R X D).card) :=
        Nat.mul_le_mul_left _ hmarked
      _ = _ := by rw [pow_succ, hR]; ac_rfl

end Erdos104.RankRectangle
