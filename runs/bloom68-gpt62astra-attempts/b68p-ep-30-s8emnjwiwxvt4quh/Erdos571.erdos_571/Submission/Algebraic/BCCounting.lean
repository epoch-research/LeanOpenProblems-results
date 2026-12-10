import Mathlib

/-! # Grid and level-set counts for polynomial graph constructions -/

namespace BC
open MvPolynomial Finset Fintype

/-- The side of a full grid on which a nonzero polynomial vanishes is bounded
by its total degree (including empty grids). -/
theorem grid_side_le {K : Type*} [CommRing K] [IsDomain K] {s : ℕ}
    (S : Finset K) {P : MvPolynomial (Fin s) K} (hP : P ≠ 0)
    (hz : ∀ z : Fin s → K, (∀ i, z i ∈ S) → eval z P = 0) : S.card ≤ P.totalDegree := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h := schwartz_zippel_totalDegree hP S
  have heq : (piFinset (fun _ : Fin s ↦ S)).filter (fun z ↦ eval z P = 0) =
      piFinset (fun _ : Fin s ↦ S) := filter_eq_self.mpr fun z hz' ↦ hz z (mem_piFinset.mp hz')
  rw [heq, card_piFinset_const] at h
  have hp : (0 : ℚ≥0) < S.card := by exact_mod_cast hS.card_pos
  push_cast at h
  rw [div_self (pow_ne_zero _ hp.ne')] at h
  exact_mod_cast (one_le_div hp).mp h

/-- If every `s`-tuple of solutions in `B` satisfies a nonzero eliminant
on each scalar coordinate, then `B` itself is uniformly bounded. This does
not assume that the tuple of solutions is injective or disjoint. -/
theorem card_le_of_marked_relations {K J : Type*} [CommRing K] [IsDomain K]
    [Fintype J] {s D : ℕ} (B : Finset (J → K))
    (P : J → MvPolynomial (Fin s) K) (hn : ∀ j, P j ≠ 0) (hd : ∀ j, (P j).totalDegree ≤ D)
    (hz : ∀ j (z : Fin s → ↥B), eval (fun i ↦ (z i).val j) (P j) = 0) :
    B.card ≤ D ^ Fintype.card J := by
  classical
  let A (j : J) := B.image (fun x ↦ x j)
  have hc (j : J) : (A j).card ≤ D := by
    apply le_trans (grid_side_le (A j) (hn j) ?_) (hd j)
    intro z h
    choose x hx he using fun i ↦ Finset.mem_image.mp (h i)
    simpa [he] using hz j (fun i ↦ ⟨x i, hx i⟩)
  calc
    _ ≤ (piFinset A).card := card_le_card fun x hx ↦ mem_piFinset.mpr fun j ↦ mem_image_of_mem _ hx
    _ = ∏ j, (A j).card := card_piFinset _
    _ ≤ ∏ _ : J, D := Finset.prod_le_prod' fun j _ ↦ hc j
    _ = _ := by simp

/-- Edge density does *not* require a finite-field point-count asymptotic:
some level set of any map between the two coordinate spaces is dense. -/
theorem exists_dense_level {K : Type*} [Fintype K] [Nonempty K] {a b : ℕ}
    (hab : a ≤ b+b) (f : ((Fin b → K) × (Fin b → K)) → (Fin a → K)) [DecidableEq K] :
    ∃ w, (Fintype.card K)^(b+b-a) ≤ (univ.filter (fun e ↦ f e = w)).card := by
  apply Fintype.exists_le_card_fiber_of_mul_le_card
  simp [← pow_add, Nat.add_sub_of_le hab]

end BC
