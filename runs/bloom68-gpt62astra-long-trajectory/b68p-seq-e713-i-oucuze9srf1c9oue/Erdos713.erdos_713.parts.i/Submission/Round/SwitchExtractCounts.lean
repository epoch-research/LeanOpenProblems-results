import Submission.Round.SwitchProducts

/-!
# Counting the exceptions when discarding rows

The separation bound uses only the two rows' original holes. For closure,
a retained input can fail either the distance test or the retained-output
test. Bijectivity of the product index bounds the second loss for *each*
left factor, without another averaging step.
-/

namespace Detour713.SwitchStability

open Finset PermRound
open scoped Classical
noncomputable section

variable {m : ℕ}

theorem row_separation (T : SwitchTable m) (a : Fin m) {i j : Fin m} (hij : i ≠ j) :
    m ≤ pd (normRow T a i) (normRow T a j) + rowHoles T i + rowHoles T j := by
  rw [pd_sum, rowHoles, rowHoles, ← sum_add_distrib, ← sum_add_distrib]
  calc
    m = ∑ _x : Fin m, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum; intro x _
      by_cases hi : (i,x) ∈ T.occupied
      · by_cases hj : (j,x) ∈ T.occupied
        · have hn : normRow T a i x ≠ normRow T a j x := hij ∘ normRow_column_inj T a hi hj
          simp [charge, holeAt, hi, hj, hn]
        · simp [holeAt, charge, hj]
      · simp [holeAt, charge, hi]; omega

/-- The number failing a cost threshold, without rounding the threshold to a fraction. -/
theorem cost_tail (w : Fin m → ℕ) (u : ℕ) :
    u * (univ.filter fun i ↦ u < w i).card ≤ ∑ i, w i := by
  let B := univ.filter fun i ↦ u < w i
  calc
    u * B.card = ∑ _i ∈ B, u := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ B, w i := sum_le_sum (fun _ hi ↦ le_of_lt (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Right inputs too far from their designated output for left input `i`
(before imposing any restrictions on membership of either index). -/
def farInputs (σ idx : Fin m → Perms m) (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j ↦ m < 100*pd (σ i * σ j) (σ (idx i j))

theorem few_farInputs (hm : 0 < m) (σ idx : Fin m → Perms m) {i : Fin m}
    (hi : 40000*productRow σ idx i ≤ m^2) : 400*(farInputs σ idx i).card ≤ m := by
  have hf : m*(farInputs σ idx i).card ≤ 100*productRow σ idx i := by
    simpa only [farInputs, productRow, ← mul_sum] using
      cost_tail (fun j ↦ 100*pd (σ i * σ j) (σ (idx i j))) m
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  calc
    m*(400*(farInputs σ idx i).card) = 400*(m*(farInputs σ idx i).card) := Nat.mul_left_comm ..
    _ ≤ 400*(100*productRow σ idx i) := Nat.mul_le_mul_left 400 hf
    _ ≤ m*m := by rw [← Nat.mul_assoc, ← pow_two]; exact hi

private theorem retained_mul (σ idx : Fin m → Perms m) (R : Finset (Fin m))
    (hR : 400*Rᶜ.card ≤ m) (hinj : Set.InjOn σ ↑R) (i : Fin m)
    (hi : 400*(farInputs σ idx i).card ≤ m) :
    let S := R.image σ
    99*S.card ≤ 100*(S.filter fun b ↦ ∃ c ∈ S, 100*pd (σ i * b) c ≤ m).card := by
  intro S
  let P := farInputs σ idx i
  let X := Rᶜ.map (idx i).symm.toEmbedding
  let U := R.filter fun j ↦ idx i j ∈ R ∧ 100*pd (σ i * σ j) (σ (idx i j)) ≤ m
  have cover : R ⊆ U ∪ P ∪ X := by
    intro j hj
    by_cases hk : idx i j ∈ R
    · by_cases hd : 100*pd (σ i * σ j) (σ (idx i j)) ≤ m
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,hk,hd⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hd⟩))
    · apply mem_union_right; simpa only [X, mem_map_equiv, Equiv.symm_symm, mem_compl] using hk
  have bound : R.card ≤ U.card + P.card + Rᶜ.card := calc
    _ ≤ (U ∪ P ∪ X).card := card_le_card cover
    _ ≤ (U ∪ P).card + X.card := card_union_le ..
    _ ≤ _ := by rw [show X.card = Rᶜ.card from card_map _]; exact Nat.add_le_add_right (card_union_le ..) _
  have sub : U.image σ ⊆ S.filter (fun b ↦ ∃ c ∈ S, 100*pd (σ i * b) c ≤ m) := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨hj,hk,hd⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image_of_mem _ hj, σ (idx i j), mem_image_of_mem _ hk, hd⟩
  have hsub := card_le_card sub
  have hU : U ⊆ R := filter_subset ..
  rw [card_image_of_injOn (hinj.mono (coe_subset.mpr hU))] at hsub
  have hcard : S.card = R.card := card_image_of_injOn hinj
  have htot : R.card + Rᶜ.card = m := (card_add_card_compl R).trans (Fintype.card_fin m)
  change 400*P.card ≤ m at hi
  omega

/-- Pass from indices to permutations after discarding. Both output witnesses
and successful right factors in the resulting `IsFamily` lie in `R.image σ`. -/
theorem family_of_retained (hm : 0 < m) (σ idx : Fin m → Perms m) (R : Finset (Fin m))
    (hR : 400*Rᶜ.card ≤ m)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 9*m ≤ 10*pd (σ i) (σ j))
    (hsq : ∀ i ∈ R, 100*squareErr (σ i) ≤ m)
    (hprod : ∀ i ∈ R, 40000*productRow σ idx i ≤ m^2) : IsFamily (R.image σ) := by
  have hinj : Set.InjOn σ ↑R := by
    intro i hi j hj he; by_contra hij
    have h := hsep i hi j hj hij
    rw [he, pd_self] at h; omega
  have hcard := card_image_of_injOn hinj
  have htot : R.card + Rᶜ.card = m := (card_add_card_compl R).trans (Fintype.card_fin m)
  constructor
  · omega
  · omega
  · intro p hp q hq hpq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact hsep i hi j hj (fun e ↦ hpq (congrArg σ e))
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hsq i hi
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact retained_mul σ idx R hR hinj i (few_farInputs hm σ idx (hprod i hi))

end
end Detour713.SwitchStability
