import Submission.Basic184

/-! A summable degree potential, monotone under taking subgraphs. At each
vertex losing a neighbor the drop dominates that vertex's current weight. -/
namespace EG184.Global
variable {V : Type*}

noncomputable def weight (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (1 + 1 / 10000 : ℝ)

theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

theorem weight_anti : Antitone weight := by
  intro a b hab
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact_mod_cast Nat.add_le_add_right hab 1

theorem weight_le_one (k : ℕ) : weight k ≤ 1 :=
  (weight_anti (Nat.zero_le k)).trans_eq (by simp [weight])

private theorem sum_weight : Summable weight := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (1 + 1 / 10000)).mpr (by norm_num)
  exact h.congr fun n => by simp [weight, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]

noncomputable def value (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, weight j

theorem value_mono : Monotone value := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun j _ _ => weight_nonneg j)

private theorem value_nonneg (k : ℕ) : 0 ≤ value k := Finset.sum_nonneg fun i _ => weight_nonneg i

private theorem value_step {i j : ℕ} (h : i < j) : value i + weight j ≤ value j := calc
  _ ≤ value i + weight i := by gcongr; exact weight_anti h.le
  _ = value (i+1) := (Finset.sum_range_succ ..).symm
  _ ≤ _ := value_mono h

noncomputable def pot (E : Finset (Sym2 V)) (U : Finset V) : ℝ :=
  ∑ x ∈ U, value (nb E U x).card

theorem pot_bound : ∃ M : ℕ, ∀ {V' : Type*} (U : Finset V') (E : Finset (Sym2 V')),
    pot E U ≤ (M : ℝ) * U.card := by
  obtain ⟨M, hM⟩ := exists_nat_ge (∑' j, weight j)
  refine ⟨M, fun U E => ?_⟩
  calc
    _ ≤ ∑ _x ∈ U, (M : ℝ) := Finset.sum_le_sum fun x _ =>
      (sum_weight.sum_le_tsum (Finset.range _) fun j _ => weight_nonneg j).trans hM
    _ = _ := by simp [mul_comm]

theorem nb_sub {E F : Finset (Sym2 V)} {U W : Finset V} (hE : F ⊆ E) (hW : W ⊆ U) (x : V) :
    nb F W x ⊆ nb E U x := by
  classical
  intro y hy; rcases Finset.mem_filter.mp hy with ⟨hy, he⟩
  exact Finset.mem_filter.mpr ⟨hW hy, hE he⟩

theorem pot_mono {E F : Finset (Sym2 V)} {U W : Finset V} (hE : F ⊆ E) (hW : W ⊆ U) :
    pot F W ≤ pot E U := calc
  _ ≤ ∑ x ∈ W, value (nb E U x).card := Finset.sum_le_sum fun x _ =>
    value_mono (Finset.card_le_card (nb_sub hE hW x))
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hW fun _ _ _ => value_nonneg _

open Classical in
theorem pot_delete {E B : Finset (Sym2 V)} {U A : Finset V} (onE : On E U) (hB : B ⊆ E)
    (hA : A ⊆ U) (htouch : ∀ x ∈ A, ∃ y, s(x,y) ∈ B) :
    pot (E \ B) U + (∑ x ∈ A, weight (nb E U x).card) ≤ pot E U := by
  classical
  have sub := nb_sub (Finset.sdiff_subset (s := E) (t := B)) (Finset.Subset.refl U)
  let δ := fun x => value (nb E U x).card - value (nb (E \ B) U x).card
  have hδ (x : V) : 0 ≤ δ x := sub_nonneg.mpr (value_mono (Finset.card_le_card (sub x)))
  have hsmall : ∀ x ∈ A, weight (nb E U x).card ≤ δ x := by
    intro x hx; obtain ⟨y, hy⟩ := htouch x hx
    have hin : y ∈ nb E U x := Finset.mem_filter.mpr ⟨(onE _ _ (hB hy)).2.1, hB hy⟩
    have hout : y ∉ nb (E \ B) U x := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 hy
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr ⟨sub x, fun eq => hout (eq ▸ hin)⟩)
    dsimp [δ]; linarith [value_step hlt]
  have hsum := (Finset.sum_le_sum hsmall).trans (Finset.sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => hδ x))
  simpa [δ, Finset.sum_sub_distrib, pot, le_sub_iff_add_le', add_comm] using hsum

end EG184.Global
