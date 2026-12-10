import Submission.PencilsCounts

/-! # Truncating the ordinary graph to a common pencil capacity

Each vertex keeps at most `M` neighbors. An edge survives if both endpoints keep it.
The total loss in directed edges is at most twice the one-sided spill. The latter
is controlled by the second moment and the *lower* edge bound alone.
-/
namespace E713.Pencils
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private lemma mem_N (G : SimpleGraph V) (x y : V) : y ∈ N G x ↔ G.Adj x y := G.mem_neighborFinset x y

abbrev spill (G : SimpleGraph V) (M : ℕ) := ∑ a, ((N G a).card - M)

lemma spill_bound (G : SimpleGraph V) (M : ℕ) :
    (spill G M)^2 + Fintype.card V*(2*M*mass G) ≤
    Fintype.card V*((Fintype.card V)^2 + mass G + excess G 1 + Fintype.card V*M^2) := by
  have hv (d : ℕ) : (d-M)^2 + 2*M*d ≤ d^2 + M^2 := by
    rcases le_total d M with hd|hd
    · rw [Nat.sub_eq_zero_of_le hd]; obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hd; ring_nf; omega
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hd; simp; ring_nf; omega
  have su := sum_le_sum (s := univ) fun a _ => hv (N G a).card
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at su
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℕ)) (fun a => (N G a).card - M)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, card_univ] at cs
  have sc := Nat.mul_le_mul_left (Fintype.card V) (su.trans (Nat.add_le_add_right (upperMoment G) _))
  unfold spill mass; nlinarith only [cs,sc]

lemma excess_subgraph {B G : SimpleGraph V} (sub : B ≤ G) : excess B 1 ≤ excess G 1 := by
  have nb (x) : N B x ⊆ N G x := fun y hy => (G.mem_neighborFinset x y).mpr (sub ((mem_N B x y).mp hy))
  unfold excess; gcongr with x _ y _
  split_ifs
  · rfl
  · exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter (nb _) (nb _))) _

/-- Trimming never introduces incidences, and keeps the same vertex set. -/
theorem trim (G : SimpleGraph V) (M : ℕ) : ∃ B : SimpleGraph V, B ≤ G ∧ (∀ x, (N B x).card ≤ M) ∧
    deficit B M + mass G ≤ Fintype.card V*M + 2*spill G M := by
  classical
  choose A sub card using fun x => exists_subset_card_eq (min_le_left (N G x).card M)
  let B : SimpleGraph V := {
    Adj x y := y ∈ A x ∧ x ∈ A y
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => (G.mem_neighborFinset x x).mp (sub x h.1) |>.ne rfl⟩ }
  have inc : B ≤ G := fun x y h => (G.mem_neighborFinset x y).mp (sub x h.1)
  have bd (x) : (N B x).card ≤ M := calc
    _ ≤ (A x).card := card_le_card (show N B x ⊆ A x from fun y hy => ((mem_N B x y).mp hy).1)
    _ ≤ _ := (card x).le.trans (min_le_right _ _)
  let cut (x y : V) : ℕ := if y ∈ N G x \ A x then 1 else 0
  have cut_row (x) : ∑ y, cut x y = (N G x).card - M := by
    simp only [cut, sum_boole, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (sub x), card x]
    change (N G x).card - min (N G x).card M = _; omega
  let touch (H : SimpleGraph V) (x y : V) : ℕ := if H.Adj x y then 1 else 0
  have flag (x y) : touch G x y ≤ touch B x y + cut x y + cut y x := by
    by_cases ha : G.Adj x y
    · by_cases hb : y ∈ A x <;> by_cases hc : x ∈ A y <;> simp [touch, B, cut, N, ha, ha.symm, hb, hc]
    · simp [touch, ha]
  have total := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => flag x y
  have bits (H : SimpleGraph V) (x) : (∑ y, touch H x y) = (N H x).card := by
    simpa [touch] using (sum_neighbors H x (fun _ => 1)).symm
  have rev : (∑ x, ∑ y, cut y x) = ∑ x, ∑ y, cut x y := sum_comm
  simp only [sum_add_distrib, bits, rev, cut_row] at total
  have df : deficit B M + mass B = Fintype.card V*M := by
    unfold deficit mass; rw [← sum_add_distrib]; simp only [Nat.sub_add_cancel (bd _), sum_const, card_univ, smul_eq_mul]
  refine ⟨B,inc,bd,?_⟩
  unfold mass deficit at *; unfold spill; omega

end
end E713.Pencils
