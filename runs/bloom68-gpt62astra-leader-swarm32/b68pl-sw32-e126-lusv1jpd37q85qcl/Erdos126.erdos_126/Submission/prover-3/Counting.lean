import Submission.Basic
/-! Combinatorial cardinality bounds from the signed kernel budgets. -/
namespace Erdos126
theorem cluster_mass_bound {κ α : Type*}
    (S : Finset κ) (B : Finset α) (w : κ → α → α → ℝ) {L T : ℝ} {p : κ}
    (hp : p ∈ S) (hB : B.Nonempty) (hL : 0 ≤ L)
    (hneg : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∑ q ∈ S, w q a b ≤ 0)
    (hdef : ∀ q ∈ S, -((B.card : ℝ) * L) ≤ ∑ t ∈ B.offDiag, w q t.1 t.2)
    (hpos : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → T ≤ w p a b) :
    ((B.card : ℝ) - 1) * T ≤ (S.card : ℝ) * L := by
  classical
  let g (q : κ) := ∑ t ∈ B.offDiag, w q t.1 t.2
  have hBnat : 0 < B.card := Finset.card_pos.mpr hB
  have hBreal : 0 < (B.card : ℝ) := by exact_mod_cast hBnat
  have htotal : (∑ q ∈ S, g q) ≤ 0 := by
    unfold g
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun t ht => by
      rcases Finset.mem_offDiag.1 ht with ⟨ha, hb, hab⟩
      exact hneg _ ha _ hb hab
  have hnonneg (q : κ) (hq : q ∈ S) : 0 ≤ g q + B.card * L := by
    dsimp [g]; linarith [hdef q hq]
  have hupper := Finset.single_le_sum hnonneg hp
  rw [Finset.sum_add_distrib] at hupper
  simp only [Finset.sum_const, nsmul_eq_mul] at hupper
  have hle : g p ≤ (S.card : ℝ) * (B.card * L) := by linarith [mul_nonneg hBreal.le hL]
  have hcard : (B.offDiag.card : ℝ) = (B.card : ℝ) * (B.card - 1 : ℝ) := by
    rw [Finset.offDiag_card, Nat.cast_sub (by nlinarith : B.card ≤ B.card * B.card)]
    push_cast; ring
  have hmin : (B.offDiag.card : ℝ) * T ≤ g p := by
    unfold g
    simp_rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t ht
    rcases Finset.mem_offDiag.1 ht with ⟨ha, hb, hab⟩
    exact hpos _ ha _ hb hab
  apply (mul_le_mul_iff_right₀ hBreal).mp
  rw [hcard] at hmin
  nlinarith
theorem cluster_card_bound {κ α : Type*}
    (S : Finset κ) (B : Finset α) (w : κ → α → α → ℝ) {L : ℝ} {p : κ}
    (hp : p ∈ S) (hL : 0 < L)
    (hneg : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∑ q ∈ S, w q a b ≤ 0)
    (hdef : ∀ q ∈ S, -((B.card : ℝ) * L) ≤ ∑ t ∈ B.offDiag, w q t.1 t.2)
    (hpos : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → L / (4 * (S.card : ℝ)) ≤ w p a b) :
    B.card ≤ 4 * S.card ^ 2 + 1 := by
  classical
  by_cases hB : B.Nonempty
  · have h := cluster_mass_bound S B w hp hB hL.le hneg hdef hpos
    have hs : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨p, hp⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    have h' : ((B.card : ℝ) - 1) ≤ 4 * (S.card : ℝ) ^ 2 := (mul_le_mul_iff_left₀ hL).1 (by nlinarith)
    exact_mod_cast (show (B.card : ℝ) ≤ 4 * (S.card : ℝ)^2 + 1 by linarith)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
theorem card_le_of_cluster_scaled {κ α : Type*} {S : Finset κ} {B : Finset α}
    (w : κ → α → α → ℝ) {p : κ} {H : ℝ}
    (hp : p ∈ S) (hH : 0 < H)
    (hdef : ∀ q ∈ S, -(B.card : ℝ) * H ≤ ∑ i ∈ B.offDiag, w q i.1 i.2)
    (hneg : ∀ i ∈ B.offDiag, ∑ q ∈ S, w q i.1 i.2 ≤ 0)
    (hpos : ∀ i ∈ B.offDiag, H ≤ 4 * (S.card : ℝ) * w p i.1 i.2) :
    B.card ≤ 4 * S.card ^ 2 + 1 := by
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨p, hp⟩
  apply cluster_card_bound S B w hp hH
  · intro a ha b hb hab
    exact hneg (a,b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
  · simpa only [neg_mul] using hdef
  · intro a ha b hb hab
    apply (div_le_iff₀ (by positivity)).2
    simpa only [mul_comm (w p a b)] using hpos (a,b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
theorem card_le_witness_fibers {α ι : Type*} {A : Finset α} {I : Finset ι}
    {P : ι → α → Prop} {m : ℕ}
    (hcover : ∀ a ∈ A, ∃ i ∈ I, P i a)
    (hbound : ∀ i ∈ I, ∀ B ⊆ A, B.Nonempty → (∀ b ∈ B, P i b) → B.card ≤ m) :
    A.card ≤ I.card * m := by
  classical
  let F (i : ι) := A.filter (P i)
  have hF (i : ι) (hi : i ∈ I) : (F i).card ≤ m := by
    by_cases h : (F i).Nonempty
    · exact hbound i hi _ (Finset.filter_subset ..) h (by intro b hb; exact (Finset.mem_filter.mp hb).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
  calc
    A.card ≤ (I.biUnion F).card := by
      apply Finset.card_le_card; intro a ha
      obtain ⟨i, hi, hia⟩ := hcover _ ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨ha, hia⟩⟩
    _ ≤ ∑ i ∈ I, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, m := Finset.sum_le_sum hF
    _ = I.card * m := by simp
theorem card_le_two_endpoint_fibers {α ι : Type*} {A : Finset α} (u v : α)
    {S : Finset ι} {P : α → ι → α → Prop} {m : ℕ}
    (hcover : ∀ a ∈ A, (∃ p ∈ S, P u p a) ∨ (∃ p ∈ S, P v p a))
    (hbound : ∀ b, b = u ∨ b = v → ∀ p ∈ S, ∀ B ⊆ A,
      B.Nonempty → (∀ a ∈ B, P b p a) → B.card ≤ m) :
    A.card ≤ 2 * S.card * m := by
  classical
  let I : Finset (α × ι) := ({u, v} : Finset α) ×ˢ S
  have hcov : ∀ a ∈ A, ∃ i ∈ I, P i.1 i.2 a := by
    intro a ha
    rcases hcover a ha with ⟨p, hp, hp'⟩ | ⟨p, hp, hp'⟩
    · exact ⟨(u,p), by simpa [I] using hp, hp'⟩
    · exact ⟨(v,p), by simpa [I] using hp, hp'⟩
  refine (card_le_witness_fibers (m:=m) hcov ?_).trans ?_
  · intro i hi
    have h' := Finset.mem_product.mp hi
    exact hbound i.1 (by simpa using h'.1) i.2 h'.2
  · dsimp [I]; rw [Finset.card_product]; gcongr; exact (Finset.card_insert_le u {v}).trans (by simp)
end Erdos126
