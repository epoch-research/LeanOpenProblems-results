import Submission.DonorTable
import Submission.MinoritySelect

/-! Quantitative exclusion and simultaneous thin selection for the capped donor tables. -/

namespace Erdos184.DonorSelect
open Finset
open scoped BigOperators Classical

variable {V Q : Type*} [Fintype Q]

/-- On the eligible set the tiny tables have zero incidence. The other tables are
normalized by their own sizes; `z` is the reciprocal of the entry bound. -/
private theorem thin_tables (s : Finset V) (F : Q → Finset (Sym2 V)) (z t : ℕ)
    (hz : 0 < z) (hs : 10000 ≤ s.card) (hdim : Fintype.card Q * 10000 ≤ z)
    (htiny : ∀ q, (F q).card ≤ t → ∀ x ∈ s, degree (F q) x = 0)
    (hbig : ∀ q, t < (F q).card → ∀ x ∈ s, degree (F q) x * z ≤ (F q).card) :
    ∃ A ⊆ s, s.card ≤ 16 * A.card ∧ ∀ q, 16 * (touched (F q) A).card ≤ 3 * (F q).card := by
  classical
  let w (x : V) (q : Q) : ℝ := if t < (F q).card then (degree (F q) x : ℝ) / (F q).card else 0
  have hcol (u : Finset V) (q : Q) (hq : t < (F q).card) :
      (∑ x ∈ u, w x q) = ((∑ x ∈ u, degree (F q) x : ℕ) : ℝ) / (F q).card := by
    simp only [w, if_pos hq, Nat.cast_sum, Finset.sum_div]
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hmR (q : Q) (hq : t < (F q).card) : (0 : ℝ) < (F q).card := by
    exact_mod_cast (Nat.zero_lt_of_lt hq)
  have h₁ : ∀ x ∈ s, ∀ q, w x q ≤ 1 / (z : ℝ) := by
    intro x hx q
    by_cases hq : t < (F q).card
    · simp only [w, if_pos hq, div_le_div_iff₀ (hmR q hq) hzR, one_mul]
      exact_mod_cast hbig q hq x hx
    · simp only [w, if_neg hq]; positivity
  have h₂ : ∀ q, ∑ x ∈ s, w x q ≤ 2 := by
    intro q; by_cases hq : t < (F q).card
    · rw [hcol s q hq, div_le_iff₀ (hmR q hq)]
      exact_mod_cast degree_sum_le (F q) s
    · simp [w, hq]
  have hsR : (s.card : ℝ)⁻¹ ≤ 1 / 10000 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hdimR : (Fintype.card Q : ℝ) * (1 / (z : ℝ)) ≤ 1 / 10000 := by
    rw [mul_one_div, div_le_div_iff₀ hzR (by norm_num), one_mul]; exact_mod_cast hdim
  obtain ⟨A,hA,hcard,hcols⟩ := MinoritySelect.exists_minority s
    (card_pos.mp (by omega)) w (1 / (z : ℝ)) (by positivity) (fun x _ q ↦ by
      dsimp only [w]; split <;> positivity) h₁ h₂ (by linarith only [hsR, hdimR])
  refine ⟨A,hA,hcard,fun q ↦ (Nat.mul_le_mul_left 16 (touched_card_le (F q) A)).trans ?_⟩
  by_cases hq : t < (F q).card
  · have hw := hcols q
    rw [hcol A q hq, div_le_div_iff₀ (hmR q hq) (by norm_num)] at hw
    rw [Nat.mul_comm 16]; exact_mod_cast hw
  · rw [sum_eq_zero fun x hx ↦ htiny q (le_of_not_gt hq) x (hA hx)]; simp

/-- Absorb a single coefficient and compare the exponents without expanding powers. -/
private lemma absorb {L c a b : ℕ} (hL : 0 < L) (hc : c ≤ L) (hab : a + 1 ≤ b) :
    c * L^a ≤ L^b := calc
  _ ≤ L * L^a := Nat.mul_le_mul_right _ hc
  _ = L^(a+1) := (pow_succ' L a).symm
  _ ≤ _ := Nat.pow_le_pow_right hL hab

/-- Discard at most half of `sel` and apply the selector to the rest. No bound on
the degrees outside the selected set is needed for this step. -/
theorem select_tables [Fintype V] (sel : Finset V) (F : Q → Finset (Sym2 V))
    {L n : ℕ} (hL : 10000 ≤ L) (hlo : L^10000 ≤ n) (hhi : n ≤ L^10001)
    (hQ : Fintype.card Q ≤ L^8) (hsel : n ≤ 16 * sel.card)
    (hsize : ∀ q, (F q).card ≤ 8 * n) :
    ∃ A ⊆ sel, sel.card ≤ 32 * A.card ∧
      (∀ q, ∀ x ∈ A, degree (F q) x < L^5100) ∧
      ∀ q, 16 * (touched (F q) A).card ≤ 3 * (F q).card := by
  classical
  have hpos : 0 < L := by omega
  let X := univ.biUnion fun q ↦ bad (F q) (L^5100) (L^7000)
  let s := sel \ X
  have hbad (q : Q) : (bad (F q) (L^5100) (L^7000)).card ≤ 2 * L^7000 := by
    apply bad_card_le _ (pow_pos hpos _)
    calc
      _ ≤ 16 * n := by have := hsize q; omega
      _ ≤ 16 * L^10001 := Nat.mul_le_mul_left _ hhi
      _ ≤ L^(5100+7000) := absorb hpos (by omega) (by decide)
      _ = _ := pow_add L _ _
  have hX : X.card ≤ Fintype.card Q * (2 * L^7000) := by
    simpa only [card_univ] using card_biUnion_le_card_mul univ _ _ (fun q _ ↦ hbad q)
  have hcost : 32 * X.card ≤ n := calc
    _ ≤ 32 * (L^8 * (2 * L^7000)) := Nat.mul_le_mul_left 32 (hX.trans (Nat.mul_le_mul_right _ hQ))
    _ = 64 * L^(8+7000) := by rw [pow_add]; change _ = (32 * 2) * _; ac_rfl
    _ ≤ L^10000 := absorb hpos (by omega) (by decide)
    _ ≤ n := hlo
  have hdiff : sel.card ≤ s.card + X.card := card_le_card_sdiff_add_card
  have hhalf : sel.card ≤ 2 * s.card := by omega
  have hmin : 32 * L ≤ L^10000 := by
    simpa only [pow_one] using (absorb (a := 1) (b := 10000) (c := 32) hpos (by omega) (by decide))
  have hs : 10000 ≤ s.card := by omega
  have hgood (q : Q) {x : V} (hx : x ∈ s) : x ∉ bad (F q) (L^5100) (L^7000) :=
    fun h ↦ (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨q, mem_univ q, h⟩)
  have hfresh (q : Q) {x : V} (hx : x ∈ s) : degree (F q) x < L^5100 :=
    lt_of_not_ge fun h ↦ hgood q hx (mem_bad.mpr (Or.inl h))
  obtain ⟨A,hA,hcard,hcols⟩ := thin_tables s F (L^1800) (L^7000) (pow_pos hpos _) hs
    (calc
      _ ≤ L^8 * 10000 := Nat.mul_le_mul_right _ hQ
      _ = 10000 * L^8 := Nat.mul_comm ..
      _ ≤ _ := absorb hpos hL (by decide))
    (fun q hq x hx ↦ Nat.eq_zero_of_not_pos fun h ↦ hgood q hx (mem_bad.mpr (Or.inr ⟨hq,h⟩)))
    (fun q hq x hx ↦ calc
      _ ≤ L^5100 * L^1800 := Nat.mul_le_mul_right _ (hfresh q hx).le
      _ = L^(5100+1800) := (pow_add L _ _).symm
      _ ≤ L^7000 := pow_le_pow_right₀ (show 1 ≤ L from hpos) (by decide)
      _ ≤ _ := hq.le)
  exact ⟨A,fun _ hx ↦ (mem_sdiff.mp (hA hx)).1, by omega, fun q _ hx ↦ hfresh q (hA hx), hcols⟩

end Erdos184.DonorSelect
