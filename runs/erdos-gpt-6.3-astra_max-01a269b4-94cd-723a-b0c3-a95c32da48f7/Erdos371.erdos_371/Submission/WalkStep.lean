import Submission.WalkSetup

/-!
# One step of the walk

A fresh label pays its normalized reciprocal, an old label with a new residue
pays at most `1/L`, and an exact match is counted by the old potential.
At the arrival vertex, spread controls all matches except at the step's own
label, for which we use the row bound.
-/

noncomputable section
namespace ET
open Finset Walk

namespace WS

variable {P : Finset ℕ} {L : ℕ} {l : History}

lemma sum_budget {α : Type*} {s : Finset α} {B : ℝ} (hB : 0 ≤ B) (hL : 0 < (L : ℝ))
    (hc : s.card ≤ L) : (∑ _a ∈ s, B / (L : ℝ)) ≤ B := by
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (div_nonneg hB hL.le)).trans_eq
    (mul_div_cancel₀ B hL.ne')

lemma fee_nonneg {H : ℝ} (hH : 0 ≤ H) (l : History) : 0 ≤ fee H l := by
  unfold fee
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ by positivity)

/-- The fee changes only for a new pair, with an extra factor for a new label. -/
lemma fee_cons (H : ℝ) (l : History) (p r : ℕ) :
    fee H ((p, r) :: l) = fee H l * (if (p, r) ∈ l then 1 else
      if p ∈ labels l then 1 / (p : ℝ) else 1 / H * (1 / (p : ℝ))) := by
  have he : labels ((p, r) :: l) = insert p (labels l) := by
    simp only [labels, List.toFinset_cons, image_insert]
  rw [fee, he, List.toFinset_cons, fee]
  by_cases ha : (p, r) ∈ l
  · have hs : p ∈ labels l := mem_image_of_mem Prod.fst (List.mem_toFinset.mpr ha)
    rw [insert_eq_of_mem hs, insert_eq_of_mem (List.mem_toFinset.mpr ha), if_pos ha, mul_one]
  have ha' : (p, r) ∉ l.toFinset := mt List.mem_toFinset.mp ha
  rw [prod_insert ha', if_neg ha]
  by_cases hs : p ∈ labels l
  · rw [insert_eq_of_mem hs, if_pos hs]
    ac_rfl
  rw [card_insert_of_notMem hs, pow_succ, if_neg hs]
  ac_rfl

/-- After summing the fees, only the exact matches need the old potential. -/
lemma sum_fee_le (hp : ∀ p ∈ P, Nat.Prime p) (hH : 1 ≤ mass P) (hL : ∀ p ∈ P, L ≤ p)
    (hl : l.length < L) (x : ℕ) :
    (∑ p ∈ P, fee (mass P) ((p, x % p) :: l)) ≤ fee (mass P) l * (2 * potential P l x) := by
  have hH₀ := lt_of_lt_of_le zero_lt_one hH
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hl)
  have hf := fee_nonneg hH₀.le l
  calc
    _ ≤ ∑ p ∈ P, fee (mass P) l * (1 / mass P * (1 / (p : ℝ)) +
        (if p ∈ labels l then 1 / (L : ℝ) else 0) + (if (p, x % p) ∈ l then 1 else 0)) := by
      refine sum_le_sum fun p hpp ↦ ?_
      rw [fee_cons]
      refine mul_le_mul_of_nonneg_left ?_ hf
      have hnew := mul_pos (one_div_pos.mpr hH₀)
        (one_div_pos.mpr (Nat.cast_pos.mpr (hp p hpp).pos))
      by_cases ha : (p, x % p) ∈ l
      · simp only [if_pos ha]
        exact le_add_of_nonneg_left (by positivity)
      simp only [if_neg ha, add_zero]
      by_cases hs : p ∈ labels l
      · simp only [if_pos hs]
        exact (one_div_le_one_div_of_le hL₀ (Nat.cast_le.mpr (hL p hpp))).trans
          (le_add_of_nonneg_left hnew.le)
      simp [hs]
    _ ≤ _ := by
      have h₁ : (∑ p ∈ P, 1 / mass P * (1 / (p : ℝ))) = 1 := by
        rw [← mul_sum, ← mass, one_div_mul_cancel hH₀.ne']
      have h₂ : (∑ p ∈ P, if p ∈ labels l then 1 / (L : ℝ) else 0) ≤ 1 := by
        rw [← sum_filter]
        apply sum_budget zero_le_one hL₀
        calc
          _ ≤ (labels l).card := card_le_card fun _ h ↦ (mem_filter.mp h).2
          _ ≤ l.toFinset.card := card_image_le
          _ ≤ l.length := List.toFinset_card_le l
          _ ≤ L := hl.le
      have h₃ : 0 ≤ ∑ p ∈ P, if (p, x % p) ∈ l then (1 : ℝ) else 0 := by positivity
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, h₁, potential]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₂, h₃]) hf

/-- Pay one unit for the base and one for the label `p`. Each remaining
match comes from a distinct pair in the old history. -/
lemma potential_cons_le (hv : Valid P l) {p : ℕ} (hpp : p ∈ P) (r x : ℕ) :
    potential P ((p, r) :: l) x ≤ 2 +
      ∑ a ∈ l.toFinset with a.1 ≠ p, if x % a.1 = a.2 then (1 : ℝ) else 0 := by
  have ht : ∀ a ∈ l.toFinset.filter (·.1 ≠ p), a.1 ∈ P.erase p := by
    intro a ha
    obtain ⟨ha, hne⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨hne, (hv a (List.mem_toFinset.mp ha)).1⟩
  rw [potential, ← add_sum_erase _ _ hpp, ← add_assoc,
    ← sum_fiberwise_of_maps_to (g := Prod.fst) ht]
  refine add_le_add ?_ (sum_le_sum fun s hs ↦ ?_)
  · split <;> norm_num
  · split
    next hm =>
      have hne := (mem_erase.mp hs).1
      have hmem : (s, x % s) ∈ l := (List.mem_cons.mp hm).resolve_left
        fun he ↦ hne (congrArg Prod.fst he)
      have ha : (s, x % s) ∈ (l.toFinset.filter (·.1 ≠ p)).filter (·.1 = s) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hne⟩, rfl⟩
      refine le_trans ?_ (single_le_sum (fun _ _ ↦ by positivity) ha)
      simp
    next => positivity

variable {V : Type*} [Fintype V] {pos : V → ℕ} {w : V → ℕ → V → ℝ} {B : ℝ}

/-- For fixed `p`, the old pairs with a different label cost at most `B/L` each. -/
lemma sum_potential_le (hB : 0 < B) (hr : Rows P pos w B L) (hv : Valid P l)
    (hl : l.length < L) (i : V) {p : ℕ} (hpp : p ∈ P) (r : ℕ) :
    (∑ j, w i p j * potential P ((p, r) :: l) (pos j)) ≤ 3 * B := by
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hl)
  let t := l.toFinset.filter (·.1 ≠ p)
  have hc : t.card ≤ L := (card_filter_le _ _).trans ((List.toFinset_card_le l).trans hl.le)
  calc
    _ ≤ ∑ j, w i p j * (2 + ∑ a ∈ t, if pos j % a.1 = a.2 then (1 : ℝ) else 0) :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (potential_cons_le hv hpp r (pos j))
        (hr.nonneg i p hpp j)
    _ = (∑ j, w i p j) * 2 + ∑ a ∈ t, ∑ j with pos j % a.1 = a.2, w i p j := by
      simp only [mul_add, mul_sum, sum_add_distrib, sum_mul, mul_ite, mul_one, mul_zero,
        sum_filter]
      rw [sum_comm]
    _ ≤ B * 2 + ∑ _a ∈ t, B / (L : ℝ) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (hr.row i p hpp) (by norm_num))
        (sum_le_sum fun a ha ↦ ?_)
      obtain ⟨ha, hne⟩ := mem_filter.mp ha
      exact (le_div_iff₀' hL₀).mpr (hr.spread i p hpp a.1
        (hv a (List.mem_toFinset.mp ha)).1 hne a.2)
    _ ≤ B * 2 + B := add_le_add le_rfl (sum_budget hB.le hL₀ hc)
    _ = 3 * B := by ring

end WS

namespace Walk

/-- The fee times the potential grows by at most a factor `6 * B` in one step. -/
theorem step_bound {V : Type*} [Fintype V] {P : Finset ℕ} {pos : V → ℕ}
    {w : V → ℕ → V → ℝ} {B : ℝ} {L : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hH : 1 ≤ mass P) (hL : ∀ p ∈ P, L ≤ p) (hB : 0 < B)
    (hr : Rows P pos w B L) {l : History} (hv : Valid P l) (hl : l.length < L) (i : V) :
    (∑ p ∈ P, ∑ j, w i p j * (fee (mass P) ((p, pos i % p) :: l) *
      potential P ((p, pos i % p) :: l) (pos j))) ≤
      6 * B * (fee (mass P) l * potential P l (pos i)) := by
  calc
    _ ≤ ∑ p ∈ P, fee (mass P) ((p, pos i % p) :: l) * (3 * B) := by
      refine sum_le_sum fun p hpp ↦ ?_
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
        (WS.sum_potential_le hB hr hv hl i hpp (pos i % p))
        (WS.fee_nonneg (zero_le_one.trans hH) _))
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ ≤ fee (mass P) l * (2 * potential P l (pos i)) * (3 * B) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (WS.sum_fee_le hp hH hL hl (pos i)) (by positivity)
    _ = _ := by ring

end Walk
end ET
