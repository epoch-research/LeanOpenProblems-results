import Submission.Proof713.Latin713.Basic

/-! Column completions used for approximate closure. Row labels are embedded in `X`;
any spare labels are assigned (not necessarily distinct) actual rows. A completed
column is a permutation of `X`, but need only agree with the rows on retained cells. -/

namespace Erdos713.Latin.RowClosure
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X : Type*} [Fintype X]

/-- Real-valued indicator of a bad event. -/
def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

lemma flag_le_two {P A B : Prop} (h : ¬A → ¬B → ¬P) :
    flag P ≤ flag A + flag B := by
  by_cases a : A <;> by_cases b : B <;> by_cases p : P <;> norm_num [flag, *] at *

lemma flag_le_three {P A B D : Prop} (h : ¬A → ¬B → ¬D → ¬P) :
    flag P ≤ flag A + flag B + flag D := by
  by_cases a : A <;> by_cases b : B <;> by_cases d : D <;> by_cases p : P <;>
    norm_num [flag, *] at *

lemma avg_mono {f g : X → ℝ} (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  expect_le_expect fun i _ => h i

lemma avg_le [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  expect_le univ_nonempty fun i _ => h i

lemma avg_perm (e : Equiv.Perm X) (f : X → ℝ) : (𝔼 i, f (e i)) = 𝔼 i, f i :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma avg_flag (P : X → Prop) [DecidablePred P] :
    (𝔼 i, flag (P i)) = ((univ.filter P).card : ℝ) / Fintype.card X := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    (∑ i : X, flag (P i)) = ∑ i : X, (if P i then 1 else (0 : ℝ)) := by
      apply sum_congr rfl
      intro i _; by_cases hi : P i <;> simp [flag, hi]
    _ = _ := sum_boole _ _

lemma hd_eq_avg (p q : Equiv.Perm X) : hd p q = 𝔼 x, flag (p x ≠ q x) := by
  rw [avg_flag, hd, hammingDist]

lemma hd_le_one [Nonempty X] (p q : Equiv.Perm X) : hd p q ≤ 1 := by
  rw [hd_eq_avg]; exact avg_le fun _ => flag_le_one _

lemma avg_missing_le [Nonempty X] {θ : ℝ} (A : Finset X)
    (h : (1 - θ) * (Fintype.card X : ℝ) ≤ A.card) : (𝔼 i, flag (i ∉ A)) ≤ θ := by
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hset : (univ.filter fun i => i ∉ A) = Aᶜ := by ext i; simp
  rw [avg_flag, hset, card_compl, Nat.cast_sub (card_le_univ A), div_le_iff₀ hn]
  linarith

variable {θ : ℝ} {R : RowSystem X θ}

structure Columns (R : RowSystem X θ) where
  label : ↥R.S ↪ X
  row : X → ↥R.S
  row_label : Function.LeftInverse row label
  col : X → Equiv.Perm X
  col_filled : ∀ x (s : ↥R.S), x ∈ R.filled s.val → col x (label s) = s.val x

/-- Within each column the old cells form a partial bijection, hence extend to
an actual permutation. No consistency among these extensions is assumed. -/
theorem columns_exist (R : RowSystem X θ) (hne : R.S.Nonempty) : Nonempty (Columns R) := by
  classical
  let _ : Nonempty (↥R.S) := hne.to_subtype
  obtain ⟨e⟩ : Nonempty (↥R.S ↪ X) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using R.size_hi)
  have H (x : X) : ∃ c : Equiv.Perm X, ∀ s : ↥R.S, x ∈ R.filled s.val → c (e s) = s.val x := by
    let A := {s : ↥R.S // x ∈ R.filled s.val}
    obtain ⟨c, hc⟩ := Equiv.Perm.exists_extending_pair (fun a : A => e a.val)
      (fun a : A => a.val.val x) (fun _ _ h => Subtype.ext (e.injective h))
      (fun a b h => Subtype.ext <| Subtype.ext <| R.latin _ a.val.property _ b.val.property x
        a.property b.property h)
    exact ⟨c, fun s hs => hc ⟨s, hs⟩⟩
  exact ⟨⟨e, Function.invFun e, Function.leftInverse_invFun e.injective, fun x => (H x).choose,
    fun x => (H x).choose_spec⟩⟩

namespace Columns

variable (C : Columns R)

abbrev perm (i : X) : Equiv.Perm X := (C.row i).val

def hole (x i : X) : ℝ := flag (C.col x i ≠ C.perm i x)

/-- The proportion of discrepancies includes the spare labels as well as holes
in the actual rows; each contribution is at most `θ`. -/
lemma hole_avg [Nonempty X] (hθ0 : 0 ≤ θ) : (𝔼 x, 𝔼 i, C.hole x i) ≤ 2 * θ := by
  let A := univ.map C.label
  have hA : A.card = R.S.card := by simp [A]
  have per (i : X) : (𝔼 x, C.hole x i) ≤ θ + flag (i ∉ A) := by
    by_cases hi : i ∈ A
    · obtain ⟨s, _, rfl⟩ := mem_map.mp hi
      have point (x : X) : C.hole x (C.label s) ≤ flag (x ∉ R.filled s.val) := by
        by_cases hx : x ∈ R.filled s.val
        · simp [hole, perm, C.col_filled x s hx, C.row_label s, flag, hx]
        · simpa only [hole, flag, if_pos hx] using (flag_le_one (C.col x (C.label s) ≠ C.perm (C.label s) x))
      simpa only [flag, if_neg (not_not_intro hi), add_zero] using
        (avg_mono point).trans (avg_missing_le _ (R.full _ s.property))
    · have h := avg_le (f := fun x => C.hole x i) (fun x => flag_le_one _)
      rw [flag, if_pos hi]
      linarith
  calc
    (𝔼 x, 𝔼 i, C.hole x i) = 𝔼 i, 𝔼 x, C.hole x i := expect_comm _ _ _
    _ ≤ 𝔼 i, (θ + flag (i ∉ A)) := avg_mono per
    _ = θ + 𝔼 i, flag (i ∉ A) := by rw [expect_add_distrib, Fintype.expect_const]
    _ ≤ 2 * θ := by
      have h := avg_missing_le A (hA ▸ R.size_lo)
      linarith

end Columns
end
end Erdos713.Latin.RowClosure
