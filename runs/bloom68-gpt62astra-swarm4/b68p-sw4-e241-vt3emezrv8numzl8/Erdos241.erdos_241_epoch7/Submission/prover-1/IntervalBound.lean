import FormalConjecturesUtil

/-! A nonsharp interval bound for Erdős problem 241. -/
namespace Erdos241.IntervalCounting
open Finset
private def ind (N x y z : ℕ) : ℕ :=
  if 1 + z ≤ x + y ∧ x + y ≤ N + z then 1 else 0

private lemma ind_sym (N x y z : ℕ) : ind N x y z = ind N y x z := by
  simp [ind, Nat.add_comm x y]

private def countS (N : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ind N x y z

private def rad (N a : ℕ) : ℤ := |2 * (a : ℤ) - ((N : ℤ) + 1)|

private lemma three_ind (N a b c : ℕ)
    (hb : b ∈ Icc 1 N) (hc : c ∈ Icc 1 N)
    (hb' : rad N a ≤ rad N b) (hc' : rad N a ≤ rad N c) :
    1 + (if (N+1 ≤ 2*b ↔ N+1 ≤ 2*c) then 1 else 0) ≤
      ind N a b c + ind N c a b + ind N b c a := by
  simp only [mem_Icc] at hb hc
  simp only [ind, rad, abs_le] at *
  by_cases he : (N:ℤ)+1 ≤ 2*(b:ℤ)
  · rw [abs_of_nonneg (by omega : 0 ≤ 2*(b:ℤ)-(N+1))] at hb'
    by_cases hf : (N:ℤ)+1 ≤ 2*(c:ℤ)
    · rw [abs_of_nonneg (by omega : 0 ≤ 2*(c:ℤ)-(N+1))] at hc'
      split_ifs <;> omega
    · rw [abs_of_nonpos (by omega : 2*(c:ℤ)-(N+1) ≤ 0)] at hc'
      split_ifs <;> omega
  · rw [abs_of_nonpos (by omega : 2*(b:ℤ)-(N+1) ≤ 0)] at hb'
    by_cases hf : (N:ℤ)+1 ≤ 2*(c:ℤ)
    · rw [abs_of_nonneg (by omega : 0 ≤ 2*(c:ℤ)-(N+1))] at hc'
      split_ifs <;> omega
    · rw [abs_of_nonpos (by omega : 2*(c:ℤ)-(N+1) ≤ 0)] at hc'
      split_ifs <;> omega

private lemma agreement {α : Type*} (A : Finset α) (P : α → Prop) [DecidablePred P] :
    A.card^2 ≤ 2 * (∑ i ∈ A, ∑ j ∈ A, (if (P i ↔ P j) then 1 else 0 : ℕ)) := by
  classical
  set h := (A.filter P).card with hh
  set l := (A.filter (fun j => ¬ P j)).card with hl
  have hsum : h+l=A.card := A.card_filter_add_card_filter_not P
  have ha : ∀ i, (∑ j ∈ A, (if P i ↔ P j then 1 else 0 : ℕ)) = (if P i then h else l) := by
    intro i
    by_cases hpi : P i
    · simp [hpi, hh]
    · rw [if_neg hpi, hl, card_filter]; congr 1; funext j; by_cases hj : P j <;> simp [hpi, hj]
  simp_rw [ha]
  rw [Finset.sum_ite, ← hsum]
  simp [← hh, ← hl, sq]
  zify
  nlinarith [sq_nonneg ((h:ℤ)-l)]

private lemma incr (N : ℕ) (B : Finset ℕ) (a : ℕ) (ha : a ∉ B) (hB : B ⊆ Icc 1 N)
    (hm : ∀ b ∈ B, rad N a ≤ rad N b) :
    2 * countS N B + 3*B.card^2 ≤ 2*countS N (insert a B) := by
  let P := fun x : ℕ => N+1 ≤ 2*x
  have h := agreement B P
  have hh : (∑ b ∈ B, ∑ c ∈ B, (1 + (if P b ↔ P c then 1 else 0 : ℕ))) ≤
      ∑ b ∈ B, ∑ c ∈ B, (ind N a b c + ind N c a b + ind N b c a) := by
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro c hc
    exact three_ind N a b c (hB hb) (hB hc) (hm b hb) (hm c hc)
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one] at hh
  rw [sum_comm (f := fun b c => ind N c a b)] at hh
  simp only [countS, sum_insert ha, sum_add_distrib, sq] at *
  omega

private lemma countS_lower {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    A.card^3 ≤ 2*countS N A + 2*A.card^2 := by
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases h : A.Nonempty
  · obtain ⟨a, ha, hmin⟩ := A.exists_min_image (rad N) h
    have hs := erase_subset a A
    have hh := ih (A.erase a) (erase_ssubset ha) (hs.trans hA)
    have hh' := incr N (A.erase a) a (by simp) (hs.trans hA) (fun b hb => hmin b (hs hb))
    rw [insert_erase ha] at hh'
    have e : A.card = (A.erase a).card + 1 := by simpa [ha] using (card_erase_add_one ha).symm
    rw [e]
    nlinarith
  · simp [not_nonempty_iff_eq_empty.mp h, countS]

/-- Unique sums for multisets of length three. -/
abbrev Unique (A : Finset ℕ) :=
  ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂

private lemma signed_unique {A : Finset ℕ} (H : Unique A) {x y z x' y' z' : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A) (hz' : z' ∈ A)
    (h1 : z ≠ x) (h2 : z ≠ y) (eqn : x+y+z'=x'+y'+z) :
    z = z' ∧ ((x=x' ∧ y=y') ∨ (x=y' ∧ y=x')) := by
  have he := H ({x}+{y}+{z'}) ({x'}+{y'}+{z}) (by simp) (by simp)
    (by simpa using And.intro hx (And.intro hy hz'))
    (by simpa using And.intro hx' (And.intro hy' hz)) (by simpa [Nat.add_assoc] using eqn)
  have hz₀ : z ∈ ({x}+{y}+{z'} : Multiset ℕ) := he ▸ (by simp)
  simp at hz₀
  have hz₂ : z=z' := by tauto
  refine ⟨hz₂, ?_⟩
  subst z'
  have hc := add_right_cancel he
  have hx₀ : x ∈ ({x'}+{y'} : Multiset ℕ) := hc ▸ (by simp)
  simp at hx₀; omega

private abbrev Good (N : ℕ) (t : ℕ × ℕ × ℕ) :=
  1 + t.2.2 ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ N + t.2.2

private lemma countS_upper {N : ℕ} (A : Finset ℕ) (H : Unique A) :
    countS N A ≤ 2*N + 2*A.card^2 := by
  classical
  let T := ((A ×ˢ (A ×ˢ A)).filter (Good N))
  have hT : T.card = countS N A := by
    simp only [T, card_filter, sum_product, countS, Good, ind]
  let P := fun t : ℕ × ℕ × ℕ => t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
  have h1 : (T.filter P).card ≤ 2*N := by
    let π := fun (t : ℕ × ℕ × ℕ) => (t.1 + t.2.1 - t.2.2, decide (t.1 ≤ t.2.1))
    have hu : (T.filter P).card ≤ ((Icc 1 N) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn π
      · rintro ⟨x, y, z⟩ ht
        simp only [P, T, mem_coe, mem_filter, Good, mem_product] at ht
        simp only [π, mem_coe, mem_product, mem_Icc, mem_univ, and_true]
        omega
      · rintro ⟨x, y, z⟩ hxyz ⟨x', y', z'⟩ hxyz' he
        simp only [P, T, mem_coe, mem_filter, Good, mem_product] at hxyz hxyz'
        simp only [π, Prod.mk.injEq, decide_eq_decide] at he
        obtain ⟨⟨⟨hx, hy, hz⟩, hz0, hz1⟩, hn1, hn2⟩ := hxyz
        obtain ⟨⟨⟨hx', hy', hz'⟩, hz0', hz1'⟩, -, -⟩ := hxyz'
        obtain ⟨he1, he2⟩ := signed_unique H hx hy hz hx' hy' hz' hn1 hn2 (by omega)
        simp only [Prod.mk.injEq]; omega
    simpa [mul_comm] using hu
  have h2 : (T.filter (fun t => ¬P t)).card ≤ 2*A.card^2 := by
    let π := fun (t : ℕ × ℕ × ℕ) => ((t.1, t.2.1), decide (t.2.2 = t.1))
    have hu : (T.filter (fun t => ¬ P t)).card ≤ ((A ×ˢ A) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn π
      · rintro ⟨x, y, z⟩ ht
        simp only [P, T, mem_coe, mem_filter, mem_product] at ht
        simp [π, ht]; tauto
      · rintro ⟨x, y, z⟩ hxyz ⟨x', y', z'⟩ hxyz' he
        simp only [P, mem_coe, mem_filter, not_and_or, ne_eq, not_not] at hxyz hxyz'
        simp only [π, Prod.mk.injEq, decide_eq_decide] at he
        simp only [Prod.mk.injEq]; omega
    simpa [mul_comm, sq] using hu
  rw [← hT, ← T.card_filter_add_card_filter_not P]
  exact Nat.add_le_add h1 h2

/-- Interval estimate for a set with unique three-term multiset sums. -/
theorem card_cube_bound {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (H : Unique A) :
    A.card^3 ≤ 4*N + 6*A.card^2 := by
  have hl := countS_lower A hA
  have hu := countS_upper (N := N) A H
  omega

end Erdos241.IntervalCounting
