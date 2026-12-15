import Submission.Bits

/-!
# Coding and finding boxes in bit cubes

Encode a word by adjoining one binary digit at a time. For the density
statement we regard each block of bits as a single letter, and look for
a product of two-element sets of letters.
-/

namespace Erdos172.Cube
open Finset

/-- Each new coordinate is the low bit of the new code. -/
theorem coding (B : Type) [Fintype B] : ∃ e : Word B → ℕ, Flat e ∧ Function.Injective e := by
  classical
  have aux (s : Finset B) : ∃ e : Word B → ℕ, Flat e ∧
      ∀ a b, e a = e b → ∀ i ∈ s, a i = b i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 0, ?_, by simp⟩
      intro a _
      exact Linear.const _
    | insert i s _ ih =>
      obtain ⟨e, he, h⟩ := ih
      refine ⟨fun a ↦ (if a i then 1 else 0) + 2 * e a, ?_, ?_⟩
      · intro a ha
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_mul]
        exact (ha i).add ((he a ha).smul _)
      · intro a b hab j hj
        have h' : a i = b i ∧ e a = e b := by
          cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hab ⊢ <;> omega
        rcases mem_insert.mp hj with rfl | hj
        · exact h'.1
        · exact h a b h'.2 j hj
  obtain ⟨e, he, h⟩ := aux univ
  exact ⟨e, he, fun a b hab ↦ funext fun i ↦ h a b hab i (mem_univ i)⟩

open scoped BigOperators
namespace Box

open Classical in
private noncomputable def hit (p : Prop) : ℝ := if p then 1 else 0

private lemma hit_mul (p q : Prop) : hit p * hit q = hit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hit, hp, hq]

/-- The mean density of an intersection of two slices is at least the square
of the density. The pairs of identical indices cost at most `1 / card X`. -/
private lemma slices {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {δ : ℝ} (hδ : 0 < δ) (hX : 1 / (Fintype.card X : ℝ) < δ ^ 2 / 2)
    (P : X → Y → Prop) (hP : δ ≤ 𝔼 x, 𝔼 y, hit (P x y)) :
    ∃ x z : X, x ≠ z ∧ δ ^ 2 / 2 ≤ 𝔼 y, hit (P x y ∧ P z y) := by
  classical
  have lower : δ ^ 2 ≤ 𝔼 x, 𝔼 z, 𝔼 y, hit (P x y ∧ P z y) := by
    rw [expect_comm] at hP
    calc
      δ ^ 2 ≤ (𝔼 y, 𝔼 x, hit (P x y)) ^ 2 := pow_le_pow_left₀ hδ.le hP _
      _ ≤ 𝔼 y, (𝔼 x, hit (P x y)) ^ 2 := by
        simp only [expect_eq_sum_div_card]
        exact sum_div_card_sq_le_sum_sq_div_card
      _ = 𝔼 y, 𝔼 x, 𝔼 z, hit (P x y ∧ P z y) := by
        simp_rw [sq, Fintype.expect_mul_expect, hit_mul]
      _ = _ := by
        rw [expect_comm]
        exact expect_congr rfl fun _ _ ↦ expect_comm ..
  by_contra! bad
  have upper (x : X) : (𝔼 z, 𝔼 y, hit (P x y ∧ P z y)) ≤ δ ^ 2 / 2 + 1 / Fintype.card X := by
    calc
      _ ≤ 𝔼 z : X, (δ ^ 2 / 2 + if x = z then 1 else 0) := by
        refine expect_le_expect fun z _ ↦ ?_
        split_ifs with hxz
        · refine expect_le univ_nonempty fun y _ ↦ ?_
          unfold hit
          split <;> linarith [sq_nonneg δ]
        · rw [add_zero]
          exact (bad x z hxz).le
      _ = _ := by
        rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
          Fintype.sum_ite_eq]
  have := lower.trans (expect_le univ_nonempty fun x _ ↦ upper x)
  linarith

/-- A dense set of tuples contains two independent choices per coordinate
once the alphabet is sufficiently large. -/
private lemma box (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ (X : Type) [Fintype X] [Nonempty X], N < Fintype.card X →
      ∀ P : (Fin n → X) → Prop, δ ≤ 𝔼 u, hit (P u) →
        ∃ t : Fin n → Bool → X, (∀ i, Function.Injective (t i)) ∧
          ∀ b : Word (Fin n), P (fun i ↦ t i (b i)) := by
  induction n generalizing δ with
  | zero =>
    refine ⟨0, ?_⟩
    intro X _ _ _ P hP
    obtain ⟨u, -, hu⟩ := exists_lt_of_lt_expect univ_nonempty (hδ.trans_le hP)
    have hu' : P u := by
      by_contra hn
      simp [hit, hn] at hu
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun b ↦ ?_⟩
    exact (congrArg P (Subsingleton.elim u _)).mp hu'
  | succ n ih =>
    have hp : 0 < δ ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := ih _ hp
    refine ⟨max N (1 / (δ ^ 2 / 2)), ?_⟩
    intro X _ _ hX P hP
    obtain ⟨hN', hc⟩ := max_lt_iff.mp hX
    have hc' : 1 / (Fintype.card X : ℝ) < δ ^ 2 / 2 :=
      (one_div_lt (by positivity) hp).mpr hc
    let e := Fin.consEquiv (n := n) (fun _ ↦ X)
    have h : δ ≤ 𝔼 x, 𝔼 u, hit (P (e (x, u))) := by
      rw [← expect_product', univ_product_univ]
      exact hP.trans_eq (Fintype.expect_equiv e _ (fun v ↦ hit (P v)) (fun _ ↦ rfl)).symm
    obtain ⟨x, z, hxz, hQ⟩ := slices hδ hc' (fun x u ↦ P (e (x, u))) h
    obtain ⟨t, ht, htP⟩ := hN X hN' (fun u ↦ P (e (x, u)) ∧ P (e (z, u))) hQ
    let T : Fin (n + 1) → Bool → X := Fin.cons (fun c ↦ cond c x z) t
    refine ⟨T, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro a b hab
        cases a <;> cases b <;> simp [T, hxz, hxz.symm] at hab ⊢
      | succ i => simpa only [T, Fin.cons_succ] using ht i
    · intro b
      let u := fun i : Fin n ↦ t i (b i.succ)
      have he : (fun i ↦ T i (b i)) = e (cond (b 0) x z, u) := by
        funext i
        cases i using Fin.cases <;> simp [T, e, u]
      rw [he]
      have hu := htP (fun i ↦ b i.succ)
      cases b 0
      · exact hu.2
      · exact hu.1

/-- Every Boolean function of a single bit is affine on that bit. -/
private lemma linear_bit {a : Finset ℕ → Bool} (ha : Linear (fun v ↦ val (a v)))
    (p : Bool → Bool) : Linear (fun v ↦ val (p (a v))) := by
  have h : (fun v ↦ val (p (a v))) =
      fun v ↦ val (p false) + (val (p true) - val (p false)) * val (a v) := by
    funext v
    cases a v <;> simp [val]
  rw [h]
  exact (Linear.const _).add (ha.smul _)

end Box

open Classical in
/-- In a sufficiently enlarged cube, every dense set contains a copy of
our original cube given by two distinct block words along each axis. -/
theorem dense (B : Type) [Fintype B] (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ S : Finset (Word (B × Fin m)),
      δ * (Fintype.card (Word (B × Fin m)) : ℝ) ≤ S.card →
      ∃ f : Word B → Word (B × Fin m), (∀ a, f a ∈ S) ∧
       (∀ a b i, (∀ j, f a (i,j) = f b (i,j)) ↔ a i = b i) ∧
       ∀ {g : Word (B × Fin m) → ℕ}, Flat g → Flat (fun a ↦ g (f a)) := by
  obtain ⟨N, hN⟩ := Box.box (Fintype.card B) δ hδ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt N (by norm_num : (1 : ℝ) < 2)
  have hc : N < (Fintype.card (Word (Fin m)) : ℝ) := by
    simpa [Word, Fintype.card_fun] using hm
  refine ⟨m, ?_⟩
  intro S hS
  let e := Fintype.equivFin B
  let E := (e.symm.arrowCongr (Equiv.refl (Word (Fin m)))).trans (Equiv.curry B (Fin m) Bool).symm
  have h : δ ≤ 𝔼 u, Box.hit (E u ∈ S) := by
    rw [Fintype.expect_equiv E _ (fun w ↦ if w ∈ S then (1 : ℝ) else 0)
        (fun _ ↦ by unfold Box.hit; congr 1),
      Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity), sum_boole,
      filter_mem_eq_inter, univ_inter]
    exact hS
  obtain ⟨t, ht, hbox⟩ := hN (Word (Fin m)) hc (fun u ↦ E u ∈ S) h
  let f (a : Word B) (ij : B × Fin m) := t (e ij.1) (a ij.1) ij.2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a
    have he : f a = E (fun k ↦ t k (a (e.symm k))) := by
      funext ⟨i, j⟩
      change t (e i) (a i) j = t (e i) (a (e.symm (e i))) j
      rw [e.symm_apply_apply]
    rw [he]
    exact hbox (fun k ↦ a (e.symm k))
  · intro a b i
    exact ⟨fun hab ↦ ht (e i) (funext hab),
      fun hab j ↦ congrArg (fun c ↦ t (e i) c j) hab⟩
  · intro g hg a ha
    apply hg (fun v ↦ f (a v))
    rintro ⟨i, j⟩
    exact Box.linear_bit (ha i) (fun c ↦ t (e i) c j)

end Erdos172.Cube
