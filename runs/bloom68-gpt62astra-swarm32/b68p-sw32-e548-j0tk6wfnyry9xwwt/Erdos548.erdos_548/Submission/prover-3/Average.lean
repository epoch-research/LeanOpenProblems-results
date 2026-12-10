import FormalConjecturesUtil

/-! Uniformly rank-averaged expectation of a function on subsets of a finite set. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos548.Average

variable {α : Type*}

def avg (X : Finset α) (f : Finset α → ℚ) : ℚ :=
  (f X + ∑ x ∈ X.attach, avg (X.erase x.1) f) / (X.card + 1)
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem x.2

lemma eqn (X : Finset α) (f : Finset α → ℚ) :
    ((X.card : ℚ) + 1) * avg X f = f X + ∑ x ∈ X, avg (X.erase x) f := by
  conv_lhs => rw [avg]
  rw [Finset.sum_attach (f := fun x ↦ avg (X.erase x) f)]
  field_simp

lemma le (X : Finset α) {f g : Finset α → ℚ}
    (hg : ∀ S ⊆ X, f S ≤ g S) : avg X f ≤ avg X g := by
  apply le_of_mul_le_mul_left (a := (X.card : ℚ) + 1) _ (by positivity)
  rw [eqn, eqn]
  exact add_le_add (hg X Subset.rfl) <| Finset.sum_le_sum fun x hx ↦
    le (X.erase x) fun S hS ↦ hg S (hS.trans (erase_subset _ _))
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

lemma const (X : Finset α) (c : ℚ) : avg X (fun _ ↦ c) = c := by
  have h := eqn X (fun _ ↦ c)
  have h' : (∑ x ∈ X, avg (X.erase x) (fun _ ↦ c)) = (X.card : ℚ) * c := by
    calc
      _ = ∑ _x ∈ X, c := Finset.sum_congr rfl (fun x hx ↦ const (X.erase x) c)
      _ = _ := by simp
  rw [h'] at h
  apply (mul_left_cancel₀ (a := (X.card : ℚ)+1) (by positivity))
  linarith
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

private lemma sum_pairs {R : Type*} [AddCommMonoid R] (X : Finset α) (p : α → α → R) :
    (∑ x ∈ X, ∑ y ∈ X.erase x, p x y) = ∑ y ∈ X, ∑ x ∈ X.erase y, p x y := by
  simp only [←Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro x hx
  simp [ne_comm]

lemma pivot (X : Finset α) (f : Finset α → ℚ) :
    (∑ v ∈ X, (avg (X.erase v) (fun S ↦ f (insert v S)) - avg (X.erase v) f)) = f X - f ∅ := by
  by_cases h0 : X = ∅
  · simp [h0]
  have hpos : (0 : ℚ) < X.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  apply mul_left_cancel₀ (ne_of_gt hpos)
  rw [Finset.mul_sum]
  have localEq (v : α) (hv : v∈X) :
      (X.card : ℚ) * (avg (X.erase v) (fun S ↦ f (insert v S)) - avg (X.erase v) f) =
        f X - f (X.erase v) + ∑ u ∈ X.erase v, (avg ((X.erase u).erase v) (fun S ↦ f (insert v S)) - avg ((X.erase u).erase v) f) := by
    have hc : ((X.erase v).card : ℚ) + 1 = X.card := by
      exact_mod_cast Finset.card_erase_add_one hv
    rw [mul_sub, ←hc, eqn, eqn, Finset.insert_erase hv, Finset.sum_sub_distrib]
    simp only [Finset.erase_right_comm (a := v)]
    ring
  rw [Finset.sum_congr rfl localEq, Finset.sum_add_distrib, sum_pairs]
  have hi : (∑ u ∈ X, ∑ v ∈ X.erase u, (avg ((X.erase u).erase v) (fun S ↦ f (insert v S)) - avg ((X.erase u).erase v) f)) = ∑ u ∈ X, (f (X.erase u) - f ∅) :=
    Finset.sum_congr rfl fun u hu ↦ pivot (X.erase u) f
  rw [hi, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp; ring
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem hu

lemma reverse_eqn (X : Finset α) (f : Finset α → ℚ) :
    ((X.card : ℚ) + 1) * avg X f = f ∅ + ∑ v ∈ X, avg (X.erase v) (fun S ↦ f (insert v S)) := by
  have h := pivot X f
  rw [sum_sub_distrib] at h
  linarith [eqn X f]

def bad (P : Finset α → Prop) (S : Finset α) : ℚ := if P S then 0 else 1

def tau (X : Finset α) (P : Finset α → Prop) : ℚ := avg X (bad P)

lemma anti (X : Finset α) {P R : Finset α → Prop}
    (h : ∀ S ⊆ X, P S → R S) : tau X R ≤ tau X P := by
  apply le; intro S hS
  by_cases hp : P S
  · simp [bad, hp, h S hS hp]
  · simp [bad, hp]; split <;> norm_num

lemma tau_ge_zero (X : Finset α) (P : Finset α → Prop) : 0 ≤ tau X P := by
  rw [←const X 0]; apply le
  intro S _; simp [bad]; split <;> norm_num

lemma merge (X : Finset α) (P Q R : Finset α → Prop)
    (hg : ∀ S ⊆ X, ∀ A ⊆ S, P A → Q (S \ A) → R S) :
    tau X R ≤ tau X P + tau X Q := by
  by_cases hE : P ∅
  · have hh : tau X R ≤ tau X Q := anti X <| fun S hs hq ↦
      hg S hs ∅ (empty_subset _) hE (by simpa using hq)
    linarith [tau_ge_zero X P]
  · apply le_of_mul_le_mul_left (a := (X.card : ℚ) + 1) _ (by positivity)
    simp only [tau, mul_add, reverse_eqn X (bad R), reverse_eqn X (bad P), eqn X (bad Q)]
    have htop : bad R ∅ ≤ bad P ∅ + bad Q X := by
      simp [bad, hE]; split <;> split <;> norm_num
    have hsum (v) (hv : v∈X) :
        avg (X.erase v) (fun S ↦ bad R (insert v S)) ≤
          avg (X.erase v) (fun S ↦ bad P (insert v S)) + avg (X.erase v) (bad Q) := by
      apply merge (X.erase v) (fun A ↦ P (insert v A)) Q (fun S ↦ R (insert v S))
      intro S hS A hA hp hq
      have hvn : v ∉ S := fun h ↦ (Finset.notMem_erase _ _) (hS h)
      have hSD : insert v S \ insert v A = S \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; aesop
      exact hg (insert v S) (insert_subset hv (hS.trans (erase_subset _ _))) (insert v A)
        (Finset.insert_subset_insert _ hA) hp (hSD ▸ hq)
    have hsum' := sum_le_sum hsum
    rw [sum_add_distrib] at hsum'
    linarith
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

lemma tau_true (X : Finset α) (P : Finset α → Prop)
    (h : ∀ S ⊆ X, P S) : tau X P = 0 := by
  apply le_antisymm _ (tau_ge_zero X P)
  rw [←const X 0]; apply le
  intro S hS; simp [bad, h S hS]

lemma tau_false (X : Finset α) (P : Finset α → Prop)
    (h : ∀ S ⊆ X, ¬P S) : tau X P = 1 := by
  rw [←const X 1]; apply le_antisymm <;> apply le <;> intro S hS <;> simp [bad, h S hS]

lemma tau_piv (X : Finset α) (P : Finset α → Prop) :
    (∑ v ∈ X, (tau (X.erase v) P - tau (X.erase v) (fun S ↦ P (insert v S)))) ≤ 1 := by
  have h := pivot X (bad P)
  simp only [tau, Finset.sum_sub_distrib] at *
  have hE : bad P ∅ ≤ 1 := by simp [bad]; split <;> norm_num
  have hX : 0 ≤ bad P X := by simp [bad]; split <;> norm_num
  change (∑ v ∈ X, avg (X.erase v) (bad P)) - (∑ v ∈ X, avg (X.erase v) (fun S ↦ bad P (insert v S))) ≤ 1
  linarith

end Erdos548.Average
