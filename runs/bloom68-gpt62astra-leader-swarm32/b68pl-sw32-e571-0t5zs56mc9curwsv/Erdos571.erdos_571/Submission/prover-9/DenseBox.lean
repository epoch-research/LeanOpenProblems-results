import FormalConjecturesUtil

/-! Finite Cartesian boxes in positive-density relations, via a one-coordinate dependent choice. -/

open Finset
open scoped Classical

namespace Erdos571.Box

universe u v

/-- A `1/C`-dense relation contains a set of `t` different column labels
with a `1/(2 C (4 C)^t)`-dense common neighbourhood, provided the
column set is large compared to `C` and `t`. No lower bound needed for rows. -/
theorem dense_common {X : Type u} {Y : Type v}
    (A : Finset X) (B : Finset Y) (p : X → Y → Prop) (t C : ℕ)
    (hC : 0 < C) (ha : 4*C*(t+1) ≤ A.card)
    (h : A.card * B.card ≤ C * ∑ y ∈ B, (A.filter (p · y)).card) :
    ∃ S ⊆ A, S.card = t ∧
      B.card ≤ (2*C*(4*C)^t) * (B.filter fun y ↦ ∀ x ∈ S, p x y).card := by
  classical
  let d (y : Y) := (A.filter (p · y)).card
  let D := B.filter fun y ↦ A.card ≤ 2*C*d y
  have hA : 0 < A.card := lt_of_lt_of_le (by positivity) ha
  have hD : B.card ≤ 2 * C * D.card := by
    have hsum : ∑ y ∈ B, (2*C)*d y ≤ (2*C)*A.card*D.card + A.card*B.card := by
      calc
        _ ≤ ∑ y ∈ B, ((if A.card ≤ 2*C*d y then (2*C)*A.card else 0) + A.card) := by
          apply sum_le_sum; intro y hy
          split_ifs with hy
          · have he : d y ≤ A.card := card_filter_le ..
            exact (Nat.mul_le_mul_left _ he).trans (by omega)
          · omega
        _ = _ := by simp [sum_add_distrib, ← sum_filter, D, mul_comm]
    rw [← mul_sum] at hsum
    change A.card*B.card ≤ C * ∑ y ∈ B, d y at h
    have hmul : A.card*B.card ≤ A.card*(2*C*D.card) := by nlinarith only [hsum,h]
    exact Nat.le_of_mul_le_mul_left hmul hA
  have aux (k : ℕ) (hk : k ≤ t) :
      ∃ S ⊆ A, S.card = k ∧ D.card ≤ (4*C)^k * (D.filter fun y ↦ ∀ x ∈ S, p x y).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨S,hS,hsc,he⟩ := ih (by omega)
      let E := D.filter fun y ↦ ∀ x ∈ S, p x y
      let U := A \ S
      have hu : U.Nonempty := by
        rw [← card_pos]; dsimp [U]; rw [card_sdiff_of_subset hS,hsc]
        have : t < 4*C*(t+1) := by nlinarith
        omega
      have good (y) (hy : y ∈ E) : A.card ≤ 4*C * (U.filter (p · y)).card := by
        have hdy : A.card ≤ 2*C*d y := (mem_filter.mp (mem_filter.mp hy).1).2
        have hremove : d y ≤ (U.filter (p · y)).card + k := by
          have hsub : A.filter (p · y) ⊆ (U.filter (p · y)) ∪ S := by
            intro x hx
            rw [mem_filter] at hx; by_cases h : x ∈ S <;> simp [U,h,hx]
          have hle := (card_le_card hsub).trans (card_union_le ..)
          simpa only [d,hsc] using hle
        nlinarith only [hdy,ha,Nat.mul_le_mul_left (2*C) hremove,Nat.mul_le_mul_left (4*C) hk]
      have hp : U.card*E.card ≤ 4*C * ∑ x ∈ U, (E.filter (p x)).card := by
        have hs := sum_le_sum (s := E) good
        simp only [sum_const, nsmul_eq_mul, ← mul_sum] at hs
        change E.card * A.card ≤ _ at hs
        rw [mul_comm E.card] at hs
        have hdouble : ∑ y ∈ E, (U.filter (p · y)).card = ∑ x ∈ U, (E.filter (p x)).card := by
          simpa [bipartiteAbove, bipartiteBelow] using
            (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := E) p).symm
        rw [hdouble] at hs
        exact (Nat.mul_le_mul_right _ (card_le_card (sdiff_subset : U ⊆ A))).trans hs
      have hin : ∃ x ∈ U, E.card ≤ 4*C * (E.filter (p x)).card := by
        apply exists_le_of_sum_le hu
        simpa [← mul_sum] using hp
      obtain ⟨x,hx,hxe⟩ := hin
      refine ⟨insert x S, insert_subset (mem_sdiff.mp hx).1 hS, ?_, ?_⟩
      · rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hsc]
      · have heq : D.filter (fun y ↦ ∀ z ∈ insert x S, p z y) = E.filter (p x) := by
          ext y; simp [E]; tauto
        rw [heq, pow_succ, mul_assoc]
        exact he.trans (Nat.mul_le_mul_left _ hxe)
  obtain ⟨S,hS,ht,he⟩ := aux t le_rfl
  refine ⟨S,hS,ht, ?_⟩
  have hmono : (D.filter fun y ↦ ∀ x ∈ S, p x y) ⊆ (B.filter fun y ↦ ∀ x ∈ S,p x y) :=
    filter_subset_filter _ (filter_subset _ _)
  rw [mul_assoc]
  exact hD.trans (Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ (card_le_card hmono))))

/-- A sufficient minimum size of each part for a box of side `t` in a `1/C`-dense relation. -/
def bound (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, C => max (4*C*(t+1)) (bound t k (2*C*(4*C)^t))

/-- A complete multipartite subhypergraph of given constant size in any positive-density
finite relation. The underlying types need not all have the same sizes. -/
theorem exists_box (t k C : ℕ) (hC : 0 < C) (α : Fin k → Type u) [∀ i, Fintype (α i)]
    (p : ((i : Fin k) → α i) → Prop) (hsize : ∀ i, bound t k C ≤ Fintype.card (α i))
    (hdens : Fintype.card ((i : Fin k) → α i) ≤ C * (univ.filter p).card) :
    ∃ A : (i : Fin k) → Finset (α i), (∀ i, (A i).card = t) ∧
      ∀ q, (∀ i, q i ∈ A i) → p q := by
  classical
  induction k generalizing C with
  | zero =>
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun q _ ↦ ?_⟩
    have hc : Fintype.card ((i : Fin 0) → α i) ≠ 0 := by simp
    have hp : (univ.filter p).Nonempty := by
      rw [← card_pos]; by_contra! hz
      rw [show (univ.filter p).card=0 by omega,mul_zero] at hdens
      omega
    obtain ⟨z,hz⟩ := hp
    simpa [Subsingleton.elim z q] using (mem_filter.mp hz).2
  | succ k ih =>
    let β := fun i : Fin k ↦ α i.succ
    let e := Fin.consEquiv α
    have split_card : Fintype.card (α 0) * Fintype.card ((i : Fin k) → β i) = Fintype.card ((i : Fin (k+1)) → α i) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr e
    have split_filter : (∑ y : (i : Fin k) → β i, (univ.filter (fun x : α 0 ↦ p (Fin.cons x y))).card)
        = (univ.filter p).card := by
      let f := fun z : ((i : Fin (k+1)) → α i) ↦ if p z then 1 else 0
      have h' := e.sum_comp f
      rw [Fintype.sum_prod_type_right] at h'
      simpa only [card_filter, f, e, Fin.consEquiv, β, Equiv.coe_fn_mk] using h'
    let R := fun (x : α 0) (y : (i : Fin k) → β i) ↦ p (Fin.cons x y)
    obtain ⟨S,-,hs,hprop⟩ := dense_common univ univ R t C hC
      (by simpa [card_univ] using (le_max_left _ _).trans (hsize 0))
      (by simpa only [R,card_univ,split_card,split_filter] using hdens)
    let P := fun y : ((i : Fin k) → β i) ↦ ∀ x ∈ S, p (Fin.cons x y)
    obtain ⟨T,hT,hP⟩ := ih (2*C*(4*C)^t) (by positivity) β P
      (fun i ↦ (le_max_right _ _).trans (hsize i.succ)) (by simpa [R,P,β] using hprop)
    refine ⟨Fin.cons S T, fun i ↦ ?_, fun q hq ↦ ?_⟩
    · cases i using Fin.cases <;> simp_all
    · have hpt : P (Fin.tail q) := hP _ (fun i ↦ hq i.succ)
      simpa only [Fin.cons_self_tail] using hpt (q 0) (hq 0)

end Erdos571.Box
