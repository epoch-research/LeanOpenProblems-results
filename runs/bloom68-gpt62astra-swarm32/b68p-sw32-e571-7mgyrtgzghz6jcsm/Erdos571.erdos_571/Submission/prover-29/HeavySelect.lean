import FormalConjecturesUtil

/-! Counting for the heavy-path dichotomy: restrict paths to one fixed vertex in
position one, then project to a dense relation between the first and last vertices. -/
namespace Erdos571.HeavySelect
open Finset
open scoped Classical

lemma fixed_middle {V A : Type*} [Fintype V] (P : Finset A) (refv : A → V) (h m : ℕ)
    (hdense : Fintype.card V * m < h * P.card) :
    ∃ w : V, m < h * (P.filter (fun p => refv p = w)).card := by
  classical
  by_contra! hh
  have hb : P.card = ∑ w : V, (P.filter (fun p => refv p = w)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (refv p))
  have hu : (∑ w : V, h * (P.filter (fun p => refv p = w)).card) ≤ ∑ _ : V, m :=
    Finset.sum_le_sum (fun w _ => hh w)
  rw [← Finset.mul_sum, ← hb] at hu
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact hdense.not_ge (by simpa using hu)

lemma count_rel {A Xv Yv : Type*} (P : Finset A) (X : Finset Xv) (Y : Finset Yv)
    (start : A → Xv) (stop : A → Yv) (R : Xv → Yv → Prop) (B : ℕ)
    (hXP : ∀ p ∈ P, start p ∈ X) (hYP : ∀ p ∈ P, stop p ∈ Y)
    (hRP : ∀ p ∈ P, R (start p) (stop p))
    (hB : ∀ x ∈ X, ∀ y ∈ Y, (P.filter (fun p => start p = x ∧ stop p = y)).card ≤ B) :
    P.card ≤ B * (∑ y ∈ Y, (X.filter fun x => R x y).card) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (s := P) (t := Y) (f := stop) hYP, Finset.mul_sum]
  refine Finset.sum_le_sum <| fun y hy => ?_
  let T := P.filter (fun p => stop p = y)
  let C := X.filter (fun x => R x y)
  have hmaps : ∀ p ∈ T, start p ∈ C := by
    intro p hp
    have hm : p ∈ P ∧ stop p = y := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hXP p hm.1, hm.2 ▸ hRP p hm.1⟩
  change T.card ≤ B * C.card
  rw [Finset.card_eq_sum_card_fiberwise (s := T) (t := C) (f := start) hmaps]
  have hh : ∀ x ∈ C, (T.filter (fun p => start p = x)).card ≤ B := by
    intro x hx
    have hx' : x ∈ X := (Finset.mem_filter.mp hx).1
    convert hB x hx' y hy using 1
    simp only [T, Finset.filter_filter, and_comm]
  calc
    ∑ x ∈ C, (T.filter fun p => start p = x).card ≤ ∑ _x ∈ C, B := Finset.sum_le_sum hh
    _ = B * C.card := by simp [mul_comm]

lemma rich_pairs_of_mass {A V : Type*} [Fintype V] (P : Finset A)
    (fstv midv lastv : A → V) (X Y : V → Finset V) (R : V → V → Prop) (K d j h B : ℕ)
    (hj : 0 < j) (hlarge : Fintype.card V * d ^ j < h * P.card)
    (hX : ∀ p ∈ P, fstv p ∈ X (midv p)) (hY : ∀ p ∈ P, lastv p ∈ Y (midv p))
    (hR : ∀ p ∈ P, R (fstv p) (lastv p))
    (hmult : ∀ w, ∀ x ∈ X w, ∀ y ∈ Y w,
      ((P.filter (fun p => midv p = w)).filter (fun p => fstv p = x ∧ lastv p = y)).card ≤ B) :
    ∃ w : V, (K*d) * (K*d)^(j-1) ≤ (K^j * h * B) *
      (∑ y ∈ Y w, ((X w).filter fun x => R x y).card) := by
  classical
  obtain ⟨w, hw⟩ := fixed_middle P midv h (d^j) hlarge
  let T := P.filter (fun p => midv p = w)
  have hmem {p} (hp : p ∈ T) : p ∈ P ∧ midv p = w := Finset.mem_filter.mp hp
  have hc := count_rel T (X w) (Y w) fstv lastv R B
    (fun p hp => (hmem hp).2 ▸ hX p (hmem hp).1)
    (fun p hp => (hmem hp).2 ▸ hY p (hmem hp).1)
    (fun p hp => hR p (hmem hp).1) (hmult w)
  refine ⟨w, ?_⟩
  trans K^j * (d^j)
  · rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hj]
  · calc
      K ^ j * d ^ j ≤ K ^ j * (h * T.card) := Nat.mul_le_mul_left _ hw.le
      _ ≤ K ^ j * (h * (B * ∑ y ∈ Y w, ((X w).filter fun x => R x y).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
      _ = _ := by ac_rfl

end Erdos571.HeavySelect
