import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Finite grid bounds for polynomial tests on labeled witnesses

A witness contributes only when its label's polynomial is *nonzero* and
vanishes on its coordinate tuple. Count first by label, then by tuple:
Schwartz–Zippel bounds the number of tuples and the joint fiber cap bounds
how many actual witnesses can realize each tuple on that label.
-/

namespace Erdos104.Sampling

open Finset MvPolynomial

/-- Integer form of Schwartz–Zippel for a grid with at least one coordinate.
There is no nonemptiness assumption on the scalar range. -/
theorem grid_root_card_le {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (V : Finset K) (p : MvPolynomial (Fin (m + 1)) K) (hp : p ≠ 0) :
    ((Fintype.piFinset fun _ : Fin (m + 1) => V).filter fun z => eval z p = 0).card ≤
      p.totalDegree * V.card ^ m := by
  obtain rfl | hV := V.eq_empty_or_nonempty
  · simp
  have hv : 0 < (V.card : ℚ≥0) := Nat.cast_pos.mpr hV.card_pos
  have h := schwartz_zippel_totalDegree hp V
  rw [div_le_div_iff₀ (pow_pos hv _) hv, pow_succ, ← mul_assoc,
    mul_le_mul_iff_left₀ hv] at h
  exact_mod_cast h

/-- The test polynomial can vary over the attained labels; labels with zero
polynomial contribute nothing. The cap is on `(label, tuple)` fibers of `S`,
not on the tuple fibers of an ambient product. -/
theorem fiber_grid_bound {α β K : Type*} [Field K] [DecidableEq α] [DecidableEq β]
    [DecidableEq K] {m : ℕ} (S : Finset α) (lab : α → β) (u : α → Fin (m + 1) → K)
    (V : Finset K) (P : β → MvPolynomial (Fin (m + 1)) K) (d L : ℕ)
    (hu : ∀ a ∈ S, ∀ j, u a j ∈ V) (hd : ∀ b ∈ S.image lab, (P b).totalDegree ≤ d)
    (hcap : ∀ b z, (S.filter fun a => lab a = b ∧ u a = z).card ≤ L) :
    (S.filter fun a => P (lab a) ≠ 0 ∧ eval (u a) (P (lab a)) = 0).card ≤
      (S.image lab).card * L * d * V.card ^ m := by
  let W := S.filter fun a => P (lab a) ≠ 0 ∧ eval (u a) (P (lab a)) = 0
  let Z (b : β) := (Fintype.piFinset fun _ : Fin (m + 1) => V).filter fun z =>
    P b ≠ 0 ∧ eval z (P b) = 0
  have hW {a : α} (ha : a ∈ W) : a ∈ S ∧ P (lab a) ≠ 0 ∧ eval (u a) (P (lab a)) = 0 :=
    mem_filter.mp ha
  have hZ (b : β) (hb : b ∈ S.image lab) : (Z b).card ≤ d * V.card ^ m := by
    by_cases hp : P b = 0
    · simp [Z, hp]
    simpa [Z, hp] using (grid_root_card_le V (P b) hp).trans (Nat.mul_le_mul_right _ (hd b hb))
  calc
    W.card ≤ (L * (d * V.card ^ m)) * (S.image lab).card := by
      apply card_le_mul_card_image_of_maps_to (f := lab) (fun a ha => mem_image_of_mem lab (hW ha).1)
      intro b hb
      calc
        _ ≤ L * (Z b).card := by
          apply card_le_mul_card_image_of_maps_to (f := u)
          · intro a ha
            obtain ⟨ha, hab⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hu a (hW ha).1), hab ▸ (hW ha).2⟩
          · intro z _
            refine (card_le_card ?_).trans (hcap b z)
            intro a ha
            obtain ⟨ha, haz⟩ := mem_filter.mp ha
            obtain ⟨ha, hab⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨(hW ha).1, hab, haz⟩
        _ ≤ L * (d * V.card ^ m) := Nat.mul_le_mul_left _ (hZ b hb)
    _ = _ := by ac_rfl

variable {α β K : Type*} [Field K] [DecidableEq α] [DecidableEq β] [DecidableEq K] {m : ℕ}

/-- No labels, with the guard retained for a possibly zero fixed polynomial. -/
theorem grid_bound_guarded (S : Finset α) (u : α → Fin (m + 1) → K) (V : Finset K)
    (p : MvPolynomial (Fin (m + 1)) K) (d L : ℕ)
    (hu : ∀ a ∈ S, ∀ j, u a j ∈ V) (hd : p.totalDegree ≤ d)
    (hcap : ∀ z, (S.filter fun a => u a = z).card ≤ L) :
    (S.filter fun a => p ≠ 0 ∧ eval (u a) p = 0).card ≤ L * d * V.card ^ m := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  simpa [image_const hS] using
    fiber_grid_bound S (fun _ => ()) u V (fun _ => p) d L hu (fun _ _ => hd)
      (fun b z => by cases b; simpa using hcap z)

/-- Every witness is tested against the same nonzero base polynomial. -/
theorem grid_bound (S : Finset α) (u : α → Fin (m + 1) → K) (V : Finset K)
    (p : MvPolynomial (Fin (m + 1)) K) (d L : ℕ)
    (hu : ∀ a ∈ S, ∀ j, u a j ∈ V) (hp : p ≠ 0) (hd : p.totalDegree ≤ d)
    (hcap : ∀ z, (S.filter fun a => u a = z).card ≤ L) :
    (S.filter fun a => eval (u a) p = 0).card ≤ L * d * V.card ^ m := by
  simpa [hp] using grid_bound_guarded S u V p d L hu hd hcap

/-- Side-length form: the union of all coordinate ranges has size at most `C * N`.
All dependence on the role arrays is absorbed into that one cardinality bound. -/
theorem fiber_grid_bound_of_card_le_mul (S : Finset α) (lab : α → β)
    (u : α → Fin (m + 1) → K) (V : Finset K) (P : β → MvPolynomial (Fin (m + 1)) K)
    (d L C N : ℕ) (hu : ∀ a ∈ S, ∀ j, u a j ∈ V)
    (hd : ∀ b ∈ S.image lab, (P b).totalDegree ≤ d)
    (hcap : ∀ b z, (S.filter fun a => lab a = b ∧ u a = z).card ≤ L) (hV : V.card ≤ C * N) :
    (S.filter fun a => P (lab a) ≠ 0 ∧ eval (u a) (P (lab a)) = 0).card ≤
      (S.image lab).card * L * d * (C * N) ^ m :=
  (fiber_grid_bound S lab u V P d L hu hd hcap).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV m))

/-- Two role ranges (for example, the `x` and `y` scalar lists) of size at most
`N` each suffice. The lists need not be disjoint and the role may repeat. -/
theorem fiber_grid_bound_two_ranges (S : Finset α) (lab : α → β)
    (u : α → Fin (m + 1) → K) (X Y : Finset K) (P : β → MvPolynomial (Fin (m + 1)) K)
    (d L N : ℕ) (hu : ∀ a ∈ S, ∀ j, u a j ∈ X ∨ u a j ∈ Y)
    (hd : ∀ b ∈ S.image lab, (P b).totalDegree ≤ d)
    (hcap : ∀ b z, (S.filter fun a => lab a = b ∧ u a = z).card ≤ L)
    (hX : X.card ≤ N) (hY : Y.card ≤ N) :
    (S.filter fun a => P (lab a) ≠ 0 ∧ eval (u a) (P (lab a)) = 0).card ≤
      (S.image lab).card * L * d * (2 * N) ^ m := by
  apply fiber_grid_bound_of_card_le_mul S lab u (X ∪ Y) P d L 2 N
    (fun a ha j => mem_union.mpr (hu a ha j)) hd hcap
  simpa only [two_mul] using (card_union_le X Y).trans (Nat.add_le_add hX hY)

end Erdos104.Sampling
