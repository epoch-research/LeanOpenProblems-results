import Submission.Route713.Assign

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Choosing two reference sheets per active center

An option is indexed by its partner label, so different options at a center give
*different partners*, even when their sheets coincide. We count the load of the
union of the two chosen sheets, charging such a center at most once per label.
-/

namespace Route713

open Finset

variable {V : Type*} [DecidableEq V]

/-- The labels referred to by the two sheets selected at `x`. -/
def refLabels (B : V → V → Finset V) (f g : V → V) (x : V) : Finset V :=
  B x (f x) ∪ B x (g x)

/-- Pair selection costs at most `5 * M ^ 5` energy per center. Charging heavy
labels at threshold `M ^ 8` therefore saves three powers of `M`. -/
private theorem discard_of_pair_energy {M b n E d : ℕ} (hM : 0 < M) (hb : 2 * b ≤ M)
    (hE : E ≤ (2 * (2 * M ^ 4) + 1) * (2 * b) * n) (hd : d ≤ E / (M ^ 8 + 1)) :
    d * M ^ 3 ≤ 5 * n := by
  have h₄ : 1 ≤ M ^ 4 := pow_pos hM _
  have hfactor : 2 * (2 * M ^ 4) + 1 ≤ 5 * M ^ 4 := by omega
  apply (mul_le_mul_iff_left₀ (pow_pos hM 5)).mp
  calc
    d * M ^ 3 * M ^ 5 = d * M ^ 8 := by rw [mul_assoc, ← pow_add]
    _ ≤ d * (M ^ 8 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ E := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hd
    _ ≤ (2 * (2 * M ^ 4) + 1) * (2 * b) * n := hE
    _ ≤ 5 * M ^ 4 * M * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul hfactor hb)
    _ = 5 * n * M ^ 5 := by rw [pow_succ M 4]; ac_rfl

/-- Select two distinct partner labels at each surviving center. The two choice
functions are total, equal to the identity outside `U`. On the survivors their
reference sets have size at most `M` and each label occurs at most `M ^ 8` times. -/
theorem exists_clean_pair_selection [Fintype V] (U : Finset V) (O : V → Finset V)
    (B : V → V → Finset V) {M b : ℕ} (hM : 16 ≤ M) (hb : 2 * b ≤ M)
    (hO : ∀ x ∈ U, M ^ 509 ≤ (O x).card)
    (hB : ∀ x ∈ U, ∀ o ∈ O x, (B x o).card ≤ b)
    (hC : ∀ v, Assign.congestion U O B v ≤ 2 * M ^ 513) :
    ∃ (U' : Finset V) (f g : V → V), U' ⊆ U ∧
      (∀ x ∉ U, f x = x ∧ g x = x) ∧
      (∀ x ∈ U', f x ∈ O x ∧ g x ∈ O x ∧ f x ≠ g x) ∧
      (∀ x ∈ U', (refLabels B f g x).card ≤ M) ∧
      (∀ v, (U'.filter fun x => v ∈ refLabels B f g x).card ≤ M ^ 8) ∧
      (U \ U').card * M ^ 3 ≤ 10 * Fintype.card V := by
  have hpos : 0 < M := by omega
  have hL : 2 ≤ M ^ 509 := (show 2 ≤ M by omega).trans <| by
    simpa only [pow_one] using Nat.pow_le_pow_right hpos (show 1 ≤ 509 by decide)
  obtain ⟨p, q, hpq, hE⟩ := Assign.exists_pair_selection_finset U O B (U := 2 * M ^ 4)
    hL hO hB fun v => (hC v).trans_eq (by rw [mul_assoc, ← pow_add])
  let extend (k : U → V) (x : V) : V := if hx : x ∈ U then k ⟨x, hx⟩ else x
  let ref := refLabels B (extend p) (extend q)
  have hvalid (x : V) (hx : x ∈ U) :
      extend p x ∈ O x ∧ extend q x ∈ O x ∧ extend p x ≠ extend q x := by
    simpa only [extend, dif_pos hx] using hpq ⟨x, hx⟩
  have hload (v : V) : Assign.load U ref v =
      Assign.load univ (fun x : U => B x (p x) ∪ B x (q x)) v := by
    simp only [Assign.load, card_filter, ← sum_coe_sort U, ref, refLabels, extend,
      dif_pos (Subtype.property _)]
  let U' := Assign.cleanCenters U ref (M ^ 8)
  have hsub : U' ⊆ U := fun _ hx => (Assign.mem_cleanCenters.mp hx).1
  refine ⟨U', extend p, extend q, hsub, ?_, fun x hx => hvalid x (hsub hx), ?_,
    Assign.load_cleanCenters_le U ref (M ^ 8), ?_⟩
  · intro x hx
    simp only [extend, dif_neg hx, and_self]
  · intro x hx
    obtain ⟨hp, hq, -⟩ := hvalid x (hsub hx)
    calc
      _ ≤ (B x (extend p x)).card + (B x (extend q x)).card := card_union_le ..
      _ ≤ b + b := Nat.add_le_add (hB x (hsub hx) _ hp) (hB x (hsub hx) _ hq)
      _ = 2 * b := (two_mul b).symm
      _ ≤ M := hb
  · have hd := Assign.card_discard_le U ref (M ^ 8)
    simp only [hload] at hd
    exact (discard_of_pair_energy hpos hb hE hd).trans (Nat.mul_le_mul (by decide) (card_le_univ U))

end Route713
