import Submission.W3Word
import Submission.QToW6

/-! # From closure of marked arrangements to the W3 word bound

Only marked permutation values are used to realize the six entries of a swap.
The packing multiplicity here is `1`, regardless of the multiplicity used to
produce the closed table in `quotient_closed_latin`.
-/

open Finset
open scoped Classical BigOperators

namespace Erdos713.ClosedLatin
variable {d : ℕ} (T : ClosedLatin d)

/-- The marked predicates have exactly the label uniqueness required by W3. -/
theorem w3_latin : W3.Latin T.f (fun a x ↦ x ∈ T.A a) :=
  fun {_ _ _} hi hj hij ↦ T.latin hi hj hij

/-- A proper swap in a packing would itself be an open arrangement on marked cells. -/
theorem w3_not_packed_one : ¬ W3.Packed (W3.table T.f (fun a x ↦ x ∈ T.A a)) 1 := by
  rintro ⟨σ, hσ, _⟩
  let s := σ 0
  obtain ⟨hx, hy, hd⟩ : s.Proper := (hσ 0).1
  obtain ⟨h00, h01, h10, h12, h21, h22⟩ :
      s.In (W3.table T.f (fun a x ↦ x ∈ T.A a)) := (hσ 0).2
  have hlabels : (s.a ≠ s.d ∧ s.a ≠ s.e ∧ s.a ≠ s.b) ∧
      (s.d ≠ s.e ∧ s.d ≠ s.b) ∧ s.e ≠ s.b := by simpa using hd
  obtain ⟨⟨had, hae, hab⟩, ⟨hde, hdb⟩, heb⟩ := hlabels
  apply hab
  exact T.closed {
    row := [s.x₀, s.x₁, s.x₂].get, col := [s.y₀, s.y₁, s.y₂].get
    row_injective := List.nodup_iff_injective_get.mp hx
    col_injective := List.nodup_iff_injective_get.mp hy
    dir₁ := s.d, dir₂ := s.e, term₁ := s.a, term₂ := s.b
    dir_ne := hde, dir₁_ne_term₁ := had.symm, dir₁_ne_term₂ := hdb
    dir₂_ne_term₁ := hae.symm, dir₂_ne_term₂ := heb
    entry₀₁ := mem_filter.mpr ⟨mem_univ _, h01⟩, entry₁₀ := mem_filter.mpr ⟨mem_univ _, h10⟩
    entry₁₂ := mem_filter.mpr ⟨mem_univ _, h12⟩, entry₂₁ := mem_filter.mpr ⟨mem_univ _, h21⟩
    entry₀₀ := mem_filter.mpr ⟨mem_univ _, h00⟩, entry₂₂ := mem_filter.mpr ⟨mem_univ _, h22⟩ }

/-- Counting missing labels by point is counting the complements of the marked domains. -/
theorem w3_miss_eq : W3.miss (fun a x ↦ x ∈ T.A a) = ∑ a, (T.A a)ᶜ.card := by
  rw [W3.miss_eq_sum_column_holes]
  refine sum_congr rfl fun a _ ↦ congrArg Finset.card ?_
  ext x
  simp only [mem_compl, W3.mem_validDomain]

/-- The raw W3 error, with absolute constants independent of the original graph pattern. -/
theorem w3_err_le : W3.err T.f ≤
    7 * d^2 * (∑ a, (T.A a)ᶜ.card) + (5 + 34) * d^3 := by
  simpa only [Fintype.card_fin, T.w3_miss_eq, Nat.mul_one] using
    W3.err_le_of_not_packed T.w3_latin T.w3_not_packed_one

/-- The trajectory-count premise of `Rigidity.W6Data.exists_dyadic_of_trajectory_bound`,
with `C = 39`, in its native summation and multiplication order. -/
theorem w3_trajectory_bound :
    (∑ i, ∑ e, ∑ x, (univ.filter fun a ↦
      T.f a ((T.f e)⁻¹ (T.f i x)) ≠ T.f e ((T.f i)⁻¹ (T.f a x))).card) ≤
      39 * (∑ a, (T.A a)ᶜ.card) * d^2 + 39 * d^3 := by
  calc
    _ = W3.err T.f := by
      rw [W3.err_eq_sum_word_filter]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun e _ ↦ sum_congr rfl fun x _ ↦ ?_
      apply congrArg Finset.card
      ext a
      simp only [mem_filter_univ]
    _ ≤ 7 * d^2 * (∑ a, (T.A a)ᶜ.card) + (5 + 34) * d^3 := T.w3_err_le
    _ ≤ 39 * d^2 * (∑ a, (T.A a)ᶜ.card) + 39 * d^3 := by gcongr; norm_num
    _ = _ := by ac_rfl

end Erdos713.ClosedLatin
