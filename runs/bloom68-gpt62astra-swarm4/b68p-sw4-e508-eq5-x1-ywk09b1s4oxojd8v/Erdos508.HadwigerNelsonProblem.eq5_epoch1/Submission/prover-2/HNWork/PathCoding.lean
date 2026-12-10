import Submission.HNWork.GaussianDual

/-! # Finite quantization and sparse block codes -/
noncomputable section
open Set Function Filter
namespace HNWork.GD.PathCover

/-- Tags, not necessarily measurable, with fibers of diameter less than `r`. -/
theorem compact_tags {α β : Type*} [PseudoMetricSpace β] {s : Set β} (hs : IsCompact s)
    {r : ℝ} (hr : 0 < r) (f : α → β) (hf : ∀ x, f x ∈ s) :
    ∃ (N : ℕ) (tag : α → Fin N), ∀ x y, tag x = tag y → dist (f x) (f y) < r := by
  classical
  obtain ⟨t, -, ht, hc⟩ := hs.finite_cover_balls (half_pos hr)
  let := ht.fintype
  have hex (x : α) : ∃ i : t, dist (f x) i.val < r/2 := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hc (hf x)); exact ⟨⟨i,hi⟩,h⟩
  choose g hg using hex
  refine ⟨Fintype.card t, (Fintype.equivFin t) ∘ g, fun x y he ↦ ?_⟩
  have eq : g x = g y := (Fintype.equivFin t).injective he
  have h := hg x; rw [eq] at h
  linarith [dist_triangle_right (f x) (f y) (g y).val, hg y]

/-- A flag mask for `k` blocks, plus one payload from `A` for each flagged block. -/
abbrev Record (A : Type*) (k D : ℕ) := Σ s : {s : Finset (Fin k) // D*s.card ≤ k}, (i : s.val) → A

/-- Wasteful but useful: `D` may be the whole block-alphabet cardinality. -/
theorem card_record (A : Type*) [Fintype A] (k D : ℕ) (hD : Fintype.card A ≤ 2^D) :
    Fintype.card (Record A k D) ≤ 2^(2*k) := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _s : {s : Finset (Fin k) // D*s.card ≤ k}, 2^k := by
      apply Finset.sum_le_sum; intro s _
      rw [Fintype.card_fun,Fintype.card_coe]
      exact (Nat.pow_le_pow_left hD _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) s.property)
    _ = Fintype.card {s : Finset (Fin k) // D*s.card ≤ k} * 2^k := by simp
    _ ≤ 2^k * 2^k := by
      apply Nat.mul_le_mul_right
      simpa using Fintype.card_subtype_le (fun s : Finset (Fin k) ↦ D*s.card ≤ k)
    _ = _ := by rw [← pow_add, two_mul]

/-- Equality of two dependent records recovers the payload on every flagged block. -/
theorem record_eq {A : Type*} {k D : ℕ} {s t : Finset (Fin k)} {hs : D*s.card ≤ k} {ht : D*t.card ≤ k}
    {f g : Fin k → A} (h : (⟨⟨s,hs⟩, fun i ↦ f i.val⟩ : Record A k D) = ⟨⟨t,ht⟩, fun i ↦ g i.val⟩) :
    s = t ∧ ∀ i ∈ s, f i = g i := by
  obtain rfl : s = t := congrArg (fun u : Record A k D ↦ u.1.val) h
  exact ⟨rfl,fun i hi ↦ congrFun (Sigma.mk.inj_iff.mp h).2.eq ⟨i,hi⟩⟩

/-- The fixed initial tag and two bits per four-step block fit the requested bound. -/
theorem eventually_code_budget (N : ℕ) : ∀ᶠ n : ℕ in atTop, N * 2^(2*(n/4+1)) ≤ 2^n := by
  filter_upwards [eventually_ge_atTop (4*N+8)] with n hn
  calc
    _ ≤ 2^N * 2^(2*(n/4+1)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(N+2*(n/4+1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end HNWork.GD.PathCover
