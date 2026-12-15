import Mathlib

/-!
## Local minima of a uniform random ordering

One and two point probabilities, proved using only finite sums over permutations.
-/

open Finset Equiv
namespace Erdos713
noncomputable section

variable {V : Type} [LinearOrder V]

/-- Indicator for a clock being the earliest among a specified set. -/
def early (π : Perm V) (S : Finset V) (x : V) : ℝ :=
  if ∀ y ∈ S, π x ≤ π y then 1 else 0

lemma early_swap (π : Perm V) {S : Finset V} {x y v : V} (hx : x ∈ S) (hy : y ∈ S) :
    early (π * swap x y) S v = early π S (swap x y v) := by
  have h (z : V) (hz : z ∈ S) : swap x y z ∈ S := by
    by_cases a : z = x
    · simpa [a] using hy
    by_cases b : z = y
    · simpa [b] using hx
    simpa [swap_apply_of_ne_of_ne a b] using hz
  unfold early
  simp only [Perm.mul_apply]
  refine ite_congr (propext ⟨?_, ?_⟩) (fun _ => rfl) (fun _ => rfl)
  · intro he z hz
    simpa using he _ (h z hz)
  · exact fun he z hz => he _ (h z hz)

lemma early_total (π : Perm V) {S : Finset V} (hs : S.Nonempty) :
    ∑ y ∈ S, early π S y = 1 := by
  obtain ⟨x, hx, ha⟩ := S.exists_min_image π hs
  rw [sum_eq_single_of_mem x hx, early, if_pos ha]
  intro y hy hne
  exact if_neg (fun h => hne (π.injective (le_antisymm (h _ hx) (ha y hy))))

variable [Fintype V]

lemma early_average {S : Finset V} {x : V} (hx : x ∈ S) (f : Perm V → ℝ)
    (hf : ∀ y ∈ S, ∀ π : Perm V, f (π * swap x y) = f π) :
    ∑ π, early π S x * f π = (∑ π, f π) / (S.card : ℝ) := by
  have he (y : V) (hy : y ∈ S) :
      ∑ π, early π S x * f π = ∑ π, early π S y * f π := by
    rw [← Equiv.sum_comp (Equiv.mulRight (swap x y)) (fun π : Perm V => early π S x * f π)]
    apply sum_congr rfl
    intro π _
    change early (π * swap x y) S x * f (π * swap x y) = _
    rw [hf y hy, early_swap π hx hy, swap_apply_left]
  have hs : 0 < S.card := card_pos.mpr ⟨x,hx⟩
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ = ∑ y ∈ S, ∑ π, early π S y * f π := sum_congr rfl he
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro π _
      rw [← sum_mul, early_total π ⟨x, hx⟩, one_mul]

lemma early_sum {S : Finset V} {x : V} (hx : x ∈ S) :
    ∑ π, early π S x = Fintype.card (Perm V) / (S.card : ℝ) := by
  simpa using early_average hx (fun _ => 1) (fun _ _ _ => rfl)

/-- Once the minimum of `U` is known to be outside `S`, the minimum of `S` is uniform. -/
lemma early_nested {U S : Finset V} {x y : V}
    (hs : S ⊆ U) (hx : x ∈ U) (hx' : x ∉ S) (hy : y ∈ S) :
    ∑ π, early π S y * early π U x =
      Fintype.card (Perm V) / (U.card : ℝ) / (S.card : ℝ) := by
  have hinv (z : V) (hz : z ∈ S) (π : Perm V) :
      early (π * swap y z) U x = early π U x := by
    rw [early_swap π (hs hy) (hs hz),
      swap_apply_of_ne_of_ne (show x ≠ y from fun h => hx' (h ▸ hy))
        (show x ≠ z from fun h => hx' (h ▸ hz))]
  rw [early_average hy (fun π => early π U x) hinv, early_sum hx]

omit [Fintype V] in
private lemma early_union (π : Perm V) {S T : Finset V} {x y : V}
    (h : π x < π y) :
    early π S x * early π T y = early π T y * early π (S ∪ T) x := by
  by_cases ht : ∀ z ∈ T, π y ≤ π z
  · have he : early π (S ∪ T) x = early π S x := by
      unfold early
      refine ite_congr (propext ⟨?_, ?_⟩) (fun _ => rfl) (fun _ => rfl)
      · exact fun hu z hz => hu z (mem_union_left _ hz)
      · intro hs z hz
        rcases mem_union.mp hz with hz | hz
        · exact hs z hz
        · exact h.le.trans (ht z hz)
    rw [he, mul_comm]
  · simp [early, ht]

lemma early_joint {S T : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ T)
    (hx' : x ∉ T) (hy' : y ∉ S) :
    ∑ π, early π S x * early π T y =
      Fintype.card (Perm V) / ((S ∪ T).card : ℝ) / (T.card : ℝ) +
      Fintype.card (Perm V) / ((S ∪ T).card : ℝ) / (S.card : ℝ) := by
  rw [← early_nested subset_union_right (mem_union_left _ hx) hx' hy,
    ← early_nested subset_union_left (mem_union_right _ hy) hy' hx, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro π _
  rcases lt_or_gt_of_ne (π.injective.ne (show x ≠ y from fun h => hx' (h ▸ hy))) with h|h
  · have hn : early π (S ∪ T) y = 0 := if_neg fun he =>
      h.not_ge (he _ (mem_union_left _ hx))
    rw [hn, mul_zero, add_zero]
    exact early_union π h
  · have hn : early π (S ∪ T) x = 0 := if_neg fun he =>
      h.not_ge (he _ (mem_union_right _ hy))
    rw [hn, mul_zero, zero_add, mul_comm, union_comm]
    exact early_union π h

/-- A symmetric conflict system with closed neighborhoods of size `d`. -/
structure Blocks (V : Type) (d : ℕ) where
  B : V → Finset V
  refl : ∀ x, x ∈ B x
  sym : ∀ {x y}, x ∈ B y → y ∈ B x
  size : ∀ x, (B x).card = d

namespace Blocks

variable {d : ℕ} (b : Blocks V d)

def kept (π : Perm V) : Finset V :=
  univ.filter (fun x => early π (b.B x) x = 1)

lemma kept_iff (π : Perm V) (x : V) :
    x ∈ b.kept π ↔ ∀ z ∈ b.B x, π x ≤ π z := by
  simp [kept, early]

lemma collision (π : Perm V) {x y : V} (hx : x ∈ b.kept π) (hy : y ∈ b.kept π)
    (h : y ∈ b.B x) : x = y :=
  π.injective (le_antisymm ((b.kept_iff _ _).mp hx _ h) ((b.kept_iff _ _).mp hy _ (b.sym h)))

lemma early_eq (π : Perm V) (x : V) :
    early π (b.B x) x = if x ∈ b.kept π then 1 else 0 := by
  by_cases h : x ∈ b.kept π
  · rw [if_pos h]
    exact if_pos ((b.kept_iff _ _).mp h)
  rw [if_neg h]
  exact if_neg (mt (b.kept_iff _ _).mpr h)

lemma size_kept (π : Perm V) : ((b.kept π).card : ℝ) = ∑ x, early π (b.B x) x := by
  simp_rw [b.early_eq, sum_boole]
  simp

lemma first_moment : ∑ π, ((b.kept π).card : ℝ) =
    Fintype.card (Perm V) * ((Fintype.card V : ℝ) / d) := by
  simp_rw [b.size_kept]
  rw [sum_comm]
  simp_rw [fun x => early_sum (b.refl x), b.size, sum_const, card_univ, nsmul_eq_mul]
  ring

lemma simultaneous {x y : V} (h : y ∉ b.B x) :
    ∑ π, early π (b.B x) x * early π (b.B y) y =
      Fintype.card (Perm V) / (d : ℝ)^2 *
      (1 + ((b.B x ∩ b.B y).card : ℝ) / ((b.B x ∪ b.B y).card : ℝ)) := by
  rw [early_joint (b.refl x) (b.refl y) (mt b.sym h) h, b.size, b.size]
  have hsum : ((b.B x ∪ b.B y).card : ℝ) + ((b.B x ∩ b.B y).card : ℝ) = d + (d : ℝ) := by
    exact_mod_cast (card_union_add_card_inter (b.B x) (b.B y)).trans (by rw [b.size,b.size])
  have hd : 0 < d := (b.size x) ▸ card_pos.mpr ⟨x, b.refl x⟩
  have hu : d ≤ (b.B x ∪ b.B y).card := by
    conv_lhs => rw [← b.size x]
    exact card_le_card subset_union_left
  have hp : 0 < (b.B x ∪ b.B y).card := hd.trans_le hu
  field_simp
  nlinarith

lemma simultaneous_lower {x y : V} (h : y ∉ b.B x) :
    Fintype.card (Perm V) / (d : ℝ)^2 ≤ ∑ π, early π (b.B x) x * early π (b.B y) y := by
  rw [b.simultaneous h, mul_add, mul_one]
  exact le_add_of_nonneg_right (by positivity)

lemma simultaneous_upper (x y : V) :
    ∑ π, early π (b.B x) x * early π (b.B y) y ≤
      Fintype.card (Perm V) / (d : ℝ)^2 +
        Fintype.card (Perm V) / (d : ℝ)^3 * ((b.B x ∩ b.B y).card : ℝ) +
        (if x = y then Fintype.card (Perm V) / (d : ℝ) else 0) := by
  by_cases he : x = y
  · subst y
    rw [if_pos rfl]
    have hs (π : Perm V) : early π (b.B x) x * early π (b.B x) x = early π (b.B x) x := by
      unfold early
      split <;> simp
    simp_rw [hs, early_sum (b.refl x), b.size]
    exact le_add_of_nonneg_left (by positivity)
  rw [if_neg he, add_zero]
  by_cases h : y ∈ b.B x
  · have hs (π : Perm V) : early π (b.B x) x * early π (b.B y) y = 0 := by
      rw [b.early_eq, b.early_eq]
      split_ifs with hx hy hy
      · exact (he (b.collision π hx hy h)).elim
      all_goals simp
    simp_rw [hs, sum_const_zero]
    positivity
  rw [b.simultaneous h, mul_add, mul_one]
  have hd : 0 < d := (b.size x) ▸ card_pos.mpr ⟨x, b.refl x⟩
  have hu : (d : ℝ) ≤ ((b.B x ∪ b.B y).card : ℝ) := by
    conv_lhs => rw [← b.size x]
    exact_mod_cast card_le_card (subset_union_left (s₁ := b.B x) (s₂ := b.B y))
  apply add_le_add le_rfl
  calc
    _ ≤ Fintype.card (Perm V) / (d : ℝ)^2 * (((b.B x ∩ b.B y).card : ℝ) / d) := by gcongr
    _ = _ := by ring

lemma overlaps (x : V) : ∑ y, ((b.B x ∩ b.B y).card : ℝ) = (d:ℝ)^2 := by
  have he (y : V) : ((b.B x ∩ b.B y).card : ℝ) =
      ∑ z ∈ b.B x, if y ∈ b.B z then (1:ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    ext z
    rw [mem_inter, mem_filter]
    exact and_congr_right fun _ => ⟨b.sym, b.sym⟩
  simp_rw [he]
  rw [sum_comm]
  simp [b.size, sq]

lemma second_moment (hd : 0 < d) : ∑ π, ((b.kept π).card : ℝ)^2 ≤
    Fintype.card (Perm V) * (((Fintype.card V : ℝ) / d)^2 + 2 * (Fintype.card V / (d:ℝ))) := by
  have h (x : V) : ∑ y, ∑ π, early π (b.B x) x * early π (b.B y) y ≤
      Fintype.card (Perm V) * ((Fintype.card V : ℝ) / (d:ℝ)^2 + 2 / d) := by
    refine (sum_le_sum (s := univ) fun y _ => b.simultaneous_upper x y).trans_eq ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, b.overlaps, sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    field_simp
    ring
  simp_rw [b.size_kept, sq, sum_mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _x : V, Fintype.card (Perm V) *
    ((Fintype.card V : ℝ) / (d:ℝ)^2 + 2 / d)) (sum_le_sum fun x _ => ?_) ?_
  · rw [sum_comm]
    exact h x
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Blocks
end
end Erdos713
