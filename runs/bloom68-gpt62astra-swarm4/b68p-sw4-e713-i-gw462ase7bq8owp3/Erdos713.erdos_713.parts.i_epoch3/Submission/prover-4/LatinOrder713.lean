import Submission.LatinGroup713
import Submission.LatinRows713
import Submission.Latin713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# A partial Latin square of very small hole density has nearly power-of-two order

All distances and error counts in this file are **unnormalized**. We prune at
`τ = 10⁻⁵`. For every signed word in the ten-ball, holes and failures to
commute together cost at most `m²/100`. This single budget gives both the gap
on the five-ball and the column packing estimate.
-/

namespace Erdos713.LatinOrder

open Finset LatinRows LatinGroup Latin
open scoped Classical BigOperators Pointwise

noncomputable section

variable {X R : Type*} [Fintype X] [Fintype R]

/-! ## Commuting a row past a signed word -/

private theorem commuteError_inv (v r : Equiv.Perm X) :
    D (v⁻¹ * r) (r * v⁻¹) = D (v * r) (r * v) := calc
  _ = D (v * (v⁻¹ * r)) (v * (r * v⁻¹)) := (D_mul_left ..).symm
  _ = D ((v * (v⁻¹ * r)) * v) ((v * (r * v⁻¹)) * v) := (D_mul_right ..).symm
  _ = _ := by simpa [mul_assoc] using D_comm (r * v) (v * r)

private theorem commuteError_mul (u v r : Equiv.Perm X) :
    D ((u * v) * r) (r * (u * v)) ≤ D (u * r) (r * u) + D (v * r) (r * v) := calc
  _ ≤ D ((u * v) * r) (u * (r * v)) + D (u * (r * v)) (r * (u * v)) := D_triangle ..
  _ = _ := by rw [mul_assoc u v r, D_mul_left, ← mul_assoc u r v, ← mul_assoc r u v,
    D_mul_right, add_comm]

/-- Commuting a row past a word costs at most one row-commutator error per
letter, including inverse letters. -/
theorem word_commute_le {p : R → Equiv.Perm X} {c : ℝ} (hc : 0 ≤ c)
    (hcomm : ∀ i j, D (p i * p j) (p j * p i) ≤ c) {n : ℕ} {g : Equiv.Perm X}
    (hg : g ∈ W p n) (i : R) : D (g * p i) (p i * g) ≤ n * c := by
  induction n generalizing g with
  | zero =>
    have he : g = 1 := Finset.mem_one.mp hg
    simp [he]
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_W_add p (I := n) (J := 1)).1 hg
    have hletter : D (v * p i) (p i * v) ≤ c := by
      rcases (mem_letters p).1 ((W_one p).le hv) with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simpa using hc
      · exact hcomm j i
      · rw [commuteError_inv]; exact hcomm j i
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (commuteError_mul u v (p i)).trans (add_le_add (ih hu) hletter)

/-! ## Hole and commutation budget -/

/-- Count bad rows by columns, charging either a hole or a commutation failure.
Double counting the latter by rows gives a sum of Hamming distances. -/
theorem sum_badRows_le (p : R → Equiv.Perm X) (g : Equiv.Perm X) (filled : R → X → Prop) :
    (∑ x, ((badRows (fun i x => p i x) g filled x).card : ℝ)) ≤
      (∑ x, ((univ.filter fun i => ¬ filled i x).card : ℝ)) + ∑ i, D (g * p i) (p i * g) := by
  let fails (x : X) := univ.filter fun i => g (p i x) ≠ p i (g x)
  have hdc : (∑ x, (fails x).card) = ∑ i, (univ.filter fun x => g (p i x) ≠ p i (g x)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => g (p i x) ≠ p i (g x))
  have hD : (∑ x, ((fails x).card : ℝ)) = ∑ i, D (g * p i) (p i * g) := by
    change _ = ∑ i, ((univ.filter fun x => g (p i x) ≠ p i (g x)).card : ℝ)
    exact_mod_cast hdc
  calc
    _ ≤ ∑ x, (((univ.filter fun i => ¬ filled i x).card : ℝ) + (fails x).card) := by
      apply sum_le_sum
      intro x _
      have hsub : badRows (fun i x => p i x) g filled x ⊆
          (univ.filter fun i => ¬ filled i x) ∪ fails x := by
        intro i hi
        have h := (mem_filter.mp hi).2
        by_cases hx : filled i x
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun he => h ⟨hx, he⟩⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ = _ := by rw [sum_add_distrib, hD]

local notation "ε₀" => (1 / 10 ^ 8 : ℝ)
local notation "τ₀" => (1 / 100000 : ℝ)

/-- A common total bad-pair budget for every word of length at most ten; in
particular it does not assume a per-column hole bound. -/
theorem word_badRows_le {cell : X → X → Option X} (L : Laws cell) (H : HoleBound cell ε₀)
    (C : NormalizedRows cell τ₀) {g : Equiv.Perm X} (hg : g ∈ W C.p 10) :
    (∑ x, ((badRows (fun i x => C.p i x) g (fun i x => Filled cell i x) x).card : ℝ)) ≤
      (Fintype.card X : ℝ)^2 / 100 := by
  let m : ℝ := Fintype.card X
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have ht : (Fintype.card (GoodRows cell τ₀) : ℝ) ≤ m := by
    dsimp [m]; rw [Fintype.card_coe]; exact_mod_cast (goodRows cell τ₀).card_le_univ
  have hc (i : GoodRows cell τ₀) : D (g * C.p i) (C.p i * g) ≤ 10 * (12 * τ₀ * m) :=
    word_commute_le (c := 12 * τ₀ * m) (by positivity) (C.commute L) hg i
  calc
    _ ≤ _ := sum_badRows_le C.p g (fun i x => Filled cell i x)
    _ ≤ ε₀ * m^2 + ∑ _i : GoodRows cell τ₀, 10 * (12 * τ₀ * m) :=
      add_le_add (H.column_holes_le τ₀) (sum_le_sum fun i _ => hc i)
    _ = ε₀ * m^2 + (Fintype.card (GoodRows cell τ₀) : ℝ) * (10 * (12 * τ₀ * m)) := by simp
    _ ≤ ε₀ * m^2 + m * (10 * (12 * τ₀ * m)) := by gcongr
    _ ≤ m^2 / 100 := by nlinarith only [sq_nonneg m]

/-! ## Escape from the fixed set -/

private def fixed (g : Equiv.Perm X) : Finset X := univ.filter fun x => g x = x

/-- At a fixed column `x`, every row outside `badRows ... x` sends `x` to a
fixed point. These images are distinct by filled-column injectivity. Thus at
least `card R - |Fix g|` rows cost a hole or a commutation failure at each such
column. Summing gives the escaping-pairs inequality. -/
theorem fixed_escape_le (p : R → Equiv.Perm X) (g : Equiv.Perm X) (filled : R → X → Prop)
    (hLatin : ∀ x i j, filled i x → filled j x → p i x = p j x → i = j) :
    ((univ.filter fun x => g x = x).card : ℝ) *
      ((Fintype.card R : ℝ) - (univ.filter fun x => g x = x).card) ≤
      ∑ x, ((badRows (fun i x => p i x) g filled x).card : ℝ) := by
  let B (x : X) := badRows (fun i x => p i x) g filled x
  have hpoint (x : X) (hx : x ∈ fixed g) :
      (Fintype.card R : ℝ) - (fixed g).card ≤ (B x).card := by
    have good {i : R} (hi : i ∈ univ \ B x) : filled i x ∧ g (p i x) = p i (g x) := by
      simpa [B, badRows] using (mem_sdiff.mp hi).2
    have hstay : (univ \ B x).card ≤ (fixed g).card := by
      apply card_le_card_of_injOn (fun i => p i x)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (good hi).2.trans (congrArg (p i) (mem_filter.mp hx).2)⟩
      · intro i hi j hj hij
        exact hLatin x i j (good hi).1 (good hj).1 hij
    have hall : (univ \ B x).card + (B x).card = Fintype.card R :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have hh : Fintype.card R ≤ (fixed g).card + (B x).card := by omega
    have hh' : (Fintype.card R : ℝ) ≤ ((fixed g).card : ℝ) + (B x).card := by exact_mod_cast hh
    linarith
  calc
    _ = ∑ _x ∈ fixed g, ((Fintype.card R : ℝ) - (fixed g).card) := by simp [fixed, mul_sub]
    _ ≤ ∑ x ∈ fixed g, ((B x).card : ℝ) := sum_le_sum hpoint
    _ ≤ ∑ x, ((B x).card : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

/-- The ten-ball error budget implies a five-ball gap: apply the fixed-set
count to `v⁻¹ * u`. An intermediate distance would give too many escaping pairs. -/
theorem gap_of_badRows [Nonempty X] (p : R → Equiv.Perm X) (filled : R → X → Prop)
    (hLatin : ∀ x i j, filled i x → filled j x → p i x = p j x → i = j)
    (ht : (9 / 10 : ℝ) * Fintype.card X ≤ Fintype.card R)
    (herr : ∀ g ∈ W p 10, (∑ x, ((badRows (fun i x => p i x) g filled x).card : ℝ)) ≤
      (Fintype.card X : ℝ)^2 / 100) : Gap p ((Fintype.card X : ℝ) / 4) := by
  let m : ℝ := Fintype.card X
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := X)
  change 9 / 10 * m ≤ _ at ht
  refine ⟨show 3 * (m / 4) < m by linarith, ?_⟩
  intro u hu v hv
  let g := v⁻¹ * u
  have hg : g ∈ W p 10 := mul_mem_W p (inv_mem_W p hv) hu
  have hd : D g 1 = D u v := by simpa [g] using D_mul_left v⁻¹ u v
  have hfix : ((fixed g).card : ℝ) + D u v = m := by
    rw [← hd]; exact agreements_add_D g 1
  have hb : ((fixed g).card : ℝ) * ((Fintype.card R : ℝ) - (fixed g).card) ≤ m^2 / 100 :=
    (fixed_escape_le p g filled hLatin).trans (herr g hg)
  change D u v ≤ m/4 ∨ m - m/4 ≤ D u v
  by_cases h : D u v ≤ m/4
  · exact .inl h
  right
  by_contra! hfar
  have hf : m / 4 ≤ ((fixed g).card : ℝ) := by linarith
  have he : 3 / 20 * m ≤ (Fintype.card R : ℝ) - (fixed g).card := by linarith
  have hprod := mul_le_mul hf he (by positivity) (by positivity)
  nlinarith only [hprod.trans hb, sq_pos_of_pos hm]

/-! ## Packing and rounding -/

/-- Distinct separated words have few agreements by the gap. At the threshold
`b = m/4`, the column packing lemma leaves at least `24m/25` good columns per
word, so there are at most `25m/24` words in any separated family. -/
theorem packing_of_badRows [Nonempty X] (p : R → Equiv.Perm X) (filled : R → X → Prop)
    (hLatin : ∀ x i j, filled i x → filled j x → p i x = p j x → i = j)
    (ht : (9 / 10 : ℝ) * Fintype.card X ≤ Fintype.card R)
    (herr : ∀ g ∈ W p 10, (∑ x, ((badRows (fun i x => p i x) g filled x).card : ℝ)) ≤
      (Fintype.card X : ℝ)^2 / 100)
    (G : Gap p ((Fintype.card X : ℝ) / 4)) {s : Finset (Equiv.Perm X)} (hs : s ⊆ W p 5)
    (hsep : Separated ((Fintype.card X : ℝ) / 4) s) :
    (s.card : ℝ) ≤ (25 / 24 : ℝ) * Fintype.card X := by
  let m : ℝ := Fintype.card X
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := X)
  change 9 / 10 * m ≤ _ at ht
  let ev (u : ↥s) : X → X := u.val
  have hpair (u v : ↥s) (huv : u ≠ v) : ((univ.filter fun x => ev u x = ev v x).card : ℝ) ≤ m/4 :=
    (G.separated_iff_agreements hs).1 hsep u.property v.property (fun he => huv (Subtype.ext he))
  have hbudget (u : ↥s) : (∑ x, ((badRows (fun i x => p i x) (ev u) filled x).card : ℝ)) ≤
      m^2 / 100 := herr u.val (W_mono p (by decide : 5 ≤ 10) (hs u.property))
  have hpack := separated_word_packing (fun i x => p i x) ev filled hLatin (m/4) (m/4)
    (m^2/100) (by positivity) (by linarith) hpair hbudget
  have hprod : (s.card : ℝ) * (m - m^2 / 100 / (m/4)) ≤ m^2 := by
    simpa only [Fintype.card_coe] using hpack
  have hfrac : m^2 / 100 / (m / 4) = m / 25 := by field_simp [ne_of_gt hm]; ring
  rw [hfrac] at hprod
  have hscaled : (s.card * (24/25 : ℝ)) * m ≤ m * m := by linarith only [hprod]
  have h := le_of_mul_le_mul_right hscaled hm
  change _ ≤ 25 / 24 * m
  linarith only [h]

/-- **Latin order stability at fixed density `10⁻⁸`.**
For a nonempty order-`m` partial Latin square satisfying the filled rectangle
law, if at most `m²/10⁸` cells are holes, a natural power of two lies in
`[0.9 m, 1.1 m]`. No `DecidableEq` or choice of labels/base row is required
from the caller. -/
theorem exists_pow_two {cell : X → X → Option X} [Nonempty X]
    (L : Laws cell) (H : HoleBound cell (1 / 10 ^ 8)) :
    ∃ k : ℕ, (9 / 10 : ℝ) * Fintype.card X ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * Fintype.card X := by
  let m : ℝ := Fintype.card X
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := X)
  let C := L.normalize (τ := τ₀) H (by norm_num)
  let filled (i : GoodRows cell τ₀) (x : X) := Filled cell i x
  have ht₀ : (1 - ε₀ / τ₀) * m ≤ (Fintype.card (GoodRows cell τ₀) : ℝ) :=
    card_goodRows_lower H (by norm_num : 0 < τ₀)
  have ht : (9 / 10 : ℝ) * m ≤ Fintype.card (GoodRows cell τ₀) := by linarith only [ht₀, hm]
  have herr (g : Equiv.Perm X) (hg : g ∈ W C.p 10) :
      (∑ x, ((badRows (fun i x => C.p i x) g filled x).card : ℝ)) ≤ m^2 / 100 :=
    word_badRows_le L H C hg
  have G : Gap C.p (m/4) := gap_of_badRows C.p filled (C.col_inj L) ht herr
  have hsep : RowsSeparated C.p (m/4) := by
    intro i j hij
    exact lt_of_lt_of_le (show m/4 < (1 - 2*τ₀)*m by linarith only [hm]) (C.separated L hij)
  have hpack : ∀ s ⊆ W C.p 5, Separated (m/4) s →
      s.card < 2 * Fintype.card (GoodRows cell τ₀) ∧ s.card ≤ ⌊(11/10 : ℝ) * m⌋₊ := by
    intro s hs hsepS
    have hb : (s.card : ℝ) ≤ 25/24 * m := packing_of_badRows C.p filled (C.col_inj L) ht herr G hs hsepS
    constructor
    · have h : (s.card : ℝ) < 2 * Fintype.card (GoodRows cell τ₀) := by linarith only [hb, ht, hm]
      exact_mod_cast h
    · exact Nat.le_floor (by linarith only [hb, hm])
  have hsq (i) : D (C.p i ^ 2) 1 ≤ m/4 :=
    (C.square L i).trans (show 4*τ₀*m ≤ m/4 by linarith only [hm])
  have hcomm (i j) : D (C.p i * C.p j) (C.p j * C.p i) ≤ m/4 :=
    (C.commute L i j).trans (show 12*τ₀*m ≤ m/4 by linarith only [hm])
  obtain ⟨k, hlo, hhi⟩ := exists_pow_two_of_packing G hsep hpack hsq hcomm
  refine ⟨k, ht.trans (by exact_mod_cast hlo), ?_⟩
  exact le_trans (show ((2 ^ k : ℕ) : ℝ) ≤ (⌊(11/10 : ℝ) * m⌋₊ : ℝ) by exact_mod_cast hhi)
    (Nat.floor_le (by positivity))

end
end Erdos713.LatinOrder
