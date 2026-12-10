import Submission.Packing
import Mathlib.Analysis.PSeries

/-!
# Degree potential for the global packing induction

At degree `d` each vertex holds the partial sum of the weights `j^(-1-1/20000)`
up to `d`. Deleting an incident edge releases at least the last summand. The
partial sums are uniformly bounded, independently of the vertex type and graph.
-/

namespace EG.Global
open Finset Filter

noncomputable def weight (d : ℕ) : ℝ := (d : ℝ) ^ (-(20001/20000 : ℝ))

noncomputable def reserve (d : ℕ) : ℝ := ∑ j ∈ range (d+1), weight j

/-- A uniform integer upper bound for the reserve at one vertex. -/
noncomputable def allowance : ℕ := ⌈∑' j, weight j⌉₊

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := Real.rpow_nonneg d.cast_nonneg _

theorem reserve_nonneg (d : ℕ) : 0 ≤ reserve d := sum_nonneg (fun j _ => weight_nonneg j)

theorem reserve_le_allowance (d : ℕ) : reserve d ≤ allowance := by
  have hs : Summable weight := Real.summable_nat_rpow.mpr (by norm_num)
  exact (hs.sum_le_tsum (range (d+1)) (fun j _ => weight_nonneg j)).trans (Nat.le_ceil _)

theorem reserve_mono : Monotone reserve := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hab))
    (fun j _ _ => weight_nonneg j)

theorem reserve_step {a b : ℕ} (hab : a < b) : reserve a + weight b ≤ reserve b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
  exact (add_le_add (reserve_mono (Nat.le_of_lt_succ hab)) le_rfl).trans_eq
    (sum_range_succ weight (n+1)).symm

variable {V : Type*} [DecidableEq V]
variable {W W' : Finset V} {E F A : ES V}

noncomputable def potential (W : Finset V) (E : ES V) : ℝ :=
  ∑ x ∈ W, reserve (nb W E x).card

theorem potential_nonneg (W : Finset V) (E : ES V) : 0 ≤ potential W E :=
  sum_nonneg (fun _ _ => reserve_nonneg _)

theorem potential_bound (W : Finset V) (E : ES V) : potential W E ≤ (allowance : ℝ)*W.card := calc
  _ ≤ ∑ _x ∈ W, (allowance : ℝ) := sum_le_sum (fun _ _ => reserve_le_allowance _)
  _ = _ := by simp [mul_comm]

theorem nb_subset (hW : W' ⊆ W) (hF : F ⊆ E) (x : V) : nb W' F x ⊆ nb W E x := by
  intro y hy
  exact mem_nb.mpr ⟨hW (mem_nb.mp hy).1, hF (mem_nb.mp hy).2⟩

theorem potential_mono (hW : W' ⊆ W) (hF : F ⊆ E) : potential W' F ≤ potential W E := calc
  _ ≤ ∑ x ∈ W', reserve (nb W E x).card :=
    sum_le_sum (fun x _ => reserve_mono (card_le_card (nb_subset hW hF x)))
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => reserve_nonneg _)

/-- The degree drops strictly at each endpoint of a removed edge. -/
theorem degree_drop (h : On W E) (hA : A ⊆ E) {x : V} (hx : x ∈ A.biUnion Sym2.toFinset) :
    (nb W (E \ A) x).card < (nb W E x).card := by
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hxe)
  apply card_lt_card
  exact (ssubset_iff_of_subset (nb_subset Subset.rfl sdiff_subset x)).mpr
    ⟨y, h.mem_nb_iff.mpr (hA he), fun hy => (mem_sdiff.mp (mem_nb.mp hy).2).2 he⟩

/-- Charge the weights of covered vertices to the potential released by deleting `A`.
It is enough to count the endpoints in `S`, even if the piece is a much larger cycle. -/
theorem potential_drop (h : On W E) (hA : A ⊆ E) {S : Finset V} (hS : S ⊆ W)
    (hcover : S ⊆ A.biUnion Sym2.toFinset) :
    (∑ x ∈ S, weight (nb W E x).card) + potential W (E \ A) ≤ potential W E := by
  let δ (x : V) := reserve (nb W E x).card - reserve (nb W (E \ A) x).card
  have hδ (x : V) : 0 ≤ δ x := sub_nonneg.mpr (reserve_mono
    (card_le_card (nb_subset Subset.rfl sdiff_subset x)))
  have hstep (x : V) (hx : x ∈ S) : weight (nb W E x).card ≤ δ x := by
    have hh := reserve_step (degree_drop h hA (hcover hx))
    dsimp only [δ]
    linarith only [hh]
  calc
    _ ≤ (∑ x ∈ W, δ x) + potential W (E \ A) := add_le_add
      ((sum_le_sum hstep).trans (sum_le_sum_of_subset_of_nonneg hS (fun x _ _ => hδ x))) le_rfl
    _ = _ := by simp [δ, sum_sub_distrib, potential]

/-- For large `s`, each positive degree below `s^0.9999` carries at least `12/s`
weight: the exponent `1 - 0.9999 * 1.00005` is strictly positive. -/
theorem exists_scale : ∃ N : ℕ, ∀ s ≥ N, ∀ d : ℕ, 0 < d →
    (d : ℝ) ≤ (s : ℝ)^(9999/10000 : ℝ) → 12 ≤ (s : ℝ) * weight d := by
  let a : ℝ := 9999/10000
  let b : ℝ := -(20001/20000)
  have gap : 0 < 1 + a*b := by norm_num [a,b]
  have grow : ∀ᶠ s : ℕ in atTop, 12 < (s : ℝ)^(1 + a*b) :=
    ((tendsto_rpow_atTop gap).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, grow] with s hs hg
  intro d hd hle
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  calc
    12 ≤ (s : ℝ)^(1 + a*b) := hg.le
    _ = (s : ℝ) * (((s : ℝ)^a)^b) := by
      rw [Real.rpow_add hspos, Real.rpow_one, Real.rpow_mul hspos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hd) hle (by norm_num [b] : b ≤ 0)) hspos.le

/-- If the rotation endpoints have total weight less than one, at most `s/12`
are below the degree threshold. The endpoint bound therefore leaves `s/4`
high-degree vertices. -/
theorem high_degree_set (s : ℕ) (S : Finset V) (d : V → ℕ) (hs : s ≤ 3*S.card)
    (hd : ∀ x ∈ S, 0 < d x) (hlight : ∑ x ∈ S, weight (d x) < 1)
    (hlarge : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ (s : ℝ)^(9999/10000 : ℝ) →
      12 ≤ (s : ℝ) * weight k) :
    ∃ X ⊆ S, s ≤ 4*X.card ∧ ∀ x ∈ X, (s : ℝ)^(9999/10000 : ℝ) ≤ d x := by
  classical
  let X := S.filter (fun x => (s : ℝ)^(9999/10000 : ℝ) ≤ d x)
  let L := S \ X
  have hXS : X ⊆ S := filter_subset ..
  have hLS : L ⊆ S := sdiff_subset
  have hl (x : V) (hx : x ∈ L) : 12 ≤ (s : ℝ) * weight (d x) := by
    apply hlarge _ (hd x (hLS hx))
    exact le_of_not_ge (fun hh => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hLS hx, hh⟩))
  have hcount : 12 * (L.card : ℝ) ≤ (s : ℝ) := calc
    _ = ∑ _x ∈ L, (12 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ x ∈ L, (s : ℝ) * weight (d x) := sum_le_sum hl
    _ = (s : ℝ) * ∑ x ∈ L, weight (d x) := (mul_sum ..).symm
    _ ≤ (s : ℝ) * ∑ x ∈ S, weight (d x) := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hLS (fun _ _ _ => weight_nonneg _)) s.cast_nonneg
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hlight.le (Nat.cast_nonneg (α := ℝ) s)
  have hn : 12 * L.card ≤ s := by exact_mod_cast hcount
  have heq : L.card + X.card = S.card := card_sdiff_add_card_eq_card hXS
  exact ⟨X, hXS, by omega, fun _ hx => (mem_filter.mp hx).2⟩

end EG.Global
