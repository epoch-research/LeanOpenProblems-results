import Submission.Rich
import Submission.PoolsHitting
import Submission.PoolsSearch
import Submission.PoolsRoute
import Submission.PoolsParams

/-! # Terminal pools for the EG184 cut expander

`exists_terminal_pools_real` is the large-order construction with the literal real
exponents. `exists_terminal_pools` uses integer powers for the same cut hypothesis,
and `exists_pools_of_budget` is independent of the choice of asymptotic parameters.
These results construct pools and give a routing oracle; they do not reserve edges.
-/

namespace EG184.Pools
open Finset EG184Rich

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Generic two-pool construction. In particular the pools are fixed *before*
any choice of endpoints, forbidden vertices or deleted edges. -/
theorem exists_pools_of_budget {s m b ell q k : ℕ}
    (h : Budget (Fintype.card V) s m b ell q k) (hc : CutExpands G univ s) :
    ∃ U₁ U₂ : Finset V, Disjoint U₁ U₂ ∧ U₁.card + U₂.card ≤ 2*(q*(b*ell)) ∧
      IsPool G U₁ q (k+2) ∧ IsPool G U₂ q (k+2) := by
  classical
  have full := layer_full G h.order hc h.degree h.erosion h.depth
  have hd (x : V) : 2*m ≤ (nbr G univ x).card :=
    (show 2*m ≤ s by have := h.degree; omega).trans (min_degree G h.order hc x)
  obtain ⟨U₁,U₂,hdj,hsize,h₁,h₂⟩ := two_multihits (tests G (2*m)) h.test_pos h.batch_pos h.batch
    ((tests_card G _).trans_lt h.phases) (tests_large G hd) h.room
  exact ⟨U₁,U₂,hdj,hsize,pool_of_tests h.quota_pos full h₁,pool_of_tests h.quota_pos full h₂⟩

open scoped Classical in
/-- Exact integer-power formulation of cut expansion at `n^(19/20)`. There is
no rounding of the expansion before multiplying by the smaller shore size. -/
def Expands19_20 (G : SimpleGraph V) : Prop := ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = univ →
  (Fintype.card V)^19 * (min X.card Y.card)^20 ≤ (cut G X Y)^20

/-- Present the partition equality with the caller's decidable equality instance. -/
theorem expands19_20_iff [DecidableEq V] : Expands19_20 G ↔
    ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = univ →
      (Fintype.card V)^19 * (min X.card Y.card)^20 ≤ (cut G X Y)^20 := by
  constructor <;> intro h X Y hd hu <;> apply h X Y hd <;>
    ext v <;> simpa only [mem_union] using Finset.ext_iff.mp hu v

/-- In particular, an integer cut-expansion certificate as returned by the dense
selector suffices when `w^20 ≥ n^19`. -/
theorem expands19_20_of_cutExpands {w : ℕ} (hw : (Fintype.card V)^19 ≤ w^20)
    (hc : CutExpands G univ w) : Expands19_20 G := by
  intro X Y hd hu
  calc _ ≤ w^20 * (min X.card Y.card)^20 := Nat.mul_le_mul_right _ hw
       _ = _ := (mul_pow ..).symm
       _ ≤ _ := Nat.pow_le_pow_left (hc X Y hd hu) 20

/-- Every sufficiently large graph expanding at `n^(19/20)` has two disjoint
pools of *combined* size at most `n^(4/5)`. The path bound is `19*n^(1/10)`.
All comparisons here are in `ℕ`, using equivalent cleared powers. -/
theorem exists_terminal_pools (hn : 10000^100 ≤ Fintype.card V) (hc : Expands19_20 G) :
    ∃ (U₁ U₂ : Finset V) (L : ℕ), Disjoint U₁ U₂ ∧
      (U₁.card+U₂.card)^5 ≤ (Fintype.card V)^4 ∧ L^10 ≤ 19^10*Fintype.card V ∧
      IsPool G U₁ (quota (Fintype.card V)) L ∧ IsPool G U₂ (quota (Fintype.card V)) L := by
  obtain ⟨d,hd,lo,hi⟩ := exists_scale hn
  have cut_d : CutExpands G univ (d^95) := by
    intro X Y hdj hu
    apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
    calc
      (d^95 * min X.card Y.card)^20 = (d^100)^19 * (min X.card Y.card)^20 := by
        rw [mul_pow]; simp only [← pow_mul]
      _ ≤ (Fintype.card V)^19 * (min X.card Y.card)^20 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 19)
      _ ≤ _ := hc X Y hdj hu
  obtain ⟨budget,size,length⟩ := standard_budget hd lo hi
  obtain ⟨U,W,hUW,hsize,hU,hW⟩ := exists_pools_of_budget G budget cut_d
  exact ⟨U,W,_,hUW,(Nat.pow_le_pow_left hsize 5).trans size,length,hU,hW⟩

private theorem rat_pow (n a b : ℕ) (hb : b ≠ 0) :
    ((n : ℝ)^((a : ℝ)/b))^b = (n : ℝ)^a := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb),Real.rpow_natCast]

theorem quota_eq_ceil (n : ℕ) : quota n = ⌈(n : ℝ)^((2 : ℝ)/3)⌉₊ := by
  have iff_cube (t : ℕ) : (n : ℝ)^((2 : ℝ)/3) ≤ t ↔ n^2 ≤ t^3 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg t) (by decide : 3 ≠ 0)]
    rw [show ((n : ℝ)^((2 : ℝ)/3))^3 = (n : ℝ)^2 from rat_pow n 2 3 (by decide)]
    exact_mod_cast Iff.rfl
  exact le_antisymm (quota_min ((iff_cube _).mp (Nat.le_ceil _)))
    (Nat.ceil_le.mpr ((iff_cube _).mpr (quota_spec n)))

/-- Real-exponent API. No regularity, minimum degree, order rounding, or named
integer expansion witness is required in addition to the stated cut hypothesis. -/
theorem exists_terminal_pools_real [DecidableEq V] (hn : 10000^100 ≤ Fintype.card V)
    (hc : ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = univ →
      (Fintype.card V : ℝ)^((19 : ℝ)/20) * (min X.card Y.card : ℕ) ≤ (cut G X Y : ℝ)) :
    ∃ (U₁ U₂ : Finset V) (L : ℕ), Disjoint U₁ U₂ ∧
      ((U₁.card+U₂.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ)^((4 : ℝ)/5) ∧
      (L : ℝ) ≤ 19*(Fintype.card V : ℝ)^((1 : ℝ)/10) ∧
      IsPool G U₁ ⌈(Fintype.card V : ℝ)^((2 : ℝ)/3)⌉₊ L ∧
      IsPool G U₂ ⌈(Fintype.card V : ℝ)^((2 : ℝ)/3)⌉₊ L := by
  let n := Fintype.card V
  have hpow : Expands19_20 G := by
    apply (expands19_20_iff G).mpr
    intro X Y hd hu
    have hp := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      (hc X Y hd hu) 20
    rw [mul_pow,show ((n : ℝ)^((19 : ℝ)/20))^20 = (n : ℝ)^19 from rat_pow n 19 20 (by decide)] at hp
    exact_mod_cast hp
  obtain ⟨U,W,L,hUW,hsize,hl,hU,hW⟩ := exists_terminal_pools G hn hpow
  refine ⟨U,W,L,hUW,?_,?_,quota_eq_ceil n ▸ hU,quota_eq_ceil n ▸ hW⟩
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by decide : 5 ≠ 0)).mp
    rw [show ((n : ℝ)^((4 : ℝ)/5))^5 = (n : ℝ)^4 from rat_pow n 4 5 (by decide)]
    exact_mod_cast hsize
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 10 ≠ 0)).mp
    rw [mul_pow,show ((n : ℝ)^((1 : ℝ)/10))^10 = (n : ℝ)^1 by simpa only [Nat.cast_one,Nat.cast_ofNat] using rat_pow n 1 10 (by decide),pow_one]
    exact_mod_cast hl

end EG184.Pools
