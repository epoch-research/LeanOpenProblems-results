import Submission.Port
import Submission.BlockDet

namespace E1Construction

open scoped BigOperators Matrix

/-- Choose the outer branching factor before setting the tolerance for the inner
matrix. This lets us prescribe the normalized determinant at each finite depth. -/
private theorem branch_choice {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hC : 1 < C) :
    ∃ b : ℕ, Odd b ∧ ∃ c : ℝ, 1 < c ∧ c ^ b * (1 + q ^ b) = C := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hC) hq'
  let b := 2 * n + 1
  have hb : b ≠ 0 := by simp [b]
  have hpow : q ^ b ≤ q ^ n := pow_le_pow_of_le_one hq hq'.le (by dsimp [b]; omega)
  have hpos : 0 < 1 + q ^ b := by positivity
  have hdiv : 1 < C / (1 + q ^ b) := (one_lt_div hpos).mpr (by linarith)
  refine ⟨b, ⟨n, rfl⟩, (C / (1 + q ^ b)) ^ (b : ℝ)⁻¹, ?_, ?_⟩
  · exact Real.one_lt_rpow hdiv (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)))
  · rw [Real.rpow_inv_natCast_pow (by linarith : 0 ≤ C / (1 + q ^ b)) hb,
      div_mul_cancel₀ _ hpos.ne']

private theorem coupled_mulVec {J : Type*} [Fintype J] [DecidableEq J] {b : ℕ} [NeZero b]
    (G : Matrix J J ℤ) (r : J) :
    (coupled (b := b) G r).mulVec = SinglePort.block b G.mulVec r := by
  funext z a
  obtain ⟨u, i⟩ := a
  by_cases hi : i = r <;>
    simp [coupled, SinglePort.block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel, hi]
  rw [Finset.sum_comm]; simp

private theorem columns_of_mass {J : Type*} [Fintype J] [DecidableEq J] (G : Matrix J J ℤ)
    {s : ℤ} (h : SinglePort.Mass G.mulVec s) (j : J) : ∑ i, G i j = s := by
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_one] using h (Pi.single j 1)

/-- A finite pointed matrix at column sum `s`, with normalized determinant at most `C`. -/
private structure Stage (s : ℕ) (C : ℝ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  G : Matrix J J ℤ
  r : J
  ok : SinglePort.Port G.mulVec r ∧ SinglePort.Cube G.mulVec ∧
    SinglePort.NegMap G.mulVec ∧ SinglePort.Mass G.mulVec (s : ℤ)
  pos : (0 : ℝ) < G.det
  bound : (G.det : ℝ) / 2 ^ Fintype.card J ≤ C

private theorem stage_seed {C : ℝ} (hC : 1 < C) : Nonempty (Stage 2 C) := by
  let G : Matrix Unit Unit ℤ := fun _ _ => 2
  have ha : G.mulVec = SinglePort.seed := by
    funext z i
    simp [G, SinglePort.seed, Matrix.mulVec, dotProduct]
  have hd : G.det = 2 := Matrix.det_eq_elem_of_subsingleton G ()
  refine ⟨{ J := Unit, G := G, r := (), ok := ?_, pos := ?_, bound := ?_ }⟩
  · rw [ha]; exact SinglePort.seed_ok
  · norm_num [hd]
  · rw [hd]; simpa using hC.le

private theorem stage_next {s b : ℕ} [NeZero b] {C c : ℝ} (hb : Odd b) (hs : 0 < s)
    (hchoice : c ^ b * (1 + (1 / (s : ℝ)) ^ b) = C) (A : Stage s c) :
    Nonempty (Stage (s + 1) C) := by
  let := A.fin
  let := A.dec
  let H := coupled (b := b) A.G A.r
  have hdet : (H.det : ℝ) = (A.G.det : ℝ) ^ b * (1 + (1 / (s : ℝ)) ^ b) := by
    simpa only [H, Int.cast_natCast] using coupled_det hb A.G A.r (s : ℤ)
      (by exact_mod_cast hs) (columns_of_mass _ A.ok.2.2.2)
  have hpos : (0 : ℝ) < A.G.det := A.pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨{ J := ZMod b × A.J, G := H, r := (0, A.r), ok := ?_, pos := ?_, bound := ?_ }⟩
  · rw [show H.mulVec = _ from coupled_mulVec A.G A.r, Nat.cast_add_one]
    exact SinglePort.block_ok hb A.ok
  · rw [hdet]; positivity
  · rw [hdet, Fintype.card_prod, ZMod.card, Nat.mul_comm b, pow_mul,
      mul_div_right_comm, ← div_pow, ← hchoice]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) A.bound b) (by positivity)

/-- At any fixed depth, the normalized determinant can be made arbitrarily close to one
from above, even though the column sum increases by one at each step. -/
private theorem stages (k : ℕ) : ∀ C : ℝ, 1 < C → Nonempty (Stage (k + 2) C) := by
  induction k with
  | zero => intro C hC; exact stage_seed hC
  | succ k ih =>
    intro C hC
    let s := k + 2
    have hs : (1 : ℝ) < s := by exact_mod_cast (by dsimp [s]; omega : 1 < s)
    obtain ⟨b, hb, c, hc, hchoice⟩ := branch_choice (q := 1 / (s : ℝ))
      (by positivity) ((div_lt_one (by linarith)).mpr hs) hC
    let : NeZero b := ⟨by obtain ⟨n, rfl⟩ := hb; omega⟩
    obtain ⟨A⟩ := ih c hc
    exact stage_next hb (by dsimp [s]; omega : 0 < s) hchoice A

/-- Relabel a pointed stage by `Fin (d + 1)`. The port supplies nonemptiness and the
cube condition pulls back along the same equivalence on the rows and columns. -/
private theorem realize_stage {s : ℕ} {C : ℝ} (A : Stage s C) :
    ∃ (d : ℕ) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ),
      (∀ j, ∑ i, G i j = (s : ℤ)) ∧
      (∀ z : Fin (d + 1) → ℤ, (∀ i, |(G *ᵥ z) i| < 2) → z = 0) ∧
      0 < G.det ∧ (G.det : ℝ) ≤ C * 2 ^ (d + 1) := by
  let := A.fin
  let := A.dec
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨A.r⟩).ne'
  have hd' : Fintype.card A.J = d + 1 := hd
  let e : Fin (d + 1) ≃ A.J := (Fintype.equivFinOfCardEq hd).symm
  refine ⟨d, A.G.submatrix e e, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (e.sum_comp (fun i => A.G i (e j))).trans (columns_of_mass _ A.ok.2.2.2 (e j))
  · intro z hz
    have hz' : ∀ i, -2 < (A.G *ᵥ (z ∘ e.symm)) i ∧ (A.G *ᵥ (z ∘ e.symm)) i < 2 := by
      intro i
      simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_apply, Equiv.apply_symm_apply]
        using abs_lt.mp (hz (e.symm i))
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using
      A.ok.2.1 (z ∘ e.symm) hz' (e i)
  · rw [Matrix.det_submatrix_equiv_self]
    exact_mod_cast A.pos
  · rw [Matrix.det_submatrix_equiv_self, ← hd']
    exact (div_le_iff₀ (by positivity)).mp A.bound

/-- Doubled integer matrices with uniform column sum and no nonzero lattice point
in the open cube, whose determinants are arbitrarily small relative to `s * 2^d`. -/
theorem exists_small (ε : ℝ) (he : 0 < ε) :
    ∃ (d s : ℕ) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ), 0 < s ∧
      (∀ j, ∑ i, G i j = (s : ℤ)) ∧
      (∀ z : Fin (d + 1) → ℤ, (∀ i, |(G *ᵥ z) i| < 2) → z = 0) ∧
      0 < G.det ∧ (G.det : ℝ) < ε * s * 2 ^ d := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hlarge : (4 : ℝ) < ε * (k + 2 : ℕ) := by
    have := (div_lt_iff₀ he).mp hk
    push_cast
    nlinarith
  obtain ⟨A⟩ := stages k 2 (by norm_num)
  obtain ⟨d, G, hsum, hcube, hdpos, hbound⟩ := realize_stage A
  refine ⟨d, k + 2, G, by omega, hsum, hcube, hdpos, hbound.trans_lt ?_⟩
  calc
    (2 : ℝ) * 2 ^ (d + 1) = 4 * 2 ^ d := by rw [pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_right hlarge (by positivity)

end E1Construction
