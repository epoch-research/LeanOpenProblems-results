import Mathlib

namespace E1

namespace Haar

/-- Fair-branching mass that reaches the time limit before hitting either barrier. -/
private noncomputable def miss (h : ℤ) : ℕ → ℤ → ℝ
  | 0, w => if |w| = h then 0 else 1
  | n + 1, w => if |w| = h then 0 else (miss h n (w-1) + miss h n (w+1))/2

private theorem miss_bounds (h : ℤ) (n : ℕ) (w : ℤ) :
    0 ≤ miss h n w ∧ miss h n w ≤ 1 := by
  induction n generalizing w with
  | zero => simp only [miss]; split <;> norm_num
  | succ n ih =>
    by_cases e : |w| = h
    · simp [miss, e]
    · rw [miss, if_neg e]
      obtain ⟨l₀,l₁⟩ := ih (w-1)
      obtain ⟨r₀,r₁⟩ := ih (w+1)
      constructor <;> linarith

private theorem pot_nonneg {h w : ℤ} (hw : |w| ≤ h) :
    0 ≤ ((h : ℝ) - w) * (h + w) := by
  have hb := abs_le.mp hw
  apply mul_nonneg <;> exact_mod_cast (by omega : (0:ℤ) ≤ _)

/-- Before absorption the average of the two child potentials is the parent potential minus one. -/
private theorem miss_time (h : ℤ) (n : ℕ) (w : ℤ) (hw : |w| ≤ h) :
    ((n : ℝ) + 1) * miss h n w ≤ ((h : ℝ) - w) * (h + w) := by
  induction n generalizing w with
  | zero =>
    by_cases e : |w| = h
    · simpa [miss, e] using pot_nonneg hw
    · have hi := abs_lt.mp (lt_of_le_of_ne hw e)
      have hl : (1:ℝ) ≤ h - (w:ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ h-w)
      have hr : (1:ℝ) ≤ h + (w:ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ h+w)
      simpa [miss, e] using mul_le_mul hl hr (by norm_num) (by linarith)
  | succ n ih =>
    by_cases e : |w| = h
    · simpa [miss, e] using pot_nonneg hw
    · have hi := abs_lt.mp (lt_of_le_of_ne hw e)
      have hl : |w-1| ≤ h := abs_le.mpr (by omega)
      have hr : |w+1| ≤ h := abs_le.mpr (by omega)
      have il := ih (w-1) hl
      have ir := ih (w+1) hr
      rw [miss, if_neg e, Nat.cast_succ]
      push_cast at il ir
      linarith only [il, ir, (miss_bounds h n (w-1)).2, (miss_bounds h n (w+1)).2]

section Join

open Matrix
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private def neutral (a : α) (A : Matrix α α ℤ) := A.updateRow a (fun _ => 1)

private def line (a : α) (v : β → ℤ) : Matrix α β ℤ :=
  fun i j => if i = a then v j else 0

/-- Put the combined distinguished row at `inl a`, and the right-minus-left difference at `inr b`. -/
private def join (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ) :
    Matrix (α ⊕ β) (α ⊕ β) ℤ :=
  fromBlocks A (line a (C b)) (line b (fun _ => -1)) (neutral b C)

omit [Fintype α] [Fintype β] in
private theorem neutral_join (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ) :
    neutral (.inl a) (join a b A C) = join a b (neutral a A) (neutral b C) := by
  ext (i|i) (j|j) <;> simp [join, neutral, line, updateRow_apply]
  split_ifs <;> rfl

/-- Split the distinguished row into its two supported halves. Each term is a block triangular
matrix, in the second case after interchanging the two distinguished child rows. -/
private theorem det_join (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ) :
    (join a b A C).det = A.det * (neutral b C).det + (neutral a A).det * C.det := by
  let M := join a b A C
  let x : α ⊕ β → ℤ := Sum.elim (A a) (fun _ => 0)
  let y : α ⊕ β → ℤ := Sum.elim (fun _ => 0) (C b)
  have hrow : x + y = M (.inl a) := by
    funext j; cases j <;> simp [x, y, M, join, line]
  have hx : M.updateRow (.inl a) x =
      fromBlocks A 0 (line b (fun _ => -1)) (neutral b C) := by
    ext (i|i) (j|j) <;> simp [M, x, join, line, updateRow_apply] <;> grind
  let σ : Equiv.Perm (α ⊕ β) := Equiv.swap (.inl a) (.inr b)
  have hy : (M.updateRow (.inl a) y).submatrix σ id =
      fromBlocks (A.updateRow a (fun _ => -1)) (line a (fun _ => 1)) 0 C := by
    ext (i|i) (j|j)
    all_goals first | by_cases e : i = a | by_cases e : i = b
    all_goals simp_all [σ, Equiv.swap_apply_def, submatrix_apply, M, y, join, line, neutral,
      updateRow_apply]
  have hneg : (A.updateRow a (fun _ => -1)).det = -(neutral a A).det := by
    convert det_updateRow_smul A a (-1) (fun _ => 1) using 1 <;> simp [neutral]
    rfl
  have hswap := congrArg Matrix.det hy
  rw [det_permute, det_fromBlocks_zero₂₁, hneg] at hswap
  simp [σ, Equiv.Perm.sign_swap Sum.inl_ne_inr] at hswap
  have hh := det_updateRow_add M (.inl a) x y
  rw [hrow, updateRow_eq_self, hx, det_fromBlocks_zero₁₂] at hh
  change M.det = _
  linarith only [hh, hswap]

private theorem join_left (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ)
    (z : α ⊕ β → ℤ) (i : α) :
    ((join a b A C) *ᵥ z) (.inl i) = (A *ᵥ (z ∘ Sum.inl)) i +
      (if i = a then (C *ᵥ (z ∘ Sum.inr)) b else 0) := by
  by_cases e : i = a <;> simp [join, mulVec, dotProduct, Fintype.sum_sum_type, line, e]

private theorem join_right (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ)
    (z : α ⊕ β → ℤ) (j : β) :
    ((join a b A C) *ᵥ z) (.inr j) = (C *ᵥ (z ∘ Sum.inr)) j +
      (if j = b then (∑ k, z (.inr k)) - (∑ i, z (.inl i)) - (C *ᵥ (z ∘ Sum.inr)) b else 0) := by
  by_cases e : j = b <;>
    simp [join, mulVec, dotProduct, Fintype.sum_sum_type, line, neutral, updateRow_apply, e,
      Finset.sum_neg_distrib]
  ring

private theorem sum_join (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ)
    (z : α ⊕ β → ℤ) :
    ∑ i, ((join a b A C) *ᵥ z) i = (∑ i, (A *ᵥ (z ∘ Sum.inl)) i) +
      (∑ j, (C *ᵥ (z ∘ Sum.inr)) j) + (∑ j, z (.inr j)) - (∑ i, z (.inl i)) := by
  rw [Fintype.sum_sum_type]
  simp_rw [join_left, join_right, Finset.sum_add_distrib]
  simp; ring

end Join

section Certificate

open Matrix
variable {α β : Type} [Fintype α] [Fintype β]

/-- Under the internal difference bounds, nonnegative total mass forces the distinguished
output to dominate that mass. A unit of mass with unit distinguished output is on a hit path. -/
private def Sound (h w : ℤ) (a : α) (A : Matrix α α ℤ) : Prop :=
  ∀ z : α → ℤ, (∀ i, i ≠ a → |(A *ᵥ z) i| ≤ 1) → 0 ≤ ∑ i, z i →
    (∑ i, z i) ≤ (A *ᵥ z) a ∧ ((∑ i, z i) = 0 → z = 0) ∧
    ((∑ i, z i) = 1 → (A *ᵥ z) a = 1 → |(∑ i, (A *ᵥ z) i) + (w-1)| = h)

private def tip (c : ℤ) : Matrix Unit Unit ℤ := fun _ _ => c

private theorem sound_tip (h w c : ℤ) (hc : 1 ≤ c) (he : c = 1 → |w| = h) :
    Sound h w () (tip c) := by
  intro z _ hz
  simp only [Fintype.sum_unique, mulVec, dotProduct, tip] at hz ⊢
  change 0 ≤ z () at hz
  change z () ≤ c * z () ∧ (z () = 0 → z = 0) ∧
    (z () = 1 → c * z () = 1 → |c * z () + (w-1)| = h)
  refine ⟨by nlinarith only [hz, hc, mul_nonneg (sub_nonneg.mpr hc) hz], ?_, ?_⟩
  · intro e; funext i; cases i; exact e
  · intro e; rw [e, mul_one]; intro f; simpa [f] using he f

variable [DecidableEq α] [DecidableEq β]

private theorem sound_join (h w : ℤ) (a : α) (b : β) (A : Matrix α α ℤ) (C : Matrix β β ℤ)
    (sA : Sound h (w-1) a A) (sC : Sound h (w+1) b C) :
    Sound h w (.inl a) (join a b A C) := by
  intro z small hs
  let x := z ∘ Sum.inl (β := β)
  let y := z ∘ Sum.inr (α := α)
  let l := ∑ i, x i
  let r := ∑ j, y j
  have mass : (∑ i, z i) = l+r := Fintype.sum_sum_type z
  have pay : ((join a b A C) *ᵥ z) (.inl a) = (A *ᵥ x) a + (C *ᵥ y) b := by
    simp [join_left, x, y]
  have diff : ((join a b A C) *ᵥ z) (.inr b) = r-l := by
    rw [join_right]; simp [x, y, l, r]
  have total : (∑ i, ((join a b A C) *ᵥ z) i) =
      (∑ i, (A *ᵥ x) i) + (∑ j, (C *ᵥ y) j) + r - l := sum_join a b A C z
  have hd := small (.inr b) (by simp)
  rw [diff, abs_le] at hd
  rw [mass] at hs
  have hl : 0 ≤ l := by omega
  have hr : 0 ≤ r := by omega
  obtain ⟨al, az, au⟩ := sA x (by
    intro i hi; have e := small (.inl i) (by simpa using hi)
    rwa [join_left, if_neg hi, add_zero] at e) hl
  obtain ⟨cr, cz, cu⟩ := sC y (by
    intro j hj; have e := small (.inr j) (by simp)
    rwa [join_right, if_neg hj, add_zero] at e) hr
  change l ≤ _ at al
  change r ≤ _ at cr
  rw [mass, pay]
  refine ⟨by omega, ?_, ?_⟩
  · intro e
    have ex := az (by change l = 0; omega)
    have ey := cz (by change r = 0; omega)
    funext i
    cases i with
    | inl k => exact congrFun ex k
    | inr k => exact congrFun ey k
  · intro em ep
    rcases (show l = 1 ∧ r = 0 ∨ l = 0 ∧ r = 1 by omega) with ⟨el, er⟩ | ⟨el, er⟩
    · have ec : C *ᵥ y = 0 := by rw [cz er, mulVec_zero]
      have hit := au el (by simpa [ec] using ep)
      calc
        _ = |(∑ i, (A *ᵥ x) i) + ((w-1)-1)| := by
          congr 1; rw [total, ec, er, el]; simp; ring
        _ = h := hit
    · have ea : A *ᵥ x = 0 := by rw [az el, mulVec_zero]
      have hit := cu er (by simpa [ea] using ep)
      calc
        _ = |(∑ j, (C *ᵥ y) j) + ((w+1)-1)| := by
          congr 1; rw [total, ea, er, el]; simp
        _ = h := hit

end Certificate

/-- Both determinant formulas are tracked, since joining two trees uses the neutral
(all-ones distinguished row) determinant from the opposite child in each summand. -/
private def Block (h w : ℤ) (p : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (a : ι) (A : Matrix ι ι ℤ),
    ((neutral a A).det : ℝ) = 2^(Fintype.card ι) / 2 ∧
    (A.det : ℝ) = 2^(Fintype.card ι) / 2 * (1+p) ∧ Sound h w a A

private theorem block_tip (h w c : ℤ) (p : ℝ) (hc : 1 ≤ c) (he : c = 1 → |w| = h)
    (hp : (c : ℝ) = 1+p) : Block h w p := by
  refine ⟨Unit, inferInstance, inferInstance, (), tip c, ?_, ?_, sound_tip h w c hc he⟩
  · norm_num [neutral, Matrix.det_unique, Matrix.updateRow_apply]
  · simpa [Matrix.det_unique, tip] using hp

private theorem neutral_twice {α : Type} [DecidableEq α] (a : α) (A : Matrix α α ℤ) :
    neutral a (neutral a A) = neutral a A := Matrix.updateRow_idem ..

private theorem block_join (h w : ℤ) (p q : ℝ) (L : Block h (w-1) p) (R : Block h (w+1) q) :
    Block h w ((p+q)/2) := by
  obtain ⟨α, _, _, a, A, an, ad, ac⟩ := L
  obtain ⟨β, _, _, b, C, cn, cd, cc⟩ := R
  refine ⟨α ⊕ β, inferInstance, inferInstance, .inl a, join a b A C, ?_, ?_,
    sound_join h w a b A C ac cc⟩
  · rw [neutral_join, det_join, neutral_twice, neutral_twice]
    simp only [Int.cast_add, Int.cast_mul]
    rw [an, cn, Fintype.card_sum, pow_add]; ring
  · rw [det_join]; simp only [Int.cast_add, Int.cast_mul]
    rw [ad, an, cd, cn, Fintype.card_sum, pow_add]; ring

/-- First hit leaves get coefficient one; only when time runs out in the interior do we use two. -/
private theorem stopped (h : ℤ) (n : ℕ) (w : ℤ) : Block h w (miss h n w) := by
  induction n generalizing w with
  | zero =>
    by_cases e : |w| = h
    · rw [miss, if_pos e]; exact block_tip h w 1 0 (by decide) (fun _ => e) (by norm_num)
    · rw [miss, if_neg e]; exact block_tip h w 2 1 (by decide) (by omega) (by norm_num)
  | succ n ih =>
    by_cases e : |w| = h
    · rw [miss, if_pos e]; exact block_tip h w 1 0 (by decide) (fun _ => e) (by norm_num)
    · rw [miss, if_neg e]; exact block_join h w _ _ (ih (w-1)) (ih (w+1))

private theorem half_miss (h : ℕ) (hh : 2 ≤ h) : miss h (2*h^2) 1 ≤ 1/2 := by
  have hw : |(1 : ℤ)| ≤ (h : ℤ) := by rw [abs_one]; omega
  have ht := miss_time h (2*h^2) 1 hw
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.cast_one, Int.cast_natCast] at ht
  by_contra! e
  have hm := mul_nonneg (sq_nonneg (h : ℝ)) (sub_nonneg.mpr e.le)
  linarith only [ht, hm, (miss_bounds h (2*h^2) 1).1]

private theorem imbalance {ι : Type} [Fintype ι] (h : ℤ) (a : ι) (A : Matrix ι ι ℤ)
    (s : Sound h 1 a A) (z : ι → ℤ) (hz : ∀ i, |(A.mulVec z) i| ≤ 1) (hne : z ≠ 0) :
    |∑ i, (A.mulVec z) i| = h := by
  have poscase (v : ι → ℤ) (hv : ∀ i, |(A.mulVec v) i| ≤ 1) (hn : v ≠ 0)
      (hp : 0 ≤ ∑ i, v i) : |∑ i, (A.mulVec v) i| = h := by
    obtain ⟨hm, hzero, hone⟩ := s v (fun i _ => hv i) hp
    have bound := (abs_le.mp (hv a)).2
    have nonz : (∑ i, v i) ≠ 0 := fun e => hn (hzero e)
    have unit : (∑ i, v i) = 1 := by omega
    simpa using hone unit (by omega)
  by_cases hp : 0 ≤ ∑ i, z i
  · exact poscase z hz hne hp
  · have hn := poscase (-z) (fun i => by simpa [Matrix.mulVec_neg] using hz i)
      (neg_ne_zero.mpr hne) (by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega)
    simpa [Matrix.mulVec_neg, Finset.sum_neg_distrib] using hn

end Haar

open Haar in
/-- Stopped integer Haar block with prescribed absolute imbalance of every nonzero ternary output. -/
theorem haarBlock (h : ℕ) (hh : 2 ≤ h) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (B : Matrix ι ι ℤ),
      (B.det.natAbs : ℝ) ≤ (3/4:ℝ) * 2^(Fintype.card ι) ∧ B.det ≠ 0 ∧
      ∀ z : ι → ℤ, (∀ i, |(B.mulVec z) i| ≤ 1) → z ≠ 0 → |∑ i, (B.mulVec z) i| = h := by
  obtain ⟨ι, _, _, a, B, _, order, cert⟩ := stopped h (2*h^2) 1
  have p₀ := (miss_bounds h (2*h^2) 1).1
  have p₁ := half_miss h hh
  have pos : (0 : ℝ) < B.det := by rw [order]; exact mul_pos (by positivity) (by linarith)
  refine ⟨ι, inferInstance, inferInstance, B, ?_, ?_, imbalance h a B cert⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos pos, order]
    calc
      _ ≤ (2:ℝ)^(Fintype.card ι) / 2 * (1+1/2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · intro e; rw [e, Int.cast_zero] at pos; exact lt_irrefl _ pos

end E1
