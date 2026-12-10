import FormalConjecturesUtil

/-!
# Counting simultaneous sums in two mixed radices

The two lanes may have different bases. At each cell, `A` tests the digits of the
first summand across lanes, and `B` tests the digits of the second. The two sums
have separate carries. `globalCountTo_succ` splits actual bounded integers into
a low digit and a quotient, keeping an arbitrary predicate on the final carries.
`globalCount_bounds` needs bounds only on the *total* mass of each local row,
not bounds on its individual outgoing carries.
-/

namespace Erdos66.Radix

open Finset

/-- Product of the first `j` bases, with position zero least significant. -/
def prodBase (q : ℕ → ℕ) (j : ℕ) : ℕ := ∏ h ∈ range j, q h

/-- Digit at position `i` of an actual natural number `a`. -/
def digit (q : ℕ → ℕ) (i a : ℕ) : ℕ := a / prodBase q i % q i

/-- Drop position zero of a sequence of bases, predicates, or bounds. -/
def tail {α : Type*} (s : ℕ → α) (i : ℕ) : α := s (i + 1)

@[simp] theorem prodBase_zero (q : ℕ → ℕ) : prodBase q 0 = 1 := by simp [prodBase]

theorem prodBase_pos (q : ℕ → ℕ) (j : ℕ) (hq : ∀ i < j, 0 < q i) : 0 < prodBase q j :=
  prod_pos fun i hi ↦ hq i (mem_range.mp hi)

theorem digit_lt (q : ℕ → ℕ) (i a : ℕ) (hq : 0 < q i) : digit q i a < q i := Nat.mod_lt _ hq

theorem prodBase_succ (q : ℕ → ℕ) (j : ℕ) :
    prodBase q (j + 1) = prodBase q j * q j := prod_range_succ q j

theorem prodBase_succ_tail (q : ℕ → ℕ) (j : ℕ) :
    prodBase q (j + 1) = q 0 * prodBase (tail q) j := by
  rw [prodBase, prod_range_succ', mul_comm]; rfl

@[simp] theorem digit_zero (q : ℕ → ℕ) (a : ℕ) : digit q 0 a = a % q 0 := by
  simp [digit]

theorem digit_succ (q : ℕ → ℕ) (i a : ℕ) :
    digit q (i + 1) a = digit (tail q) i (a / q 0) := by
  simp only [digit, prodBase_succ_tail, Nat.div_div_eq_div_mul, tail]

/-- Two ordered summands `(x,y)`, `(x',y')`, bounded in their respective lanes. -/
@[ext] structure Quad (k m : ℕ) where
  x : Fin k
  x' : Fin k
  y : Fin m
  y' : Fin m
  deriving DecidableEq, Fintype

/-- First-lane sum, including the incoming carry. -/
def Quad.sumK {k m : ℕ} (z : Quad k m) (b : ℕ) : ℕ := z.x.val + z.x'.val + b

/-- Second-lane sum, including the incoming carry. -/
def Quad.sumM {k m : ℕ} (z : Quad k m) (b : ℕ) : ℕ := z.y.val + z.y'.val + b

theorem Quad.carryK_le_one {k m b : ℕ} (z : Quad k m) (hb : b ≤ 1) : z.sumK b / k ≤ 1 := by
  apply Nat.le_of_lt_succ <| Nat.div_lt_of_lt_mul ?_
  have := z.x.isLt
  have := z.x'.isLt
  unfold Quad.sumK
  omega

theorem Quad.carryM_le_one {k m b : ℕ} (z : Quad k m) (hb : b ≤ 1) : z.sumM b / m ≤ 1 := by
  apply Nat.le_of_lt_succ <| Nat.div_lt_of_lt_mul ?_
  have := z.y.isLt
  have := z.y'.isLt
  unfold Quad.sumM
  omega

/-- Local digit choices with prescribed residues `t,p`; outgoing carries are free. -/
noncomputable def rowSet (k m : ℕ) (A B : ℕ → ℕ → Prop) (t p b1 b2 : ℕ) : Finset (Quad k m) := by
  classical
  exact univ.filter fun z ↦ z.sumK b1 % k = t ∧ z.sumM b2 % m = p ∧
    A z.x z.y ∧ B z.x' z.y'

/-- Total local row mass (no restriction on the two outgoing bits). -/
noncomputable def rowCount (k m : ℕ) (A B : ℕ → ℕ → Prop) (t p b1 b2 : ℕ) : ℕ :=
  (rowSet k m A B t p b1 b2).card

/-- Actual integer solutions. `t,p` are full natural-number targets, not lists
of digits. `F` tests the two integer quotients after the highest position. -/
noncomputable def globalSet (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) (F : ℕ → ℕ → Prop) : Finset (Quad (prodBase K j) (prodBase M j)) := by
  classical
  exact univ.filter fun z ↦
    z.sumK b1 % prodBase K j = t % prodBase K j ∧
    z.sumM b2 % prodBase M j = p % prodBase M j ∧
    (∀ i < j, A i (digit K i z.x) (digit M i z.y) ∧ B i (digit K i z.x') (digit M i z.y')) ∧
    F (z.sumK b1 / prodBase K j) (z.sumM b2 / prodBase M j)

/-- Global count with a terminal test on the final carries. -/
noncomputable def globalCountTo (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) (F : ℕ → ℕ → Prop) : ℕ := (globalSet K M A B j t p b1 b2 F).card

/-- Global count with the two final carries unrestricted. -/
noncomputable def globalCount (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) : ℕ := globalCountTo K M A B j t p b1 b2 (fun _ _ ↦ True)

/- Splitting off the least significant cell. -/

private def packLane (q : ℕ → ℕ) (j : ℕ) :
    Fin (q 0) × Fin (prodBase (tail q) j) ≃ Fin (prodBase q (j + 1)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans
    (finCongr (by rw [prodBase_succ_tail, mul_comm])))

private theorem pack_val (q : ℕ → ℕ) (j : ℕ) (l : Fin (q 0)) (h : Fin (prodBase (tail q) j)) :
    (packLane q j (l, h)).val = l.val + q 0 * h.val := rfl

private theorem pack_low_digit (q : ℕ → ℕ) (j : ℕ) (l : Fin (q 0)) (h : Fin (prodBase (tail q) j)) :
    digit q 0 (packLane q j (l, h)) = l := by
  rw [digit_zero, pack_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.isLt]

private theorem pack_high_digit (q : ℕ → ℕ) (j i : ℕ) (l : Fin (q 0)) (h : Fin (prodBase (tail q) j)) :
    digit q (i + 1) (packLane q j (l, h)) = digit (tail q) i h := by
  rw [digit_succ, pack_val, Nat.add_mul_div_left _ _ l.pos, Nat.div_eq_of_lt l.isLt, Nat.zero_add]

/-- Reassemble the four actual integers from their bottom digits and quotients. -/
private def packQuad (K M : ℕ → ℕ) (j : ℕ) :
    Quad (K 0) (M 0) × Quad (prodBase (tail K) j) (prodBase (tail M) j) ≃
    Quad (prodBase K (j + 1)) (prodBase M (j + 1)) where
  toFun z := ⟨packLane K j (z.1.x, z.2.x), packLane K j (z.1.x', z.2.x'),
    packLane M j (z.1.y, z.2.y), packLane M j (z.1.y', z.2.y')⟩
  invFun z := (⟨((packLane K j).symm z.x).1, ((packLane K j).symm z.x').1,
    ((packLane M j).symm z.y).1, ((packLane M j).symm z.y').1⟩,
    ⟨((packLane K j).symm z.x).2, ((packLane K j).symm z.x').2,
    ((packLane M j).symm z.y).2, ((packLane M j).symm z.y').2⟩)
  left_inv := by rintro ⟨l, h⟩; simp
  right_inv := by intro z; simp

private theorem mod_prod_eq_iff (a t k n : ℕ) :
    a % (k * n) = t % (k * n) ↔ a % k = t % k ∧ a / k % n = t / k % n := by
  refine ⟨fun e ↦ ⟨?_, ?_⟩, fun ⟨el, eh⟩ ↦ ?_⟩
  · simpa only [Nat.mod_mul_right_mod] using congrArg (· % k) e
  · simpa only [Nat.mod_mul_right_div_self] using congrArg (· / k) e
  · rw [Nat.mod_mul (x := a), Nat.mod_mul (x := t), el, eh]

private theorem split_residue {k : ℕ} (hk : 0 < k) (n l h t : ℕ) :
    (l + k * h) % (k * n) = t % (k * n) ↔ l % k = t % k ∧ (h + l / k) % n = t / k % n := by
  rw [mod_prod_eq_iff, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hk, Nat.add_comm (l / k)]

private theorem split_quotient {k : ℕ} (hk : 0 < k) (n l h : ℕ) :
    (l + k * h) / (k * n) = (h + l / k) / n := by
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hk, Nat.add_comm (l / k)]

private theorem pack_sumK (K M : ℕ → ℕ) (j b : ℕ) (l : Quad (K 0) (M 0))
    (h : Quad (prodBase (tail K) j) (prodBase (tail M) j)) :
    (packQuad K M j (l, h)).sumK b = l.sumK b + K 0 * (h.x.val + h.x'.val) := by
  change (l.x.val + K 0 * h.x.val) + (l.x'.val + K 0 * h.x'.val) + b =
    (l.x.val + l.x'.val + b) + K 0 * (h.x.val + h.x'.val)
  ring

private theorem pack_sumM (K M : ℕ → ℕ) (j b : ℕ) (l : Quad (K 0) (M 0))
    (h : Quad (prodBase (tail K) j) (prodBase (tail M) j)) :
    (packQuad K M j (l, h)).sumM b = l.sumM b + M 0 * (h.y.val + h.y'.val) := by
  change (l.y.val + M 0 * h.y.val) + (l.y'.val + M 0 * h.y'.val) + b =
    (l.y.val + l.y'.val + b) + M 0 * (h.y.val + h.y'.val)
  ring

private theorem mem_packQuad (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) (F : ℕ → ℕ → Prop) (l : Quad (K 0) (M 0))
    (h : Quad (prodBase (tail K) j) (prodBase (tail M) j)) :
    packQuad K M j (l, h) ∈ globalSet K M A B (j + 1) t p b1 b2 F ↔
      l ∈ rowSet (K 0) (M 0) (A 0) (B 0) (digit K 0 t) (digit M 0 p) b1 b2 ∧
      h ∈ globalSet (tail K) (tail M) (tail A) (tail B) j (t / K 0) (p / M 0)
        (l.sumK b1 / K 0) (l.sumM b2 / M 0) F := by
  classical
  simp only [globalSet, rowSet, mem_filter, mem_univ, true_and, pack_sumK, pack_sumM]
  simp only [prodBase_succ_tail, split_residue l.x.pos, split_residue l.y.pos,
    split_quotient l.x.pos, split_quotient l.y.pos, Nat.forall_lt_succ_left]
  simp only [packQuad, Equiv.coe_fn_mk, pack_low_digit, pack_high_digit, digit_zero K t, digit_zero M p,
    Quad.sumK, Quad.sumM, tail]
  tauto

/-- Exact low-to-high recurrence on actual positional integers. The target of
the remaining positions is the quotient of the *actual* target in that lane.
Initial carries may be arbitrary naturals; `F` need not factor by lane. -/
theorem globalCountTo_succ (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) (F : ℕ → ℕ → Prop) :
    globalCountTo K M A B (j + 1) t p b1 b2 F =
      ∑ l ∈ rowSet (K 0) (M 0) (A 0) (B 0) (digit K 0 t) (digit M 0 p) b1 b2,
        globalCountTo (tail K) (tail M) (tail A) (tail B) j (t / K 0) (p / M 0)
          (l.sumK b1 / K 0) (l.sumM b2 / M 0) F := by
  classical
  unfold globalCountTo
  rw [← card_sigma]
  symm
  apply card_equiv ((Equiv.sigmaEquivProd _ _).trans (packQuad K M j))
  rintro ⟨l, h⟩
  exact mem_sigma.trans (mem_packQuad K M A B j t p b1 b2 F l h).symm

private instance : Unique (Quad 1 1) where
  default := ⟨0, 0, 0, 0⟩
  uniq _ := by apply Quad.ext <;> exact Subsingleton.elim _ _

open Classical in
@[simp] theorem globalCountTo_zero (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (t p b1 b2 : ℕ) (F : ℕ → ℕ → Prop) :
    globalCountTo K M A B 0 t p b1 b2 F = if F b1 b2 then 1 else 0 := by
  unfold globalCountTo globalSet
  rw [prodBase_zero, prodBase_zero]
  by_cases hf : F b1 b2 <;> simp [Quad.sumK, Quad.sumM, Fin.val_eq_zero, Nat.mod_one, hf]

@[simp] theorem globalCount_zero (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (t p b1 b2 : ℕ) :
    globalCount K M A B 0 t p b1 b2 = 1 := by simp [globalCount]

theorem globalCount_succ (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (j t p b1 b2 : ℕ) :
    globalCount K M A B (j + 1) t p b1 b2 =
      ∑ l ∈ rowSet (K 0) (M 0) (A 0) (B 0) (digit K 0 t) (digit M 0 p) b1 b2,
        globalCount (tail K) (tail M) (tail A) (tail B) j (t / K 0) (p / M 0)
          (l.sumK b1 / K 0) (l.sumM b2 / M 0) :=
  globalCountTo_succ K M A B j t p b1 b2 _

private theorem sum_row_bounds {α : Type*} (s : Finset α) (w : α → ℕ)
    {l₀ u₀ l u : ℝ} (hs : (s.card : ℝ) ∈ Set.Icc l₀ u₀) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hw : ∀ a ∈ s, (w a : ℝ) ∈ Set.Icc l u) :
    ((∑ a ∈ s, w a : ℕ) : ℝ) ∈ Set.Icc (l * l₀) (u * u₀) := by
  rw [Nat.cast_sum]
  have hconst (c : ℝ) : (∑ _a ∈ s, c) = c * (s.card : ℝ) := by simp [mul_comm]
  constructor
  · calc
      l * l₀ ≤ l * (s.card : ℝ) := mul_le_mul_of_nonneg_left hs.1 hl
      _ = ∑ _a ∈ s, l := (hconst _).symm
      _ ≤ _ := sum_le_sum fun a ha ↦ (hw a ha).1
  · calc
      _ ≤ ∑ _a ∈ s, u := sum_le_sum fun a ha ↦ (hw a ha).2
      _ = u * (s.card : ℝ) := hconst _
      _ ≤ u * u₀ := mul_le_mul_of_nonneg_left hs.2 hu

/-- Product bounds for the number of actual bounded quadruples, with given
initial bits and unrestricted final carries. Each local hypothesis concerns
only the row mass summed over *all* outgoing carries, at the digits of the
same full targets `t,p` used by `globalCount`. -/
theorem globalCount_bounds (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) (L U : ℕ → ℝ) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1)
    (hL : ∀ i < j, 0 ≤ L i)
    (hrow : ∀ i < j, ∀ c1 ≤ 1, ∀ c2 ≤ 1,
      (rowCount (K i) (M i) (A i) (B i) (digit K i t) (digit M i p) c1 c2 : ℝ) ∈
        Set.Icc (L i) (U i)) :
    (globalCount K M A B j t p b1 b2 : ℝ) ∈
      Set.Icc (∏ i ∈ range j, L i) (∏ i ∈ range j, U i) := by
  induction j generalizing K M A B t p b1 b2 L U with
  | zero => simp
  | succ j ih =>
    have hU (i : ℕ) (hi : i < j + 1) : 0 ≤ U i :=
      (Nat.cast_nonneg _).trans (hrow i hi 0 (by decide) 0 (by decide)).2
    rw [globalCount_succ, prod_range_succ' L, prod_range_succ' U]
    apply sum_row_bounds
    · exact hrow 0 (Nat.zero_lt_succ j) b1 hb1 b2 hb2
    · exact prod_nonneg fun i hi ↦ hL _ (Nat.succ_lt_succ (mem_range.mp hi))
    · exact prod_nonneg fun i hi ↦ hU _ (Nat.succ_lt_succ (mem_range.mp hi))
    · intro l _
      apply ih (L := tail L) (U := tail U)
      · exact l.carryK_le_one hb1
      · exact l.carryM_le_one hb2
      · exact fun i hi ↦ hL _ (Nat.succ_lt_succ hi)
      · intro i hi c1 hc1 c2 hc2
        simpa only [digit_succ, tail] using hrow (i + 1) (Nat.succ_lt_succ hi) c1 hc1 c2 hc2

/-- Decompose the unrestricted count into its four exact terminal-carry counts.
These four counts need not satisfy the product lower bound individually. -/
theorem globalCount_eq_sum_final (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop)
    (j t p b1 b2 : ℕ) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    globalCount K M A B j t p b1 b2 = ∑ c : Fin 2 × Fin 2,
      globalCountTo K M A B j t p b1 b2 (fun u v ↦ u = c.1.val ∧ v = c.2.val) := by
  classical
  let S := globalSet K M A B j t p b1 b2 (fun _ _ ↦ True)
  let f (z : Quad (prodBase K j) (prodBase M j)) : Fin 2 × Fin 2 :=
    (⟨_, Nat.lt_succ_of_le (z.carryK_le_one hb1)⟩, ⟨_, Nat.lt_succ_of_le (z.carryM_le_one hb2)⟩)
  calc globalCount K M A B j t p b1 b2 = S.card := rfl
       _ = ∑ c : Fin 2 × Fin 2, (S.filter (fun z ↦ f z = c)).card :=
         card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
       _ = _ := by
         apply sum_congr rfl
         intro c _
         apply congrArg Finset.card
         ext z
         simp only [S, globalSet, mem_filter, mem_univ, true_and, and_true, Prod.ext_iff,
           Fin.ext_iff, f, and_assoc]

open Classical in
/-- Testing the final carries against the quotients of the actual targets turns
both modular constraints into equalities of natural numbers. -/
theorem globalCountTo_exact (K M : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → Prop) (j t p b1 b2 : ℕ) :
    globalCountTo K M A B j t p b1 b2
        (fun u v ↦ u = t / prodBase K j ∧ v = p / prodBase M j) =
      (univ.filter fun z : Quad (prodBase K j) (prodBase M j) ↦
        z.sumK b1 = t ∧ z.sumM b2 = p ∧ ∀ i < j,
          A i (digit K i z.x) (digit M i z.y) ∧ B i (digit K i z.x') (digit M i z.y')).card := by
  have joinEq (a n k : ℕ) (hm : a % k = n % k) (hd : a / k = n / k) : a = n :=
    calc a = a % k + k * (a / k) := (Nat.mod_add_div _ _).symm
         _ = n % k + k * (n / k) := by rw [hm, hd]
         _ = n := Nat.mod_add_div _ _
  apply congrArg Finset.card
  ext z
  simp only [globalSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hk, hm, hAB, ck, cm⟩
    exact ⟨joinEq _ _ _ hk ck, joinEq _ _ _ hm cm, hAB⟩
  · rintro ⟨hk, hm, hAB⟩
    rw [hk, hm]
    exact ⟨rfl, rfl, hAB, rfl, rfl⟩

end Erdos66.Radix
