import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A lattice from a stopped walk

On a complete binary tree, put an integer at each leaf. Record the difference of
the two child totals at each internal vertex, as well as the grand total. This
is a square integer matrix. When every difference has absolute value at most
one, a nonnegative grand total forces nonnegative totals at *every* vertex.
In particular, for a total of one we are just following a path down the tree.

Weight a leaf by 1 if its path hits a barrier in a simple symmetric walk, 2
otherwise. Replacing the grand total by the weighted total forces short
nonzero vectors to come from paths hitting a barrier (up to sign). Keeping
track of the stopping rule gives a linear functional with large absolute value
on all such vectors. The walk is only used for counting: all the estimates
below are integer inequalities.
-/

open Matrix

namespace Erdos1.Tree

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Replace two rows by their sum and their difference. -/
def fork (B : Matrix I I ℤ) (i j : I) : Matrix I I ℤ :=
  (B.updateRow i (B i + B j)).updateRow j (B i - B j)

lemma fork_det (B : Matrix I I ℤ) {i j : I} (h : i ≠ j) :
    (fork B i j).det = -2 * B.det := by
  let N := B.updateRow i (B i + B j)
  have e : B i - B j = N i + (-2 : ℤ) • N j := by
    unfold N
    rw [updateRow_self, updateRow_ne h.symm]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (N.updateRow j (B i - B j)).det = _
  rw [e, det_updateRow_add, det_updateRow_eq_zero h, zero_add, det_updateRow_smul,
    updateRow_eq_self, show N.det = B.det from det_updateRow_add_self B h]

lemma fork_first (B : Matrix I I ℤ) {i j : I} (h : i ≠ j) (x : I → ℤ) :
    (fork B i j *ᵥ x) i = (B *ᵥ x) i + (B *ᵥ x) j := by
  simp only [fork, mulVec, updateRow_ne h, updateRow_self, add_dotProduct]

lemma fork_second (B : Matrix I I ℤ) (i j : I) (x : I → ℤ) :
    (fork B i j *ᵥ x) j = (B *ᵥ x) i - (B *ᵥ x) j := by
  simp only [fork, mulVec, updateRow_self, sub_dotProduct]

lemma fork_other (B : Matrix I I ℤ) {i j k : I} (hi : k ≠ i) (hj : k ≠ j) (x : I → ℤ) :
    (fork B i j *ᵥ x) k = (B *ᵥ x) k := by
  simp only [fork, mulVec, updateRow_ne hi, updateRow_ne hj]

lemma dot_update (B : Matrix I I ℤ) {w : I → ℤ} {i : I} (h : w i = 0) (p x : I → ℤ) :
    w ⬝ᵥ (B.updateRow i p *ᵥ x) = w ⬝ᵥ (B *ᵥ x) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = i
  · simp [e, h]
  · simp only [mulVec, updateRow_ne e]

/-- Evaluate the effect of changing the row which measures the grand total.
This is Cramer's rule with the constant vector on the other side. -/
lemma det_change (B : Matrix I I ℤ) (o : I) (p : I → ℤ)
    (hone : B *ᵥ 1 = Pi.single o (Fintype.card I : ℤ)) :
    (B.updateRow o p).det * Fintype.card I = B.det * ∑ i, p i := by
  have e := congrArg (fun z => (1 : I → ℤ) ⬝ᵥ z) (mulVec_cramer Bᵀ p)
  rw [dotProduct_transpose_mulVec, hone, dotProduct_single, cramer_transpose_apply,
    det_transpose, dotProduct_smul, smul_eq_mul, one_dotProduct] at e
  exact e

/-- One step of the walk at `a`: use increments ±1 except at a barrier. -/
def step (H a : ℤ) := if |a| < H then (1 : ℤ) else 0

lemma step_bounds {H a : ℤ} (ha : |a| ≤ H) :
    |step H a| ≤ 1 ∧ |a + step H a| ≤ H ∧ |a - step H a| ≤ H := by
  unfold step
  split <;> simp only [abs_one, abs_zero, abs_le, abs_lt] at * <;> omega

/-- Induction for the number `b` of leaves where the walk has not stopped.
The potential `H² - a²` drops by one on average before stopping. -/
def Count (H a : ℤ) (m : ℕ) (d b : ℤ) : Prop :=
  0 ≤ b ∧ b ≤ d ∧ (m + 1 : ℤ) * b ≤ d * (H ^ 2 - a ^ 2)

lemma Count.join {H a : ℤ} {m : ℕ} {d b c : ℤ}
    (ha : |a| ≤ H)
    (hb : Count H (a + step H a) m d b)
    (hc : Count H (a - step H a) m d c) :
    Count H a (m + 1) (d + d) (b + c) := by
  obtain ⟨hb₀, hbd, hbp⟩ := hb
  obtain ⟨hc₀, hcd, hcp⟩ := hc
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  unfold step at hbp hcp
  split_ifs at hbp hcp with h
  · linarith
  · have he : H ^ 2 = a ^ 2 := by
      rw [show H = |a| by omega, sq_abs]
    rw [add_zero, he, sub_self, mul_zero] at hbp
    rw [sub_zero, he, sub_self, mul_zero] at hcp
    rw [he, sub_self, mul_zero]
    nlinarith [Int.natCast_nonneg m]

/-- Tree data at depth `m`, with starting state `a` and barriers `±H`.
`o` labels the total row of `M`; `w` selects the differences before stopping;
`p` supplies the weights for the eventual replacement of row `o`. -/
structure Walk (H a : ℤ) (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  o : I
  M : Matrix I I ℤ
  w : I → ℤ
  p : I → ℤ
  ones : M *ᵥ 1 = Pi.single o (Fintype.card I : ℤ)
  det : 2 * |M.det| = 2 ^ Fintype.card I
  root : w o = 0
  bound : ∀ i, |w i| ≤ 1
  count : Count H a m (Fintype.card I) ((∑ i, p i) - Fintype.card I)
  paths : ∀ x : I → ℤ, (∀ i, i ≠ o → |(M *ᵥ x) i| ≤ 1) → 0 ≤ (M *ᵥ x) o →
    (M *ᵥ x) o ≤ p ⬝ᵥ x ∧ ((M *ᵥ x) o = 0 → x = 0) ∧
    ((M *ᵥ x) o = 1 → p ⬝ᵥ x = 1 → |a + w ⬝ᵥ (M *ᵥ x)| = H)

variable {H a : ℤ} {m : ℕ}

lemma walk_zero (ha : |a| ≤ H) : Nonempty (Walk H a 0 Unit) := by
  refine ⟨⟨(), 1, 0, fun _ => 1 + step H a, ?_, ?_, rfl, ?_, ?_, ?_⟩⟩
  · ext i
    simp
  · simp
  · simp
  · simp only [Count, Fintype.card_unit, Fintype.sum_unique, Nat.cast_zero, Nat.cast_one,
      zero_add, one_mul, add_sub_cancel_left]
    unfold step
    split
    · have h : |a| + 1 ≤ H := by omega
      refine ⟨by decide, by decide, ?_⟩
      nlinarith [abs_nonneg a, sq_abs a, mul_self_le_mul_self (by positivity : 0 ≤ |a| + 1) h]
    · have h : H = |a| := by omega
      simp [h]
  · intro x _ hx
    simp only [one_mulVec, dotProduct, Fintype.sum_unique, Pi.zero_apply, zero_mul, add_zero]
    rw [one_mulVec] at hx
    refine ⟨?_, ?_, ?_⟩
    · unfold step
      split <;> linarith
    · intro h
      ext i
      exact h
    · intro h h'
      unfold step at h'
      split at h' <;> omega

lemma walk_join (ha : |a| ≤ H)
    (L : Walk H (a + step H a) m I) (R : Walk H (a - step H a) m I) :
    Nonempty (Walk H a (m + 1) (I ⊕ I)) := by
  let B : Matrix (I ⊕ I) (I ⊕ I) ℤ := fromBlocks L.M 0 0 R.M
  let i := Sum.inl (β := I) L.o
  let j := Sum.inr (α := I) R.o
  have hij : i ≠ j := by simp [i, j]
  let w := Sum.elim L.w R.w
  have wi : w i = 0 := L.root
  have wj : w j = 0 := R.root
  have hB (x : I ⊕ I → ℤ) : B *ᵥ x =
      Sum.elim (L.M *ᵥ (x ∘ Sum.inl)) (R.M *ᵥ (x ∘ Sum.inr)) := by
    simp only [B, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero]
  refine ⟨⟨i, fork B i j, w + Pi.single j (step H a), Sum.elim L.p R.p,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hb : B *ᵥ 1 = Sum.elim (Pi.single L.o (Fintype.card I : ℤ))
        (Pi.single R.o (Fintype.card I : ℤ)) := by
      rw [hB, ← L.ones, ← R.ones]
      rfl
    ext k
    by_cases ki : k = i
    · rw [ki, fork_first B hij, hb, Pi.single_eq_same]
      simp [i, j]
    by_cases kj : k = j
    · rw [kj, fork_second, hb, Pi.single_eq_of_ne hij.symm]
      simp [i, j]
    rw [fork_other B ki kj, hb, Pi.single_eq_of_ne ki]
    cases k with
    | inl k => exact Pi.single_eq_of_ne (show k ≠ L.o from fun e => ki (congrArg Sum.inl e)) _
    | inr k => exact Pi.single_eq_of_ne (show k ≠ R.o from fun e => kj (congrArg Sum.inr e)) _
  · rw [fork_det B hij, Fintype.card_sum, pow_add, ← congrArg₂ (· * ·) L.det R.det]
    unfold B
    rw [det_fromBlocks_zero₂₁, abs_mul, abs_mul]
    norm_num
    ring
  · rw [Pi.add_apply, wi, Pi.single_eq_of_ne hij, add_zero]
  · intro k
    rw [Pi.add_apply]
    by_cases h : k = j
    · rw [h, wj, zero_add, Pi.single_eq_same]
      exact (step_bounds ha).1
    rw [Pi.single_eq_of_ne h, add_zero]
    cases k with
    | inl k => exact L.bound k
    | inr k => exact R.bound k
  · simp only [Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [show (∑ k, L.p k) + (∑ k, R.p k) - (Fintype.card I + Fintype.card I : ℤ) =
        ((∑ k, L.p k) - Fintype.card I) + ((∑ k, R.p k) - Fintype.card I) by ring]
    exact Count.join ha L.count R.count
  · intro x hx hx₀
    let l := x ∘ Sum.inl (β := I)
    let r := x ∘ Sum.inr (α := I)
    let u := (L.M *ᵥ l) L.o
    let v := (R.M *ᵥ r) R.o
    have htot : (fork B i j *ᵥ x) i = u + v := by
      rw [fork_first B hij, hB]
      rfl
    have hdif : (fork B i j *ᵥ x) j = u - v := by
      rw [fork_second, hB]
      rfl
    rw [htot] at hx₀ ⊢
    have huv := hx j hij.symm
    rw [hdif, abs_le] at huv
    have hu : 0 ≤ u := by omega
    have hv : 0 ≤ v := by omega
    have hl (k : I) (h : k ≠ L.o) : |(L.M *ᵥ l) k| ≤ 1 := by
      have hki : Sum.inl k ≠ i := by simpa [i]
      have hkj : Sum.inl k ≠ j := by simp [j]
      have e := hx _ hki
      rw [fork_other B hki hkj, hB] at e
      exact e
    have hr (k : I) (h : k ≠ R.o) : |(R.M *ᵥ r) k| ≤ 1 := by
      have hki : Sum.inr k ≠ i := by simp [i]
      have hkj : Sum.inr k ≠ j := by simpa [j]
      have e := hx _ hki
      rw [fork_other B hki hkj, hB] at e
      exact e
    obtain ⟨hlp, hlz, hlw⟩ := L.paths l hl hu
    obtain ⟨hrp, hrz, hrw⟩ := R.paths r hr hv
    change u ≤ _ at hlp
    change v ≤ _ at hrp
    have hp : Sum.elim L.p R.p ⬝ᵥ x = L.p ⬝ᵥ l + R.p ⬝ᵥ r := by
      simp [dotProduct, l, r]
    rw [hp]
    refine ⟨by omega, ?_, ?_⟩
    · intro h
      have h₁ := hlz (show u = 0 by omega)
      have h₂ := hrz (show v = 0 by omega)
      ext k
      cases k with
      | inl k => exact congrFun h₁ k
      | inr k => exact congrFun h₂ k
    · intro htot₁ hp₁
      have hw : w ⬝ᵥ (fork B i j *ᵥ x) =
          L.w ⬝ᵥ (L.M *ᵥ l) + R.w ⬝ᵥ (R.M *ᵥ r) := by
        unfold fork
        rw [dot_update _ wj, dot_update _ wi, hB]
        exact sumElim_dotProduct_sumElim _ _ _ _
      rw [add_dotProduct, hw, single_dotProduct, hdif]
      rcases show (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) by omega with h|h
      · have e := hlw h.1 (by omega)
        rw [hrz h.2, mulVec_zero, dotProduct_zero, add_zero, h.1, h.2, sub_zero, mul_one]
        simpa only [add_assoc, add_left_comm, add_comm] using e
      · have e := hrw h.2 (by omega)
        rw [hlz h.1, mulVec_zero, dotProduct_zero, zero_add, h.1, h.2, zero_sub, mul_neg_one]
        simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using e

lemma walk_exists (H : ℤ) (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
      ∀ a, |a| ≤ H → Nonempty (Walk H a m I) := by
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ ha => walk_zero ha⟩
  | succ m ih =>
    obtain ⟨I, _, _, ih⟩ := ih
    refine ⟨I ⊕ I, inferInstance, inferInstance, ?_⟩
    intro a ha
    obtain ⟨_, hl, hr⟩ := step_bounds ha
    obtain ⟨L⟩ := ih _ hl
    obtain ⟨R⟩ := ih _ hr
    exact walk_join ha L R

/-- When the depth is at least `2 H²`, at most half of the leaves have weight 2. -/
lemma Walk.price (T : Walk H 0 m I) (hH : 0 < H) (hm : 2 * H ^ 2 ≤ (m : ℤ)) :
    0 < ∑ i, T.p i ∧ 2 * ∑ i, T.p i ≤ 3 * (Fintype.card I : ℤ) := by
  have hd : 0 < (Fintype.card I : ℤ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨T.o⟩
  obtain ⟨h, _, e⟩ := T.count
  refine ⟨by omega, ?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hH)
  linarith [mul_le_mul_of_nonneg_right hm h]

lemma Walk.determinant (T : Walk H 0 m I) (hH : 0 < H) (hm : 2 * H ^ 2 ≤ (m : ℤ)) :
    (T.M.updateRow T.o T.p).det ≠ 0 ∧
    4 * |(T.M.updateRow T.o T.p).det| ≤ 3 * 2 ^ Fintype.card I := by
  have hd : 0 < (Fintype.card I : ℤ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨T.o⟩
  have hM : 0 < |T.M.det| := by
    have : 0 < (2 : ℤ) ^ Fintype.card I := by positivity
    linarith [T.det]
  obtain ⟨hp, hpc⟩ := T.price hH hm
  have he := congrArg (abs : ℤ → ℤ) (det_change T.M T.o T.p T.ones)
  rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hp] at he
  constructor
  · intro h
    rw [h, abs_zero, zero_mul] at he
    exact (mul_pos hM hp).ne he
  · apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc, he, ← T.det]
    linarith [mul_le_mul_of_nonneg_left hpc hM.le]

lemma Walk.hit_nonneg (T : Walk H 0 m I) (x : I → ℤ) (hx : x ≠ 0)
    (hs : ∀ i, |(T.M.updateRow T.o T.p *ᵥ x) i| ≤ 1) (h : 0 ≤ (T.M *ᵥ x) T.o) :
    |T.w ⬝ᵥ (T.M.updateRow T.o T.p *ᵥ x)| = H := by
  have hi (i : I) (e : i ≠ T.o) : |(T.M *ᵥ x) i| ≤ 1 := by
    simpa only [mulVec, updateRow_ne e] using hs i
  have hp : |T.p ⬝ᵥ x| ≤ 1 := by simpa only [mulVec, updateRow_self] using hs T.o
  obtain ⟨hle, hz, hhit⟩ := T.paths x hi h
  have hn := mt hz hx
  rw [abs_le] at hp
  rw [dot_update T.M T.root]
  simpa only [zero_add] using hhit (by omega) (by omega)

lemma Walk.hit (T : Walk H 0 m I) (x : I → ℤ) (hx : x ≠ 0)
    (hs : ∀ i, |(T.M.updateRow T.o T.p *ᵥ x) i| ≤ 1) :
    |T.w ⬝ᵥ (T.M.updateRow T.o T.p *ᵥ x)| = H := by
  rcases le_total 0 ((T.M *ᵥ x) T.o) with h|h
  · exact T.hit_nonneg x hx hs h
  have h' := T.hit_nonneg (-x) (neg_ne_zero.mpr hx)
    (fun i => by simpa only [mulVec_neg, Pi.neg_apply, abs_neg] using hs i)
    (by simpa only [mulVec_neg, Pi.neg_apply] using neg_nonneg.mpr h)
  simpa only [mulVec_neg, dotProduct_neg, abs_neg] using h'

/-- For any prescribed height `H` we save a constant factor in determinant.
All nonzero ternary vectors in the column lattice have height exactly `±H`. -/
theorem exists_block (H : ℤ) (hH : 0 < H) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ) (w : I → ℤ),
      A.det ≠ 0 ∧ 4 * |A.det| ≤ 3 * 2 ^ Fintype.card I ∧ (∀ i, |w i| ≤ 1) ∧
        ∀ x : I → ℤ, x ≠ 0 → (∀ i, |(A *ᵥ x) i| ≤ 1) → |w ⬝ᵥ (A *ᵥ x)| = H := by
  obtain ⟨I, f, d, h⟩ := walk_exists H (2 * H ^ 2).toNat
  obtain ⟨T⟩ := h 0 (by simpa using hH.le)
  obtain ⟨h₁, h₂⟩ := T.determinant hH (Int.self_le_toNat _)
  exact ⟨I, f, d, T.M.updateRow T.o T.p, T.w, h₁, h₂, T.bound, T.hit⟩

end Erdos1.Tree
