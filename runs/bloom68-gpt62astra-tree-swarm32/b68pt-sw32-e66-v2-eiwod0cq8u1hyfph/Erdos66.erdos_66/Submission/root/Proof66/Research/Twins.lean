import Submission.Proof66.Research.Digits
/-! # Coordinatewise midpoint consistency for balanced integer lifts -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace Erdos66.Digits

/-- The floor division by 2 is exact at each coordinate of a same-parity pair. -/
def mid (d e : ℕ → ℤ) : ℕ → ℤ := fun h => (d h + e h) / 2

theorem pack_add (M : ℤ) (D : ℕ) (x y : ℕ → ℤ) :
    pack M D (fun h => x h + y h) = pack M D x + pack M D y := by
  simp [pack, add_mul, sum_add_distrib]

theorem pack_congr (M : ℤ) (D : ℕ) (x y : ℕ → ℤ) (he : ∀ h < D, x h = y h) :
    pack M D x = pack M D y := by
  apply sum_congr rfl
  intro h hh
  rw [he h (mem_range.mp hh)]

theorem two_mul_pack_mid {M : ℤ} {D : ℕ} {d e : ℕ → ℤ} (hp : ∀ h < D, d h % 2 = e h % 2) :
    2 * pack M D (mid d e) = pack M D d + pack M D e := by
  rw [← pack_mul, ← pack_add]
  apply pack_congr
  intro h hh
  change 2*((d h+e h)/2) = d h+e h
  have := hp h hh; omega

theorem mid_bounded {M : ℤ} {D : ℕ} {d e : ℕ → ℤ}
    (hd : ∀ h < D, 2*|d h|<M) (he : ∀ h < D, 2*|e h|<M) (hp : ∀ h < D, d h % 2 = e h % 2) :
    ∀ h < D, 2*|mid d e h|<M := by
  intro h hh
  have h2 : 2*(mid d e h) = d h+e h := by dsimp [mid]; have := hp h hh; omega
  have hsum := abs_add_le (d h) (e h)
  have h' : 2*|mid d e h| ≤ |d h|+|e h| := by
    calc
      _ = |2*(mid d e h)| := by rw [abs_mul]; norm_num
      _ ≤ _ := h2.symm ▸ hsum
  linarith [hd h hh, he h hh]

theorem mid_eq_of_pack_add_eq {M : ℤ} {D : ℕ} {d₁ e₁ d₂ e₂ : ℕ → ℤ} (hM : 0 < M)
    (hd₁ : ∀ h < D, 2*|d₁ h|<M) (he₁ : ∀ h < D, 2*|e₁ h|<M)
    (hd₂ : ∀ h < D, 2*|d₂ h|<M) (he₂ : ∀ h < D, 2*|e₂ h|<M)
    (hp₁ : ∀ h < D, d₁ h%2=e₁ h%2) (hp₂ : ∀ h < D, d₂ h%2=e₂ h%2)
    (hmid : pack M D d₁ + pack M D e₁ = pack M D d₂ + pack M D e₂) :
    ∀ h < D, mid d₁ e₁ h = mid d₂ e₂ h := by
  apply balanced_pack_unique hM (mid_bounded hd₁ he₁ hp₁) (mid_bounded hd₂ he₂ hp₂)
  apply Int.eq_of_mul_eq_mul_left (show (2:ℤ) ≠ 0 by decide)
  simpa only [two_mul_pack_mid hp₁, two_mul_pack_mid hp₂] using hmid

end Erdos66.Digits
/-! # Reduction of coarsely colliding opposite pairs to bounded matrix equations -/
open Finset
namespace Erdos66.Digits

/-- A signed coordinate discrepancy of bounded packed digits stays bounded at full scale. -/
theorem abs_pack_le {M : ℤ} (hM : 0 ≤ M) {D : ℕ} {C : ℤ} {x : ℕ → ℤ}
    (hx : ∀ h < D, |x h| ≤ C) : |pack M D x| ≤ C * ∑ h ∈ range D, M^h := by
  unfold pack
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ range D, C * M^h := by
      apply sum_le_sum
      intro h hh
      rw [abs_mul, abs_of_nonneg (pow_nonneg hM _)]
      exact mul_le_mul_of_nonneg_right (hx h (mem_range.mp hh)) (pow_nonneg hM _)
    _ = _ := (Finset.mul_sum _ _ C).symm

/-- If both digit-vectors have coordinates less than `L/2` in absolute value and integer matrix
coefficients are at most `a` in absolute value, the matrix difference is bounded as follows. -/
theorem matrix_defect_le {ι κ : Type*} [Fintype ι] {A B : Matrix κ ι ℤ} {x y : ι → ℤ}
    {a L : ℤ} (ha : 0 ≤ a) (hA : ∀ j l, |A j l| ≤ a) (hB : ∀ j l, |B j l| ≤ a)
    (hx : ∀ j, 2 * |x j| < L) (hy : ∀ j, 2 * |y j| < L) (j : κ) :
    |A.mulVec x j-B.mulVec y j| ≤ Fintype.card ι * a * (L-1) := by
  classical
  change |∑ l, A j l * x l - ∑ l, B j l * y l| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : ι, a*(L-1) := by
      apply sum_le_sum
      intro l _
      have H : |x l|+|y l| ≤ L-1 := by have:=hx l; have:=hy l; omega
      calc
        _ ≤ _ := abs_sub _ _
        _ = |A j l| * |x l| + |B j l| * |y l| := by rw [abs_mul,abs_mul]
        _ ≤ a*|x l|+a*|y l| := by gcongr <;> first | exact hA j l | exact hB j l
        _ ≤ a*(L-1) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left H ha
    _ = _ := by simp [mul_assoc]

/-- A parity-preserving coarse collision reduction, with a flexible matrix-defect bound.
`P,Q` are balanced digit lifts of the two opposite points for every chosen `i`, and `i₀` is any
base label. `E` evaluates lattice coordinates in the finite-field model. After selecting a slice
on which the two integral lifts have the same sum, the conclusion supplies a common digit
midpoint `U` and small digit velocities `T`; at some digit the base velocity is nonzero. -/
theorem colliding_twins_reduce {ι I F : Type*} [Fintype ι] [Field F]
    (two_ne : (2 : F) ≠ 0) (i₀ : I) (μ V : F) (v_ne : V ≠ 0) (r : I → F)
    (E : (ι → ℤ) →+ F) (A : I → Matrix ι ι ℤ) (hA : ∀ i w, E ((A i).mulVec w) = r i * E w)
    (M L B a : ℤ) (D : ℕ) (hM : 0 < M) (hL : 0 < L) (ha : 0 ≤ a)
    (coef : ∀ i j l, |A i j l| ≤ a)
    (boundM : Fintype.card ι * a * (L-1) < M)
    (boundB : (Fintype.card ι * a * (L-1)) * (∑ h ∈ range D, M^h) < B)
    (hker : ∀ w : ι → ℤ, E w = 0 → (∀ j, |w j| < B) → w = 0)
    (P Q : I → ℕ → ι → ℤ) (smallP : ∀ i h, h < D → ∀ j, 2 * |P i h j| < M)
    (smallQ : ∀ i h, h < D → ∀ j, 2 * |Q i h j| < M)
    (color : ∀ i h, h < D → ∀ j, P i h j / L = Q i h j / L ∧ P i h j % 2 = Q i h j % 2)
    (pair_mid : ∀ i, vpack M D (P i) + vpack M D (Q i) = vpack M D (P i₀) + vpack M D (Q i₀))
    (ep : ∀ i, E (vpack M D (P i)) = μ + r i * V) (eqv : ∀ i, E (vpack M D (Q i)) = μ - r i * V) :
    ∃ (U : ℕ → ι → ℤ) (T : I → ℕ → ι → ℤ),
      (∀ i h, h < D → P i h = U h + T i h ∧ Q i h = U h - T i h) ∧
      (∀ i h, h < D → ∀ j, 2*|T i h j| < L) ∧
      (∀ i j h, h < D → (A j).mulVec (T i h) = (A i).mulVec (T j h)) ∧
      ∀ i, r i ≠ 0 → ∃ h < D, T i h ≠ 0 := by
  classical
  let U : ℕ → ι → ℤ := fun h j => (P i₀ h j + Q i₀ h j)/2
  let T : I → ℕ → ι → ℤ := fun i h j => P i h j - U h j
  have hum i h (hh : h<D) j : (P i h j + Q i h j)/2 = U h j :=
    mid_eq_of_pack_add_eq hM (fun h hh => smallP i h hh j) (fun h hh => smallQ i h hh j)
      (fun h hh => smallP i₀ h hh j) (fun h hh => smallQ i₀ h hh j)
      (fun h hh => (color i h hh j).2) (fun h hh => (color i₀ h hh j).2) (congrFun (pair_mid i) j) h hh
  have heq i h (hh : h < D) j : 2 * U h j = P i h j + Q i h j := by
    rw [← hum i h hh j]
    exact (bucket_midpoint _ _ _ hL (color i h hh j).1 (color i h hh j).2).1
  have htl i h (hh : h < D) j : 2 * |T i h j| < L := by
    dsimp only [T]
    rw [← hum i h hh j]
    exact (bucket_midpoint _ _ _ hL (color i h hh j).1 (color i h hh j).2).2.2
  have hdelta i : vpack M D (T i) + vpack M D (T i) = vpack M D (P i) - vpack M D (Q i) := by
    ext j
    change pack M D _ + pack M D _ = pack M D _ - pack M D _
    rw [← pack_add, ← pack_sub]
    apply pack_congr
    intro h hh
    dsimp only [T]
    have := heq i h hh j
    omega
  have hEv i : E (vpack M D (T i)) = r i * V := by
    have he := congrArg E (hdelta i)
    rw [map_add,map_sub,ep,eqv] at he
    apply mul_left_cancel₀ two_ne
    linear_combination he
  refine ⟨U,T,?_,htl,?_,?_⟩
  · intro i h hh
    constructor <;> ext j <;> dsimp only [Pi.add_apply,Pi.sub_apply,T] <;> have := heq i h hh j <;> omega
  · intro i j
    let z : ℕ → ι → ℤ := fun h => (A j).mulVec (T i h) - (A i).mulVec (T j h)
    have hz : ∀ h < D, ∀ j, |z h j| ≤ Fintype.card ι * a * (L-1) :=
      fun h hh => matrix_defect_le ha (coef j) (coef i) (htl i h hh) (htl j h hh)
    apply vpack_cross M D (A j) (A i) (T i) (T j) hM (fun h hh l => (hz h hh l).trans_lt boundM)
    apply sub_eq_zero.mp
    apply hker
    · rw [map_sub, hA, hA, hEv, hEv]; ring
    · intro l
      rw [mulVec_vpack, mulVec_vpack]
      change |pack M D _ - pack M D _| < B
      rw [← pack_sub]
      exact (abs_pack_le hM.le (fun h hh => hz h hh l)).trans_lt boundB
  · intro i hbase
    by_contra! hn
    have hzero : vpack M D (T i) = 0 := by
      ext j
      change pack M D _ = 0
      apply sum_eq_zero
      intro h hh
      simp [hn h (mem_range.mp hh)]
    have he := hEv i
    rw [hzero,map_zero] at he
    exact mul_ne_zero hbase v_ne he.symm

/-- The coarse bucket of a balanced digit, shifted to be nonnegative, fits in this many choices. -/
abbrev bucketCount (M L : ℤ) : ℕ := (2 * (M/L) + 3).toNat

def coarseKey (M L : ℤ) (hM : 0 < M) (hL : 0 < L) (z : ℤ) (hz : 2*|z| < M) :
    Fin (bucketCount M L) × Fin 2 := by
  have hi : z/L ≤ M/L := by apply Int.ediv_le_ediv hL; linarith [le_abs_self z,abs_nonneg z]
  have lo : -(M/L)-1 ≤ z/L := by
    apply (Int.le_ediv_iff_mul_le hL).mpr
    have H := Int.emod_add_mul_ediv M L
    have H' := Int.emod_lt_of_pos M hL
    nlinarith [neg_le_abs z,abs_nonneg z]
  have hd := Int.ediv_nonneg hM.le hL.le
  exact (⟨(z/L+M/L+1).toNat, (Int.toNat_lt_toNat (by omega)).mpr (by omega)⟩, ⟨(z%2).toNat, by omega⟩)

theorem coarseKey_eq_iff (M L : ℤ) (hM : 0 < M) (hL : 0 < L) {z w : ℤ}
    (hz : 2*|z| < M) (hw : 2*|w|<M) :
    coarseKey M L hM hL z hz = coarseKey M L hM hL w hw ↔ z/L = w/L ∧ z%2 = w%2 := by
  simp only [coarseKey, Prod.mk.injEq, Fin.mk.injEq]
  have lo {u : ℤ} (hu : 2*|u| < M) : -(M/L)-1 ≤ u/L := by
    apply (Int.le_ediv_iff_mul_le hL).mpr
    have := Int.emod_add_mul_ediv M L
    have := Int.emod_lt_of_pos M hL
    nlinarith [neg_le_abs u,abs_nonneg u]
  have := lo hz
  have := lo hw
  omega

/-- Palette for a whole `D`-digit lift in `ℤ^ι`. -/
abbrev Palette (M L : ℤ) (D : ℕ) (ι : Type*) := Fin D → ι → Fin (bucketCount M L) × Fin 2

theorem card_Palette (M L : ℤ) (D : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Palette M L D ι) = (bucketCount M L * 2) ^ (Fintype.card ι * D) := by
  simp [Palette, pow_mul]

/-- Actual coarse color of a balanced digit configuration. -/
def coarseDigits {M L : ℤ} (hM : 0 < M) (hL : 0 < L) {D : ℕ} {ι : Type*} (z : ℕ → ι → ℤ)
    (hz : ∀ h < D, ∀ j, 2*|z h j| < M) : Palette M L D ι := fun h j => coarseKey M L hM hL _ (hz h h.isLt j)

theorem coarseDigits_eq_iff {M L : ℤ} (hM : 0 < M) (hL : 0 < L) {D : ℕ} {ι : Type*}
    (z w : ℕ → ι → ℤ) (hz : ∀ h < D, ∀ j, 2*|z h j|<M) (hw : ∀ h < D, ∀ j, 2*|w h j|<M) :
    coarseDigits hM hL z hz = coarseDigits hM hL w hw ↔
      ∀ h < D, ∀ j, z h j / L = w h j / L ∧ z h j % 2 = w h j % 2 := by
  constructor
  · intro he h hh j
    exact (coarseKey_eq_iff _ _ _ _ _ _).mp (congrFun (congrFun he (⟨h,hh⟩ : Fin D)) j)
  · intro he
    ext h j : 2
    exact (coarseKey_eq_iff _ _ _ _ _ _).mpr (he h h.isLt j)

end Erdos66.Digits
