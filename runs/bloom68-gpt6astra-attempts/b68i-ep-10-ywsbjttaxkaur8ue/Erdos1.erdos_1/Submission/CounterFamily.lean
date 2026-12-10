import Submission.Anchored

/-!
A generic amplification of small anchored families.  Copies are grouped in blocks
of sizes `2^j - 1`; one guard per block supplies the missing unit of rank.  Radix
separation and the binary block heights give balanced separation.  A single
common baseline then gives a positive, genuinely set-valued family.
-/

namespace SumDistinct
namespace Counter

open Finset

/-- The strict integer small-multiple gate. -/
lemma small_multiple {Q w m : ℤ} (hQ : 0 < Q) (hw : |w| < Q)
    (h : w + Q * m = 0) : w = 0 ∧ m = 0 := by
  have hm : m = 0 := by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have hm1 : m ≤ -1 := by omega
      have hprod : Q * m ≤ -Q := by
        calc
          Q * m ≤ Q * (-1) := mul_le_mul_of_nonneg_left hm1 hQ.le
          _ = -Q := by ring
      have hhi := (abs_lt.mp hw).2
      omega
    · exact hm
    · have hm1 : 1 ≤ m := by omega
      have hprod : Q ≤ Q * m := by
        calc
          Q = Q * 1 := by ring
          _ ≤ Q * m := mul_le_mul_of_nonneg_left hm1 hQ.le
      have hlo := (abs_lt.mp hw).1
      omega
  exact ⟨by simpa [hm] using h, hm⟩

/-- Signed radix digits have total absolute value below the next place. -/
lemma radix_bound (D : ℤ) (hD : 2 ≤ D) (r : ℕ) (d : Fin r → ℤ)
    (hd : ∀ i, |d i| ≤ D - 1) :
    |∑ i, D ^ i.val * d i| ≤ D ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hp : 0 ≤ D ^ r := pow_nonneg (by omega) _
      have hprev := ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
      have hlast : |D ^ r * d (Fin.last r)| ≤ D ^ r * (D - 1) := by
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (hd _) hp
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc
        |(∑ i : Fin r, D ^ i.val * d i.castSucc) + D ^ r * d (Fin.last r)| ≤
            |∑ i : Fin r, D ^ i.val * d i.castSucc| + |D ^ r * d (Fin.last r)| :=
          abs_add_le _ _
        _ ≤ (D ^ r - 1) + D ^ r * (D - 1) := add_le_add hprev hlast
        _ = D ^ (r + 1) - 1 := by rw [pow_succ]; ring

/-- A zero signed radix expansion with digits of magnitude at most `D-1`
has all digits zero. -/
lemma radix_zero (D : ℤ) (hD : 2 ≤ D) (r : ℕ) (d : Fin r → ℤ)
    (hd : ∀ i, |d i| ≤ D - 1) (hs : (∑ i, D ^ i.val * d i) = 0) :
    ∀ i, d i = 0 := by
  induction r with
  | zero => intro i; exact Fin.elim0 i
  | succ r ih =>
      have hprev := radix_bound D hD r (fun i => d i.castSucc) (fun i => hd _)
      rw [Fin.sum_univ_castSucc] at hs
      simp only [Fin.val_castSucc, Fin.val_last] at hs
      have hp : 0 ≤ D ^ r := pow_nonneg (by omega) _
      have hterm : D ^ r * d (Fin.last r) = -(∑ i : Fin r, D ^ i.val * d i.castSucc) := by
        linarith
      have hprod : D ^ r * |d (Fin.last r)| ≤ D ^ r - 1 := by
        have habs : |D ^ r * d (Fin.last r)| ≤ D ^ r - 1 := by
          rw [hterm, abs_neg]
          exact hprev
        simpa only [abs_mul, abs_of_nonneg hp] using habs
      have hlast : d (Fin.last r) = 0 := by
        by_contra hn
        have ha1 : 1 ≤ |d (Fin.last r)| := by
          have := abs_ne_zero.mpr hn
          have := abs_nonneg (d (Fin.last r))
          omega
        have := mul_le_mul_of_nonneg_left ha1 hp
        nlinarith
      have hsmall : (∑ i : Fin r, D ^ i.val * d i.castSucc) = 0 := by
        simpa [hlast] using hs
      have hrest := ih (fun i => d i.castSucc) (fun i => hd _) hsmall
      intro i
      exact Fin.lastCases hlast hrest i

/-- Reindex radix sums by an arbitrary finite type. -/
lemma radix_reindex {I : Type*} [Fintype I] {r : ℕ} (e : I ≃ Fin r)
    (D : ℤ) (d : I → ℤ) :
    (∑ i, D ^ (e i).val * d i) = ∑ t : Fin r, D ^ t.val * d (e.symm t) := by
  exact Fintype.sum_equiv e _ _ (by intro i; simp)

lemma radix_bound_equiv {I : Type*} [Fintype I] {r : ℕ} (e : I ≃ Fin r)
    (D : ℤ) (hD : 2 ≤ D) (d : I → ℤ) (hd : ∀ i, |d i| ≤ D - 1) :
    |∑ i, D ^ (e i).val * d i| ≤ D ^ r - 1 := by
  rw [radix_reindex e]
  exact radix_bound D hD r _ (fun t => hd _)

lemma radix_zero_equiv {I : Type*} [Fintype I] {r : ℕ} (e : I ≃ Fin r)
    (D : ℤ) (hD : 2 ≤ D) (d : I → ℤ) (hd : ∀ i, |d i| ≤ D - 1)
    (hs : (∑ i, D ^ (e i).val * d i) = 0) : ∀ i, d i = 0 := by
  rw [radix_reindex e] at hs
  have hz := radix_zero D hD r _ (fun t => hd _) hs
  intro i
  simpa using hz (e i)

section Ternary
variable {I : Type*} [Fintype I]

/-- The positive and negative supports of a ternary vector. -/
noncomputable def posSupport (x : I → ℤ) : Finset I :=
  Finset.univ.filter (fun i => x i = 1)
noncomputable def negSupport (x : I → ℤ) : Finset I :=
  Finset.univ.filter (fun i => x i = -1)

lemma ternary_cases {z : ℤ} (hz : |z| ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
  have := abs_le.mp hz
  omega

lemma signed_sum (w x : I → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    (∑ i, w i * x i) = subsetValue w (posSupport x) - subsetValue w (negSupport x) := by
  classical
  simp only [subsetValue, posSupport, negSupport, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases ternary_cases (hx i) with h | h | h <;> simp [h]

lemma signed_rank (x : I → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    (∑ i, x i) = ((posSupport x).card : ℤ) - (negSupport x).card := by
  simpa [subsetValue] using signed_sum (fun _ => 1) x hx

lemma signed_zero {w : I → ℤ} (hw : Function.Injective (subsetValue w))
    (x : I → ℤ) (hx : ∀ i, |x i| ≤ 1) (hs : (∑ i, w i * x i) = 0) :
    ∀ i, x i = 0 := by
  classical
  rw [signed_sum w x hx] at hs
  have he := hw (sub_eq_zero.mp hs)
  intro i
  have hi : (x i = 1) ↔ (x i = -1) := by
    have := Finset.ext_iff.mp he i
    simpa [posSupport, negSupport] using this
  rcases ternary_cases (hx i) with h | h | h <;> omega

lemma anchored_rank {w : I → ℤ} {c : ℤ} (hw : Anchored w c)
    (x : I → ℤ) (hx : ∀ i, |x i| ≤ 1) (g : ℤ) (hg : |g| ≤ 1)
    (hs : (∑ i, w i * x i) = c * g) : (∑ i, x i) = g := by
  classical
  rcases ternary_cases hg with hg | hg | hg
  · rw [hg, mul_neg_one, signed_sum w x hx] at hs
    have hr := hw.rank (posSupport x) (negSupport x) (by linarith)
    rw [signed_rank x hx, hg]
    omega
  · have hz := signed_zero hw.injective x hx (by simpa [hg] using hs)
    simp [hz, hg]
  · rw [hg, mul_one, signed_sum w x hx] at hs
    have hr := hw.rank (negSupport x) (posSupport x) (by linarith)
    rw [signed_rank x hx, hg]
    omega

lemma abs_linear_le (w x : I → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    |∑ i, w i * x i| ≤ ∑ i, |w i| := by
  calc
    _ ≤ ∑ i, |w i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hx i) (abs_nonneg (w i))

end Ternary

/-- Block `j` has `2^j-1` anchored copies.  In particular the first block
has no copies; its guard is still an ordinary coordinate. -/
abbrev Copies (k : ℕ) := Σ j : Fin k, Fin (2 ^ j.val - 1)
abbrev Coord (k n : ℕ) := (Copies k × Fin n) ⊕ Fin k

noncomputable def offset {k n R : ℕ} (e : Copies k ≃ Fin R)
    (D : ℤ) (w : Fin n → ℤ) (c : ℤ) : Coord k n → ℤ
  | Sum.inl (i, a) => D ^ (e i).val * w a
  | Sum.inr j => -(∑ t : Fin (2 ^ j.val - 1), D ^ (e ⟨j, t⟩).val * c)

noncomputable def digit {k n : ℕ} (w : Fin n → ℤ) (c : ℤ)
    (x : Coord k n → ℤ) (i : Copies k) : ℤ :=
  (∑ a, w a * x (Sum.inl (i, a))) - c * x (Sum.inr i.1)

lemma offset_sum {k n R : ℕ} (e : Copies k ≃ Fin R)
    (D : ℤ) (w : Fin n → ℤ) (c : ℤ) (x : Coord k n → ℤ) :
    (∑ u, offset e D w c u * x u) = ∑ i, D ^ (e i).val * digit w c x i := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, offset,
    digit, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc,
    neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [← sub_eq_add_neg]
  congr 1
  rw [Fintype.sum_sigma]

lemma digit_bound {k n : ℕ} (w : Fin n → ℤ) (c D : ℤ)
    (hspan : (∑ a, |w a|) + |c| ≤ D - 1)
    (x : Coord k n → ℤ) (hx : ∀ u, |x u| ≤ 1) (i : Copies k) :
    |digit w c x i| ≤ D - 1 := by
  have hn := abs_linear_le w (fun a => x (Sum.inl (i, a))) (fun a => hx _)
  have hc : |c * x (Sum.inr i.1)| ≤ |c| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hx (Sum.inr i.1)) (abs_nonneg c)
  have ha := abs_add_le (∑ a, w a * x (Sum.inl (i, a))) (- (c * x (Sum.inr i.1)))
  simp only [abs_neg] at ha
  exact ha.trans ((add_le_add hn hc).trans hspan)

lemma offset_bound {k n R : ℕ} (e : Copies k ≃ Fin R)
    (D : ℤ) (hD : 2 ≤ D) (w : Fin n → ℤ) (c : ℤ)
    (hspan : (∑ a, |w a|) + |c| ≤ D - 1)
    (x : Coord k n → ℤ) (hx : ∀ u, |x u| ≤ 1) :
    |∑ u, offset e D w c u * x u| ≤ D ^ R - 1 := by
  rw [offset_sum]
  exact radix_bound_equiv e D hD _ (digit_bound w c D hspan x hx)

lemma coord_rank {k n : ℕ} (x : Coord k n → ℤ)
    (hr : ∀ i : Copies k, (∑ a, x (Sum.inl (i, a))) = x (Sum.inr i.1)) :
    (∑ u, x u) = ∑ j : Fin k, (2 : ℤ) ^ j.val * x (Sum.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [hr]
  rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : 1 ≤ (2 : ℕ) ^ j.val := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hp, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The offsets separate all equal-rank binary subsets, equivalently all
balanced ternary relations. -/
lemma balanced {k n R : ℕ} (e : Copies k ≃ Fin R)
    (D : ℤ) (hD : 2 ≤ D) (w : Fin n → ℤ) (c : ℤ) (hw : Anchored w c)
    (hspan : (∑ a, |w a|) + |c| ≤ D - 1)
    (x : Coord k n → ℤ) (hx : ∀ u, |x u| ≤ 1)
    (hs : (∑ u, offset e D w c u * x u) = 0) (hr : (∑ u, x u) = 0) :
    ∀ u, x u = 0 := by
  rw [offset_sum] at hs
  have hd := radix_zero_equiv e D hD _ (digit_bound w c D hspan x hx) hs
  have hcopy : ∀ i : Copies k,
      (∑ a, w a * x (Sum.inl (i, a))) = c * x (Sum.inr i.1) := by
    intro i
    exact sub_eq_zero.mp (hd i)
  have hrr : ∀ i : Copies k,
      (∑ a, x (Sum.inl (i, a))) = x (Sum.inr i.1) := by
    intro i
    exact anchored_rank hw _ (fun a => hx _) _ (hx _) (hcopy i)
  rw [coord_rank x hrr] at hr
  have hg : ∀ j : Fin k, x (Sum.inr j) = 0 :=
    radix_zero 2 (by norm_num) k _ (fun j => by simpa using hx (Sum.inr j)) hr
  intro u
  rcases u with ⟨i, a⟩ | j
  · exact signed_zero hw.injective (fun a => x (Sum.inl (i, a)))
      (fun a => hx _) (by simpa [hg] using hcopy i) a
  · exact hg j

/-- Adding the common baseline turns balanced separation into unrestricted
subset-sum separation. -/
lemma positive_separation {k n R : ℕ} (e : Copies k ≃ Fin R)
    (D : ℤ) (hD : 2 ≤ D) (w : Fin n → ℤ) (c : ℤ) (hw : Anchored w c)
    (hspan : (∑ a, |w a|) + |c| ≤ D - 1)
    (x : Coord k n → ℤ) (hx : ∀ u, |x u| ≤ 1)
    (hs : (∑ u, (D ^ R + offset e D w c u) * x u) = 0) :
    ∀ u, x u = 0 := by
  have hQ : 0 < D ^ R := pow_pos (by omega) _
  have hb := offset_bound e D hD w c hspan x hx
  have he : (∑ u, offset e D w c u * x u) + D ^ R * (∑ u, x u) = 0 := by
    simpa only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, add_comm] using hs
  obtain ⟨hzero, hrank⟩ := small_multiple hQ (by omega) he
  exact balanced e D hD w c hw hspan x hx hzero hrank

lemma positive_bounds {k n R : ℕ} (e : Copies k ≃ Fin R)
    (D : ℤ) (hD : 2 ≤ D) (w : Fin n → ℤ) (c : ℤ)
    (hspan : (∑ a, |w a|) + |c| ≤ D - 1) (u : Coord k n) :
    1 ≤ D ^ R + offset e D w c u ∧ D ^ R + offset e D w c u ≤ 2 * D ^ R := by
  classical
  have hb := offset_bound e D hD w c hspan (fun v => if v = u then 1 else 0)
    (by intro v; split_ifs <;> norm_num)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hb
  have := abs_le.mp hb
  constructor <;> omega

/-- Vanishing ternary relations give injectivity on all finite subsets. -/
lemma subset_injective {I : Type*} [Fintype I] (f : I → ℤ)
    (hf : ∀ x : I → ℤ, (∀ i, |x i| ≤ 1) →
      (∑ i, f i * x i) = 0 → ∀ i, x i = 0) :
    Function.Injective (subsetValue f) := by
  classical
  intro s t hst
  let x : I → ℤ := fun i => (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  have hx : ∀ i, |x i| ≤ 1 := by
    intro i
    dsimp [x]
    split_ifs <;> norm_num
  have hs : (∑ i, f i * x i) = 0 := by
    simp only [x, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_mem_eq]
    exact sub_eq_zero.mpr hst
  have hz := hf x hx hs
  apply Finset.ext
  intro i
  have hi := hz i
  dsimp [x] at hi
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp_all

/-- Transfer an indexed integer family to an actual finite set of naturals,
preserving its exact cardinality and injectivity of the powerset sum map. -/
lemma nat_set {I : Type*} [Fintype I] (f : I → ℤ) (N : ℕ)
    (hpos : ∀ i, 1 ≤ f i) (hbound : ∀ i, f i ≤ (N : ℤ))
    (hf : Function.Injective (subsetValue f)) :
    ∃ A : Finset ℕ, ValidNatSet A N ∧ A.card = Fintype.card I := by
  classical
  let a : I → ℕ := fun i => (f i).toNat
  have hcast : ∀ i, (a i : ℤ) = f i := by
    intro i
    exact Int.toNat_of_nonneg (by have := hpos i; omega)
  have ha : Function.Injective a := by
    intro i j hij
    apply Finset.singleton_injective
    apply hf
    simpa only [subsetValue, Finset.sum_singleton, ← hcast] using congrArg (fun m : ℕ => (m : ℤ)) hij
  let A : Finset ℕ := Finset.univ.image a
  have himage (s : Finset ℕ) (hs : s ⊆ A) :
      (Finset.univ.filter (fun i => a i ∈ s)).image a = s := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hi).2
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hs hz)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩, rfl⟩
  have hsum (s : Finset I) : subsetValue f s = (((s.image a).sum id : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun i hi j hj h => ha h)]
    simp only [subsetValue, Nat.cast_sum, id_eq, hcast]
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_Icc.mpr
    constructor
    · have hp := hpos i
      rw [← hcast i] at hp
      exact_mod_cast hp
    · have hb := hbound i
      rw [← hcast i] at hb
      exact_mod_cast hb
  · intro s t hst
    let S := Finset.univ.filter (fun i => a i ∈ s.val)
    let T := Finset.univ.filter (fun i => a i ∈ t.val)
    have hS : S.image a = s.val := himage _ (Finset.mem_powerset.mp s.property)
    have hT : T.image a = t.val := himage _ (Finset.mem_powerset.mp t.property)
    have he : S = T := hf (by
      rw [hsum S, hsum T, hS, hT]
      exact_mod_cast hst)
    apply Subtype.ext
    rw [← hS, ← hT, he]
  · exact (Finset.card_image_of_injective _ ha).trans (Finset.card_univ)

/-- For any anchored family and any number of guard blocks, the construction
has exactly `R*n+k` elements and lies in `[1,2*D^R]`. -/
lemma family {k n R D : ℕ} (e : Copies k ≃ Fin R)
    (hD : 2 ≤ D) (w : Fin n → ℤ) (c : ℤ) (hw : Anchored w c)
    (hspan : (∑ a, |w a|) + |c| ≤ (D : ℤ) - 1) :
    ∃ A : Finset ℕ, ValidNatSet A (2 * D ^ R) ∧ A.card = R * n + k := by
  have hDz : (2 : ℤ) ≤ D := by exact_mod_cast hD
  obtain ⟨A, hA, hcard⟩ := nat_set (fun u => (D : ℤ) ^ R + offset e D w c u)
    (2 * D ^ R) (fun u => (positive_bounds e D hDz w c hspan u).1)
    (fun u => by exact_mod_cast (positive_bounds e D hDz w c hspan u).2)
    (subset_injective _ (positive_separation e D hDz w c hw hspan))
  refine ⟨A, hA, hcard.trans ?_⟩
  have hc : Fintype.card (Copies k) = R := by simpa using Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hc]

/-- A finite elementary growth estimate; no limiting argument is needed. -/
lemma pow_le_linear (ε : ℝ) (hε : 0 ≤ ε) (r : ℕ) (hr : 2 * (r : ℝ) * ε ≤ 1) :
    (1 + ε) ^ r ≤ 1 + 2 * (r : ℝ) * ε := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr' : 2 * (r : ℝ) * ε ≤ 1 := by
        push_cast at hr
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right (ih hr') (by linarith : 0 ≤ 1 + ε)
      have hcross := mul_le_mul_of_nonneg_right hr' hε
      rw [pow_succ]
      push_cast
      nlinarith

end Counter

/-- Arbitrarily small anchored excess yields positive natural sets with
arbitrarily small normalized maximum.  This implication is independent of any
particular construction of the small anchored families. -/
theorem counterexamples_of_small_anchored
    (h : ∀ ε : ℝ, 0 < ε → SmallAnchored ε) :
    ∀ C : ℝ, 0 < C → ∃ (N : ℕ) (A : Finset ℕ),
      ValidNatSet A N ∧ N ≠ 0 ∧ (N : ℝ) ≤ C * (2 : ℝ) ^ A.card := by
  classical
  intro C hC
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 / C) (by norm_num : (1 : ℝ) < 2)
  let R : ℕ := Fintype.card (Counter.Copies k)
  let e : Counter.Copies k ≃ Fin R := Fintype.equivFin _
  let ε : ℝ := 1 / (2 * ((R : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεid : ε * (2 * ((R : ℝ) + 1)) = 1 := by
    dsimp [ε]
    exact one_div_mul_cancel (by positivity)
  have hr : 2 * (R : ℝ) * ε ≤ 1 := by nlinarith
  have hg : (1 + ε) ^ R ≤ 2 :=
    (Counter.pow_le_linear ε hε.le R hr).trans (by linarith)
  obtain ⟨n, D, w, c, hD, hw, hspan, hcap⟩ := h ε hε
  obtain ⟨A, hA, hcard⟩ := Counter.family e hD w c hw hspan
  have hDR : (D : ℝ) ^ R ≤ 2 * (2 : ℝ) ^ (R * n) := by
    calc
      (D : ℝ) ^ R ≤ ((1 + ε) * (2 : ℝ) ^ n) ^ R :=
        pow_le_pow_left₀ (Nat.cast_nonneg D) hcap R
      _ = (1 + ε) ^ R * (2 : ℝ) ^ (R * n) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm n R]
      _ ≤ 2 * (2 : ℝ) ^ (R * n) := mul_le_mul_of_nonneg_right hg (by positivity)
  have hk' : 4 < C * (2 : ℝ) ^ k := by
    have := (div_lt_iff₀ hC).mp hk
    nlinarith
  refine ⟨2 * D ^ R, A, hA, ?_, ?_⟩
  · have hDp : 0 < D := by omega
    exact Nat.ne_of_gt (by positivity)
  · simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hcard, pow_add]
    calc
      (2 : ℝ) * (D : ℝ) ^ R ≤ 4 * (2 : ℝ) ^ (R * n) := by linarith
      _ ≤ (C * (2 : ℝ) ^ k) * (2 : ℝ) ^ (R * n) :=
        mul_le_mul_of_nonneg_right hk'.le (by positivity)
      _ = C * ((2 : ℝ) ^ (R * n) * (2 : ℝ) ^ k) := by ring

end SumDistinct
