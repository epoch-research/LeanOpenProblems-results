import Submission.Parabola
import Submission.RadixTransfer
import Submission.SignChoice

/-! # Instantiate the tagged slot with the integer affine parabola labels -/

namespace Erdos66.SlotSigns
open Finset SignFamily Radix FinitePlane
open Fin.NatCast

def chartFun (K p : ℕ) [Fact (Nat.Prime p)] (t : Fin K) (x : Fin p) : Fin p :=
  (ZMod.finEquiv p).symm ((ZMod.finEquiv p x)^2 / (label K t.val : ZMod p))

lemma slice_chart_pair {K p : ℕ} [Fact (Nat.Prime p)] (t u : Fin K) (X Y : Fin p) :
    sliceRep (chartFun K p) t u X Y = (pairReps (ZMod.finEquiv p X) (ZMod.finEquiv p Y)
      (label K t.val : ZMod p) (label K u.val : ZMod p) : ℝ) := by
  let φ := ZMod.finEquiv p
  have he (x : Fin p) : chartFun K p t x + chartFun K p u (X - x) = Y ↔
      φ x ^ 2 / (label K t.val : ZMod p) + (φ X - φ x)^2 / (label K u.val : ZMod p) = φ Y := by
    rw [← φ.injective.eq_iff]
    simp [φ, chartFun]
  calc
    _ = ∑ x : Fin p, if φ x^2/(label K t.val : ZMod p) + (φ X-φ x)^2/(label K u.val : ZMod p) = φ Y
        then (1:ℝ) else 0 := by simp [sliceRep, he]
    _ = ∑ x : ZMod p, if x^2/(label K t.val : ZMod p) + (φ X-x)^2/(label K u.val : ZMod p) = φ Y
        then (1:ℝ) else 0 := Equiv.sum_comp φ.toEquiv (fun x : ZMod p ↦ if x^2/(label K t.val : ZMod p) + (φ X-x)^2/(label K u.val : ZMod p) = φ Y then (1:ℝ) else 0)
    _ = _ := by simp [pairReps,φ]

variable {K p : ℕ} [Fact (Nat.Prime p)]

def signed (p u : ℕ) [Fact (Nat.Prime p)] : ℤ := quadraticChar (ZMod p) u

lemma abs_qc (z : ZMod p) : |quadraticChar (ZMod p) z| ≤ 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) z with h|h|h <;> simp [h]

lemma slice_chart_eq (hp : 2*label K K < p) (t u : Fin K) (X Y : Fin p) :
    sliceRep (chartFun K p) t u X Y =
      1 + ((signed p (label K t.val) * signed p (label K u.val) : ℤ) : ℝ) *
        (quadraticChar (ZMod p) (((label K t.val + label K u.val : ℕ) : ZMod p) *
          ZMod.finEquiv p Y - (ZMod.finEquiv p X)^2) : ℤ) := by
  rw [slice_chart_pair]
  have h1 : label K t.val ≤ label K K := (label_strictMono K).monotone t.isLt.le
  have h2 : label K u.val ≤ label K K := (label_strictMono K).monotone u.isLt.le
  have hne {n : ℕ} (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hn'
  have hun := hne (label_pos K t.val) (by omega)
  have hvn := hne (label_pos K u.val) (by omega)
  have hUV := hne (add_pos (label_pos K t.val) (label_pos K u.val)) (by omega)
  rw [Nat.cast_add] at hUV ⊢
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have := label_mod_four K K
    omega
  exact_mod_cast pairReps_eq hp2 (ZMod.finEquiv p X) (ZMod.finEquiv p Y) _ _ hun hvn hUV

theorem slice_chart_le_two (hp : 2*label K K < p) (t u : Fin K) (X Y : Fin p) :
    sliceRep (chartFun K p) t u X Y ≤ 2 := by
  rw [slice_chart_eq hp]
  have hab (z : ZMod p) : |((quadraticChar (ZMod p) z : ℤ):ℝ)| ≤ 1 := by exact_mod_cast abs_qc z
  dsimp only [signed]; push_cast
  linarith [calc
    ((quadraticChar (ZMod p) (label K t.val) : ℤ) : ℝ) *
      ((quadraticChar (ZMod p) (label K u.val) : ℤ) : ℝ) *
      ((quadraticChar (ZMod p) (((label K t.val : ZMod p) + label K u.val) *
        ZMod.finEquiv p Y - (ZMod.finEquiv p X)^2) : ℤ):ℝ) ≤ _ := le_abs_self _
    _ ≤ 1 := by simp only [abs_mul]; exact (mul_le_one₀ (mul_le_one₀ (hab _) (abs_nonneg _) (hab _))
      (abs_nonneg _) (hab _))]

/-- Given the (fixed) tag-digit borrow `e`, the tag pairs form a whole ordinary antidiagonal. -/
lemma borrow_section_sum {α : Type*} [AddCommMonoid α] (T : Fin K) {c : ℕ} (hc : c ≤ 1)
    (e : ℕ) (he : e ≤ 1) (hOK : c ≤ T.val + K*e) (f : Fin K → Fin K → α) :
    (∑ t : Fin K with borrow T.val t.val c = e, f t (mate T t c hc)) =
      ∑ ij ∈ anti K (T.val+K*e-c), f ij.1 ij.2 := by
  have rev (i j : Fin K) (hj : i.val+j.val = T.val+K*e-c) :
      borrow T.val i.val c = e ∧ mate T i c hc = j := by
    have h1 := mate_sum T i hc
    have hj' := j.isLt
    have hm := (mate T i c hc).isLt
    have hb := @borrow_le_one T.val i.val c
    apply And.intro
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h|h <;>
        simp only [h, mul_zero, mul_one] at * <;> omega
    · apply Fin.ext
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h|h <;>
        simp only [h, mul_zero, mul_one] at * <;> omega
  apply sum_nbij' (fun t ↦ (t,mate T t c hc)) Prod.fst
  · intro t ht
    simpa [anti, (mem_filter.mp ht).2] using tag_sum_eq T t hc
  · rintro ⟨i,j⟩ hij
    apply mem_filter.mpr
    exact ⟨mem_univ _, (rev i j ((mem_filter.mp hij).2)).1⟩
  · simp
  · rintro ⟨i,j⟩ hij
    exact Prod.ext rfl (rev i j ((mem_filter.mp hij).2)).2
  · simp

lemma labelSum_eq {s i j : ℕ} (h : i+j = s) :
    label K i + label K j = stride K * (s+2)-2 := by
  have hl : label K i + label K j + 2 = stride K * (s+2) := by
    rw [← h, show label K i + label K j + 2 = (label K i + 1) + (label K j + 1) by omega,
      label_succ, label_succ]
    ring
  omega

/-- Sign-choice bound translated to the real diagonal of a digit. -/
lemma signed_slice_section (hp : 2*label K K < p)
    (hsign : ∀ s : ℕ, (∑ ij ∈ anti K s, signed p (label K ij.1.val) * signed p (label K ij.2.val))^4 ≤
      500*(K:ℤ)^3) (T : Fin K) {c : ℕ} (hc : c ≤ 1) {e : ℕ} (he : e ≤ 1) (X Y : Fin p) :
    |∑ t : Fin K with borrow T.val t.val c=e, (sliceRep (chartFun K p) t (mate T t c hc) X Y - 1)| ≤
      5*(K:ℝ)^(3/4:ℝ) := by
  by_cases hOK : c ≤ T.val + K*e
  · rw [borrow_section_sum (f := fun t u ↦ sliceRep (chartFun K p) t u X Y - 1) T hc e he hOK]
    let s := T.val+K*e-c
    let D := fun i : Fin K ↦ signed p (label K i.val)
    let S := ∑ ij ∈ anti K s, D ij.1 * D ij.2
    let a := quadraticChar (ZMod p) (((stride K * (s+2) - 2 : ℕ) : ZMod p)*
      ZMod.finEquiv p Y - (ZMod.finEquiv p X)^2)
    have hs : (∑ ij ∈ anti K s, (sliceRep (chartFun K p) ij.1 ij.2 X Y - 1)) = (S*a:ℤ) := by
      dsimp only [S,a,D]
      rw [Int.cast_mul, Int.cast_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro ij hij
      rw [slice_chart_eq hp, labelSum_eq (mem_filter.mp hij).2]
      ring
    rw [show T.val+K*e-c = s from rfl, hs, Int.cast_mul, abs_mul]
    have ha : |(a:ℝ)| ≤ 1 := by exact_mod_cast abs_qc _
    calc |(S:ℝ)| * |(a:ℝ)| ≤ |(S:ℝ)| * 1 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
         _ ≤ _ := by
           rw [mul_one]
           apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
           rw [(show Even 4 from ⟨2,rfl⟩).pow_abs, mul_pow, ←Real.rpow_mul_natCast (by positivity),
             show (3/4:ℝ) * ((4 : ℕ):ℝ) = 3 by norm_num, Real.rpow_ofNat]
           have hS : (S:ℝ)^4 ≤ 500*(K:ℝ)^3 := by exact_mod_cast hsign s
           nlinarith [show 0 ≤ (K:ℝ)^3 by positivity]
  · have hem : univ.filter (fun t : Fin K ↦ borrow T.val t.val c = e) = ∅ := by
      ext t
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hb
      have h := mate_sum T t hc
      rw [hb] at h
      omega
    rw [hem]; simp; positivity

/-- One local digit has an absolutely small normalized error when `H,K → ∞`. -/
theorem slot_error (hp : 2*label K K < p)
    (hsign : ∀ s : ℕ, (∑ ij ∈ anti K s, signed p (label K ij.1.val) * signed p (label K ij.2.val))^4 ≤
      500*(K:ℤ)^3) {H : ℕ} (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p)
    {c : ℕ} (hc : c ≤ 1) :
    |slotCount (chartFun K p) T X J Y c hc - (H:ℝ)*K| ≤ (K:ℝ)*4 + H*(10*(K:ℝ)^(3/4:ℝ)) := by
  have bound := slot_close (chartFun K p) T X J Y hc (slice_chart_le_two hp)
    (fun Y' _ he X' ↦ signed_slice_section hp hsign T hc he X' Y')
  linarith

end Erdos66.SlotSigns
