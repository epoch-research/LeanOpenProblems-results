import Submission.ComparisonMask
import Submission.ProductEstimate

/-! # Removing the sharp product restrictions in the arithmetic Type II estimate -/

namespace Erdos1057
open Finset

private def active (U X : ℕ) := Ioc U X

private def band (U X i : ℕ) := (active U X).filter fun n => Nat.log 2 n = i

private lemma band_spec {U X i n : ℕ} (hn : n ∈ band U X i) :
    n ∈ Ioc U X ∧ n ∈ Ico (2^i) (2*2^i) := by
  obtain ⟨hu,he⟩ := mem_filter.mp hn
  have h0 : n ≠ 0 := ((Nat.zero_le U).trans_lt (mem_Ioc.mp hu).1).ne'
  subst i
  exact ⟨hu, mem_Ico.mpr ⟨Nat.pow_log_le_self 2 h0, by
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n⟩⟩

private lemma split_bands (U X k : ℕ) (h : X < 2^k) (f : ℕ → ℝ) :
    (∑ n ∈ active U X, f n) = ∑ i ∈ range k, ∑ n ∈ band U X i, f n := by
  refine (sum_fiberwise_of_maps_to (g := Nat.log 2) ?_ f).symm
  intro n hn
  obtain ⟨hu,hx⟩ := mem_Ioc.mp hn
  exact mem_range.mpr (Nat.log_lt_of_lt_pow (by omega) (hx.trans_lt h))

private lemma restrict_conv {U X : ℕ} (w : ℕ → ℝ) (a b : ArithmeticFunction ℝ)
    (ha : ∀ i, i ≤ U → a i = 0) (hb : ∀ i, i ≤ U → b i = 0) :
    convError X w a b = ∑ m ∈ active U X, ∑ n ∈ active U X,
      if m*n ∈ Ioc (X/4) X then (w (m*n)-1) * (a m * b n) else 0 := by
  let P := active U X ×ˢ active U X
  let I := Ioc (X/4) X
  let g (p : ℕ × ℕ) := p.1*p.2
  let f (p : ℕ × ℕ) := (w (g p)-1) * (a p.1 * b p.2)
  let S := P.filter fun p => g p ∈ I
  have he : (∑ p ∈ S, f p) = ∑ m ∈ active U X, ∑ n ∈ active U X,
      if m*n ∈ I then (w (m*n)-1) * (a m * b n) else 0 := by
    unfold S; rw [sum_filter]
    exact sum_product _ _ (fun p => if g p ∈ I then f p else 0)
  rw [← he, ← sum_fiberwise_of_maps_to (s := S) (t := I) (g := g)
    (fun _ h => (mem_filter.mp h).2) f]
  refine sum_congr rfl fun z hz => ?_
  have hz0 : 0 < z := (Nat.zero_le _).trans_lt (mem_Ioc.mp hz).1
  rw [ArithmeticFunction.mul_apply, mul_sum]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · rintro ⟨m,n⟩ hp hq
    have he : m*n = z := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hm := (Nat.le_of_dvd hz0 (show m ∣ z from ⟨n,he.symm⟩)).trans (mem_Ioc.mp hz).2
    have hn := (Nat.le_of_dvd hz0 (show n ∣ z from ⟨m,by rw [mul_comm,he]⟩)).trans (mem_Ioc.mp hz).2
    by_cases hm' : m ≤ U
    · simp [ha m hm']
    by_cases hn' : n ≤ U
    · simp [hb n hn']
    exact (hq (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hm',hm⟩, mem_Ioc.mpr ⟨lt_of_not_ge hn',hn⟩⟩,
        show m*n ∈ I by rw [he]; exact hz⟩,he⟩)).elim
  · intro p hp hq
    exact (hq (Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hz0.ne'⟩)).elim
  · intro p hp _
    unfold f g
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

noncomputable def coefficientBound (n : ℕ) := (n.divisors.card : ℝ) + Real.log n

/-- Both orientations are covered by the same bound, with the longer factor first. -/
def TypeIIBox (U X : ℕ) (w : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ M N : ℕ, N ≤ M → M*N ≤ X → X/4 < 2*M*(2*N) →
  ∀ A B : Finset ℕ, (∀ m ∈ A, m ∈ Ioc U X ∧ m ∈ Ico M (2*M)) →
    (∀ n ∈ B, n ∈ Ioc U X ∧ n ∈ Ico N (2*N)) →
    ∀ a b : ℕ → ℝ, (∀ m ∈ A, |a m| ≤ coefficientBound m) →
      (∀ n ∈ B, |b n| ≤ coefficientBound n) →
      |∑ m ∈ A, ∑ n ∈ B, (w (m*n)-1)*(a m*b n)| ≤ E

private lemma TypeIIBox.cut {U X : ℕ} {w : ℕ → ℝ} {E : ℝ} (h : TypeIIBox U X w E)
    {i j : ℕ} (hij : 2^i * 2^j ≤ X) (hji : X/4 < 2*2^i*(2*2^j))
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ coefficientBound m)
    (hb : ∀ n, |b n| ≤ coefficientBound n) :
    CutBound (band U X i) (band U X j) (fun m n => (w (m*n)-1)*(a m*b n)) E := by
  intro c d hc hd
  have ha' (m) (hm : m ∈ band U X i) : |a m * c m| ≤ coefficientBound m := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc _ hm)).trans (ha _)
  have hb' (n) (hn : n ∈ band U X j) : |b n * d n| ≤ coefficientBound n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hd _ hn)).trans (hb _)
  rcases le_total (2^j : ℕ) (2^i) with h₁|h₂
  · have h' := h _ _ h₁ hij hji _ _ (fun _ hi => band_spec hi) (fun _ hj => band_spec hj)
      (fun m => a m * c m) (fun n => b n * d n) ha' hb'
    convert h' using 3
    exact sum_congr rfl fun n _ => by ring
  · rw [mul_comm] at hji hij
    have h' := h _ _ h₂ hij hji _ _ (fun _ hj => band_spec hj) (fun _ hi => band_spec hi)
      (fun n => b n * d n) (fun m => a m * c m) hb' ha'
    rw [sum_comm]
    convert h' using 3
    exact sum_congr rfl fun m _ => by dsimp only; rw [Nat.mul_comm m]; ring

private lemma band_estimate {U X k : ℕ} {w : ℕ → ℝ} {E : ℝ} (h : TypeIIBox U X w E)
    (he : 0 ≤ E) (hk : X < 2^k) (i j : ℕ)
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ coefficientBound m)
    (hb : ∀ n, |b n| ≤ coefficientBound n) :
    |∑ m ∈ band U X i, ∑ n ∈ band U X j, if m*n ∈ Ioc (X/4) X then
      (w (m*n)-1) * (a m * b n) else 0| ≤ 2*((k:ℝ)+1)*E := by
  by_cases hh : 2^i * 2^j ≤ X ∧ X/4 < 2*2^i*(2*2^j)
  · let g (m n : ℕ) := (w (m*n)-1) * (a m*b n)
    let S (T : ℕ) := ∑ m ∈ band U X i, ∑ n ∈ band U X j, if m*n ≤ T then g m n else 0
    have hS (T) (ht : T ≤ X) : |S T| ≤ ((k:ℝ)+1)*E := by
      have hcmp := comparison_bound _ _ k (fun m => m) (fun n => T/n)
        (fun m hm => (mem_Ioc.mp (band_spec hm).1).2.trans_lt hk)
        (fun n _ => (Nat.div_le_self _ _).trans_lt (ht.trans_lt hk))
        g (h.cut hh.1 hh.2 a b ha hb)
      convert hcmp using 2
      exact sum_congr rfl fun m _ => sum_congr rfl fun n hn => by
        have hn0 := (Nat.zero_le U).trans_lt (mem_Ioc.mp (band_spec hn).1).1
        simp only [Nat.le_div_iff_mul_le hn0]
    have hle : |S X - S (X/4)| ≤ 2*((k:ℝ)+1)*E := (abs_sub ..).trans
      ((add_le_add (hS X le_rfl) (hS (X/4) (Nat.div_le_self ..))).trans (le_of_eq (by ring)))
    apply le_trans _ hle
    apply le_of_eq
    congr 1
    unfold S
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    simp only [mem_Ioc,g]
    split_ifs <;> first | omega | ring
  · rw [sum_eq_zero, abs_zero]
    · positivity
    intro m hm
    refine sum_eq_zero fun n hn => if_neg fun hmn => hh ?_
    obtain ⟨hm₀,hm₁⟩ := mem_Ico.mp (band_spec hm).2
    obtain ⟨hn₀,hn₁⟩ := mem_Ico.mp (band_spec hn).2
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hmn
    exact ⟨(Nat.mul_le_mul hm₀ hn₀).trans h₂,h₁.trans_le (Nat.mul_le_mul hm₁.le hn₁.le)⟩

lemma abs_double_sum {ι κ : Type*} (A : Finset ι) (B : Finset κ) (f : ι → κ → ℝ) (E : ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ B, |f i j| ≤ E) :
    |∑ i ∈ A, ∑ j ∈ B, f i j| ≤ A.card * (B.card * E) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := A) (fun i hi =>
    (abs_sum_le_sum_abs _ B).trans (sum_le_sum (h i hi)))

/-- It suffices to bound full rectangular sums, losing at most a cubic in
one plus the bit length of `X`. -/
theorem TypeIIBox.typeII {U X k : ℕ} {w : ℕ → ℝ} {E : ℝ} (h : TypeIIBox U X w E)
    (he : 0 ≤ E) (hk : X < 2^k) (hc : 2000 * ((k : ℝ)+1)^3 * E ≤ (X : ℝ)) :
    TypeII U X w := by
  intro c d ha hb hc' hd
  have ha' (m : ℕ) : |c m| ≤ coefficientBound m :=
    (ha m).trans (le_add_of_nonneg_right (Real.log_natCast_nonneg m))
  have hb' (n : ℕ) : |d n| ≤ coefficientBound n :=
    (hb n).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  let f (m n : ℕ) : ℝ := if m*n ∈ Ioc (X/4) X then (w (m*n)-1)*(c m*d n) else 0
  let F (i j : ℕ) := ∑ m ∈ band U X i, ∑ n ∈ band U X j, f m n
  have eq : convError X w c d = ∑ i ∈ range k, ∑ j ∈ range k, F i j := by
    rw [restrict_conv w c d hc' hd,split_bands U X k hk]
    refine sum_congr rfl fun i _ => ?_
    unfold F
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun m _ => split_bands U X k hk (f m)
  rw [eq]
  have hm := abs_double_sum (range k) (range k) F _
    (fun i _ j _ => band_estimate h he hk i j c d ha' hb')
  rw [card_range] at hm
  refine le_trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 1000)) (le_trans ?_ hc)
  rw [show (k:ℝ)*(k*(2*(k+1)*E)) = 2*k^2*((k:ℝ)+1)*E by ring]
  calc
    _ ≤ 1000 * (2*((k:ℝ)+1)^2*((k:ℝ)+1)*E) := by gcongr; linarith
    _ = _ := by ring

end Erdos1057
