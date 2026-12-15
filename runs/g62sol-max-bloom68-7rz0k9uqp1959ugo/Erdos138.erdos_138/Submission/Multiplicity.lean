import Submission.Radix

/-! The quotient guard and quadratic bin jointly rule out three equal labels. -/

namespace Erdos138Construction

set_option autoImplicit false

/-- The contrast for successive gaps `r` and `t`. -/
private def contrast (r t A B C : ℤ) : ℤ := t * A - (r + t) * B + r * C

private theorem contrast_const (r t A : ℤ) : contrast r t A A A = 0 := by
  unfold contrast
  ring

private theorem contrast_weighted_sum {ι : Type*} (s : Finset ι) (r t : ℤ)
    (w A B C : ι → ℤ) :
    contrast r t (∑ i ∈ s, w i * A i) (∑ i ∈ s, w i * B i) (∑ i ∈ s, w i * C i) =
      ∑ i ∈ s, w i * contrast r t (A i) (B i) (C i) := by
  unfold contrast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem contrast_sum {ι : Type*} (s : Finset ι) (r t : ℤ) (A B C : ι → ℤ) :
    contrast r t (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) =
      ∑ i ∈ s, contrast r t (A i) (B i) (C i) := by
  simpa only [one_mul] using contrast_weighted_sum s r t (fun _ => 1) A B C

private theorem contrast_split (r t A B C D : ℤ) :
    contrast r t A B C =
      contrast r t (A % D) (B % D) (C % D) + D * contrast r t (A / D) (B / D) (C / D) := by
  calc
    _ = contrast r t (A % D + D * (A / D)) (B % D + D * (B / D))
          (C % D + D * (C / D)) := by simp only [Int.emod_add_mul_ediv]
    _ = _ := by unfold contrast; ring

private theorem contrast_dvd {r t A B C D : ℤ}
    (h₁ : A % D = B % D) (h₂ : B % D = C % D) : D ∣ contrast r t A B C := by
  refine ⟨contrast r t (A / D) (B / D) (C / D), ?_⟩
  simpa only [h₁, h₂, contrast_const, zero_add] using contrast_split r t A B C D

/-- The sum of the positive weights and the magnitude of the negative weight are equal. -/
private theorem contrast_bounds {r t A B C D : ℤ} (hr : 0 < r) (ht : 0 < t)
    (hA : 0 ≤ A ∧ A < D) (hB : 0 ≤ B ∧ B < D) (hC : 0 ≤ C ∧ C < D) :
    -(r + t) * D < contrast r t A B C ∧ contrast r t A B C < (r + t) * D := by
  unfold contrast
  constructor
  · nlinarith only [mul_nonneg ht.le hA.1, mul_nonneg hr.le hC.1,
      mul_lt_mul_of_pos_left hB.2 (add_pos hr ht)]
  · nlinarith only [mul_nonneg (add_pos hr ht).le hB.1,
      mul_lt_mul_of_pos_left hA.2 ht, mul_lt_mul_of_pos_left hC.2 hr]

private theorem contrast_emod_bounds {r t A B C D : ℤ}
    (hr : 0 < r) (ht : 0 < t) (hD : 0 < D) :
    -(r + t) * D < contrast r t (A % D) (B % D) (C % D) ∧
      contrast r t (A % D) (B % D) (C % D) < (r + t) * D :=
  contrast_bounds hr ht
    ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩
    ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩
    ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩

private theorem zero_of_dvd_between {D A : ℤ} (hd : D ∣ A) (hlo : -D < A) (hhi : A < D) :
    A = 0 := by
  by_cases hA : 0 ≤ A
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hA hhi hd
  · have h : -A = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega)
      (Int.dvd_neg.mpr hd)
    omega

/-- Equal low residues force the contrast of the three radix quotients to vanish. -/
private theorem contrast_quot_zero {r t A B C D M : ℤ} (hr : 0 < r) (ht : 0 < t)
    (hD : 0 < D) (hspan : r + t ≤ M) (hlin : contrast r t A B C = 0)
    (h₁ : (A / D) % M = (B / D) % M) (h₂ : (B / D) % M = (C / D) % M) :
    contrast r t (A / D) (B / D) (C / D) = 0 := by
  let W := contrast r t (A / D) (B / D) (C / D)
  have hsplit := contrast_split r t A B C D
  rw [hlin] at hsplit
  change 0 = contrast r t (A % D) (B % D) (C % D) + D * W at hsplit
  have hb := contrast_emod_bounds (A := A) (B := B) (C := C) hr ht hD
  have hDM := mul_le_mul_of_nonneg_right hspan hD.le
  have hlo : -M < W := by
    by_contra! hn
    nlinarith only [mul_le_mul_of_nonneg_left hn hD.le, hb.2, hsplit, hDM]
  have hhi : W < M := by
    by_contra! hn
    nlinarith only [mul_le_mul_of_nonneg_left hn hD.le, hb.1, hsplit, hDM]
  exact zero_of_dvd_between (contrast_dvd h₁ h₂) hlo hhi

/-- A signed radix word with digits strictly between `-K` and `K` has no
nonzero word congruent to zero modulo the full radix power. -/
private theorem signed_radix_zero {K : ℤ} (hK : 0 < K) {m : ℕ} (c : Fin m → ℤ)
    (hc : ∀ i, -K < c i ∧ c i < K) (hd : K ^ m ∣ ∑ i, K ^ i.val * c i) :
    ∀ i, c i = 0 := by
  induction m with
  | zero =>
    intro i
    exact i.elim0
  | succ m ih =>
    let T := ∑ i : Fin m, K ^ i.val * c i.succ
    have hs : (∑ i : Fin (m + 1), K ^ i.val * c i) = c 0 + K * T := by
      rw [Fin.sum_univ_succ]
      simp only [T, Finset.mul_sum, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
        pow_succ', mul_assoc]
    have hdK : K ∣ c 0 + K * T := by
      apply (dvd_mul_right K (K ^ m)).trans
      simpa only [hs, pow_succ'] using hd
    have h0 : c 0 = 0 := zero_of_dvd_between
      (by simpa only [add_sub_cancel_right] using dvd_sub hdK (dvd_mul_right K T))
      (hc 0).1 (hc 0).2
    have hdT : K ^ m ∣ T := by
      apply Int.dvd_of_mul_dvd_mul_left hK.ne'
      simpa only [hs, h0, zero_add, pow_succ'] using hd
    intro i
    exact Fin.cases h0 (fun j => ih (fun j => c j.succ) (fun j => hc j.succ) hdT j) i

private theorem guard_affine {p : Data} {q A B C : ℕ} {r t : ℤ}
    (hr : 0 < r) (ht : 0 < t) (hspan : r + t ≤ (p.k : ℤ) - 1)
    (hD : 0 < (p.M : ℤ) * q)
    (hG : ∀ i : Fin p.m, contrast r t (p.G q i.val A) (p.G q i.val B) (p.G q i.val C) = 0)
    (h₁ : p.guard q A = p.guard q B) (h₂ : p.guard q B = p.guard q C) :
    ∀ i : Fin p.m, contrast r t (p.X q i.val A) (p.X q i.val B) (p.X q i.val C) = 0 := by
  let K : ℤ := (p.k : ℤ) - 1
  let D : ℤ := (p.M : ℤ) * q
  let I (n : ℕ) (i : Fin p.m) := p.G q i.val n / D
  let c (i : Fin p.m) := contrast r t (I A i) (I B i) (I C i)
  have hK : 0 < K := (add_pos hr ht).trans_le hspan
  have hsplit (i : Fin p.m) :
      0 = contrast r t (p.X q i.val A) (p.X q i.val B) (p.X q i.val C) + D * c i := by
    have hs := contrast_split r t (p.G q i.val A) (p.G q i.val B) (p.G q i.val C) D
    rw [hG i] at hs
    exact hs
  have hc (i : Fin p.m) : -K < c i ∧ c i < K := by
    have h := contrast_emod_bounds (A := p.G q i.val A) (B := p.G q i.val B)
      (C := p.G q i.val C) hr ht hD
    change -(r + t) * D < contrast r t (p.X q i.val A) (p.X q i.val B) (p.X q i.val C) ∧
      contrast r t (p.X q i.val A) (p.X q i.val B) (p.X q i.val C) < (r + t) * D at h
    have hDK : (r + t) * D ≤ K * D := mul_le_mul_of_nonneg_right hspan hD.le
    constructor
    · by_contra! hn
      nlinarith only [mul_le_mul_of_nonneg_left hn hD.le, h.2, hsplit i, hDK]
    · by_contra! hn
      nlinarith only [mul_le_mul_of_nonneg_left hn hD.le, h.1, hsplit i, hDK]
  change (∑ i, K ^ i.val * I A i) % K ^ p.m = (∑ i, K ^ i.val * I B i) % K ^ p.m at h₁
  change (∑ i, K ^ i.val * I B i) % K ^ p.m = (∑ i, K ^ i.val * I C i) % K ^ p.m at h₂
  have hd : K ^ p.m ∣ ∑ i, K ^ i.val * c i := by
    simpa only [contrast_weighted_sum] using contrast_dvd (r := r) (t := t) h₁ h₂
  intro i
  have hi := hsplit i
  rw [signed_radix_zero hK c hc hd i, mul_zero, add_zero] at hi
  exact hi.symm

private theorem contrast_square_shift (r t A B C : ℤ) :
    contrast r t (A ^ 2) (B ^ 2) (C ^ 2) =
      2 * A * contrast r t A B C - (r + t) * (B - A) ^ 2 + r * (C - A) ^ 2 := by
  unfold contrast
  ring

private theorem contrast_square {r t A B C : ℤ} (ha : contrast r t A B C = 0) :
    r ^ 2 * contrast r t (A ^ 2) (B ^ 2) (C ^ 2) = r * (r + t) * t * (B - A) ^ 2 := by
  have hgap : r * (C - A) = (r + t) * (B - A) := by
    unfold contrast at ha
    linear_combination ha
  calc
    _ = r * (r * (C - A)) ^ 2 - r ^ 2 * (r + t) * (B - A) ^ 2 := by
      rw [contrast_square_shift, ha]
      ring
    _ = _ := by rw [hgap]; ring

/-- The exact remainder of the bin floor has zero contrast: it is divisible by
`k * D`, but the width of the remainder interval is only `D`. -/
private theorem bin_dvd {r t k D q A B C : ℤ} (hr : 0 < r) (ht : 0 < t)
    (hD : 0 < D) (hspan : r + t ≤ k) (hd : D ∣ contrast r t A B C)
    (h₁ : (k * A / D) % (k * q) = (k * B / D) % (k * q))
    (h₂ : (k * B / D) % (k * q) = (k * C / D) % (k * q)) :
    D * q ∣ contrast r t A B C := by
  obtain ⟨V, hV⟩ := hd
  obtain ⟨v, hv⟩ := contrast_dvd (r := r) (t := t) h₁ h₂
  let E := contrast r t (k * A % D) (k * B % D) (k * C % D)
  have hs : k * contrast r t A B C =
      E + D * contrast r t (k * A / D) (k * B / D) (k * C / D) := by
    calc
      _ = contrast r t (k * A) (k * B) (k * C) := by unfold contrast; ring
      _ = _ := contrast_split r t (k * A) (k * B) (k * C) D
  have hE : E = (k * D) * (V - q * v) := by
    rw [hV, hv] at hs
    linear_combination -hs
  have hb : -(r + t) * D < E ∧ E < (r + t) * D := contrast_emod_bounds hr ht hD
  have hDspan := mul_le_mul_of_nonneg_right hspan hD.le
  have hE0 : E = 0 := zero_of_dvd_between ⟨_, hE⟩
    (by linarith only [hb.1, hDspan]) (by linarith only [hb.2, hDspan])
  refine ⟨v, ?_⟩
  have hk : k ≠ 0 := by omega
  apply mul_left_cancel₀ hk
  calc
    _ = D * (k * q * v) := by rw [hs, hE0, zero_add, hv]
    _ = _ := by ring

/-- For one modulus, the two observations force divisibility of the same
integer formed from the differences of actual radix digits. -/
private theorem modulus_dvd {p : Data} {q A B C : ℕ} {r t : ℤ} {b c : ℕ → ℤ}
    (hr : 0 < r) (ht : 0 < t) (hspan : r + t ≤ (p.k : ℤ) - 1)
    (hM : 0 < (p.M : ℤ)) (hq : 0 < (q : ℤ))
    (hF : ∀ i ≤ p.m, contrast r t (p.F i A) (p.F i B) (p.F i C) = 0)
    (hb : ∀ i ≤ p.m, p.F i B - p.F i A = (p.M : ℤ) * b i)
    (hc : ∀ i ≤ p.m, p.F i C - p.F i A = (p.M : ℤ) * c i)
    (hg₁ : p.guard q A = p.guard q B) (hg₂ : p.guard q B = p.guard q C)
    (hz₁ : p.bin q A = p.bin q B) (hz₂ : p.bin q B = p.bin q C) :
    (q : ℤ) ∣ r * (r + t) * t * (∑ i : Fin p.m, (b i.val - (p.B : ℤ) * b (i.val + 1)) ^ 2) := by
  let e : ℤ := (p.B % q : ℕ)
  let I (i n : ℕ) : ℤ := p.G q i n / ((p.M : ℤ) * q)
  let X (n : ℕ) (i : Fin p.m) : ℤ := p.X q i.val n
  let S (n : ℕ) : ℤ := ∑ i : Fin p.m, (X n i) ^ 2
  let u (g : ℕ → ℤ) (n : ℕ) (i : Fin p.m) : ℤ :=
    g i.val - e * g (i.val + 1) - (q : ℤ) * (I i.val n - I i.val A)
  let U (i : Fin p.m) : ℤ := b i.val - (p.B : ℤ) * b (i.val + 1)
  have hG (i : Fin p.m) : contrast r t (p.G q i.val A) (p.G q i.val B) (p.G q i.val C) = 0 := by
    have ha := hF i.val i.isLt.le
    have ha' := hF (i.val + 1) i.isLt
    unfold Data.G contrast at *
    linear_combination ha - e * ha'
  have hX (i : Fin p.m) : contrast r t (X A i) (X B i) (X C i) = 0 :=
    guard_affine hr ht hspan (mul_pos hM hq) hG hg₁ hg₂ i
  have hparts (i : Fin p.m) (n : ℕ) :
      X n i + (p.M : ℤ) * q * I i.val n = p.F i.val n - e * p.F (i.val + 1) n :=
    Int.emod_add_mul_ediv _ _
  have hstep (g : ℕ → ℤ) (n : ℕ)
      (hh : ∀ i ≤ p.m, p.F i n - p.F i A = (p.M : ℤ) * g i) (i : Fin p.m) :
      X n i - X A i = (p.M : ℤ) * u g n i := by
    dsimp only [u]
    linear_combination hparts i n - hparts i A + hh i.val i.isLt.le - e * hh (i.val + 1) i.isLt
  have hS : contrast r t (S A) (S B) (S C) =
      ∑ i : Fin p.m, contrast r t (X A i ^ 2) (X B i ^ 2) (X C i ^ 2) :=
    contrast_sum Finset.univ r t _ _ _
  have hd : (p.M : ℤ) ^ 2 ∣ contrast r t (S A) (S B) (S C) := by
    rw [hS]
    apply Finset.dvd_sum
    intro i _
    rw [contrast_square_shift, hX i, hstep b B hb i, hstep c C hc i]
    refine ⟨-(r + t) * (u b B i) ^ 2 + r * (u c C i) ^ 2, ?_⟩
    ring
  have hbin : (p.M : ℤ) ^ 2 * q ∣ contrast r t (S A) (S B) (S C) :=
    bin_dvd hr ht (pow_pos hM _) (hspan.trans (by omega)) hd hz₁ hz₂
  have hsq : r ^ 2 * contrast r t (S A) (S B) (S C) =
      (p.M : ℤ) ^ 2 * (r * (r + t) * t * (∑ i : Fin p.m, u b B i ^ 2)) := by
    calc
      _ = ∑ i : Fin p.m, r ^ 2 * contrast r t (X A i ^ 2) (X B i ^ 2) (X C i ^ 2) := by
        rw [hS, Finset.mul_sum]
      _ = ∑ i : Fin p.m, (p.M : ℤ) ^ 2 * (r * (r + t) * t * u b B i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [contrast_square (hX i), hstep b B hb i]
        ring
      _ = _ := by simp only [Finset.mul_sum]
  have hQ' : (q : ℤ) ∣ r * (r + t) * t * (∑ i : Fin p.m, u b B i ^ 2) := by
    apply Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 2 hM.ne')
    rw [← hsq]
    exact dvd_mul_of_dvd_right hbin _
  have hdiff (i : Fin p.m) : (q : ℤ) ∣ u b B i - U i := by
    refine ⟨(p.B : ℤ) / q * b (i.val + 1) - (I i.val B - I i.val A), ?_⟩
    have he : e + (q : ℤ) * ((p.B : ℤ) / q) = (p.B : ℤ) := by
      simpa only [e, Int.natCast_mod] using Int.emod_add_mul_ediv (p.B : ℤ) (q : ℤ)
    dsimp only [u, U]
    linear_combination -(b (i.val + 1)) * he
  have hdiffSq : (q : ℤ) ∣ (∑ i : Fin p.m, u b B i ^ 2) - (∑ i : Fin p.m, U i ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have hfactor : u b B i ^ 2 - U i ^ 2 = (u b B i - U i) * (u b B i + U i) := by ring
    rw [hfactor]
    exact dvd_mul_of_dvd_left (hdiff i) _
  have h := dvd_sub hQ' (dvd_mul_of_dvd_right hdiffSq (r * (r + t) * t))
  change (q : ℤ) ∣ r * (r + t) * t * (∑ i : Fin p.m, U i ^ 2)
  rwa [mul_sub, sub_sub_cancel] at h

private theorem radix_digit (p : Data) (i n : ℕ) :
    p.F i n - (p.B : ℤ) * p.F (i + 1) n = (((n / p.B ^ i) % p.B : ℕ) : ℤ) := by
  have h := congrArg (fun a : ℕ => (a : ℤ)) (Nat.mod_add_div (n / p.B ^ i) p.B)
  simp only [Int.natCast_add, Int.natCast_mul, Nat.div_div_eq_div_mul, ← pow_succ] at h
  unfold Data.F
  linarith only [h]

private theorem radix_digit_bounds {p : Data} (hB : 0 < p.B) (i n : ℕ) :
    0 ≤ p.F i n - (p.B : ℤ) * p.F (i + 1) n ∧
      p.F i n - (p.B : ℤ) * p.F (i + 1) n < (p.B : ℤ) := by
  rw [radix_digit]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (Nat.mod_lt (n / p.B ^ i) hB)⟩

/-- The common digit variation is nonzero and bounded by the high digit range. -/
private theorem energy_bounds {p : Data} {A B : ℕ} {b : ℕ → ℤ}
    (hM : 0 < (p.M : ℤ)) (hB : 0 < p.B) (hAB : A < B)
    (hb : ∀ i ≤ p.m, p.F i B - p.F i A = (p.M : ℤ) * b i) (hbtop : b p.m = 0) :
    let U := fun i : Fin p.m => b i.val - (p.B : ℤ) * b (i.val + 1)
    0 < (∑ i, U i ^ 2) ∧ (∑ i, U i ^ 2) ≤ (p.m : ℤ) * (p.R : ℤ) ^ 2 := by
  intro U
  have hu (i : Fin p.m) : -(p.R : ℤ) < U i ∧ U i < (p.R : ℤ) := by
    have hh : (p.M : ℤ) * U i = (p.F i.val B - (p.B : ℤ) * p.F (i.val + 1) B) -
        (p.F i.val A - (p.B : ℤ) * p.F (i.val + 1) A) := by
      dsimp only [U]
      linear_combination -hb i.val i.isLt.le + (p.B : ℤ) * hb (i.val + 1) i.isLt
    have hA := radix_digit_bounds hB i.val A
    have hB' := radix_digit_bounds hB i.val B
    have hBc : (p.B : ℤ) = (p.M : ℤ) * p.R := by simp only [Data.B, Int.natCast_mul]
    constructor
    · by_contra! hn
      nlinarith only [hA.2, hB'.1, hh, hBc, mul_le_mul_of_nonneg_left hn hM.le]
    · by_contra! hn
      nlinarith only [hB'.2, hA.1, hh, hBc, mul_le_mul_of_nonneg_left hn hM.le]
  have hne : ∃ i, U i ≠ 0 := by
    by_contra! hn
    have h0 : b 0 = 0 := Nat.decreasingInduction (motive := fun i _ => b i = 0)
      (fun i hi ih => by simpa only [U, ih, mul_zero, sub_zero] using hn ⟨i, hi⟩)
      hbtop (Nat.zero_le _)
    have hh := hb 0 (Nat.zero_le _)
    simp only [Data.F, pow_zero, Nat.div_one, h0, mul_zero] at hh
    omega
  obtain ⟨i, hi⟩ := hne
  constructor
  · exact Finset.sum_pos' (fun j _ => sq_nonneg (U j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  · calc
      _ ≤ ∑ _i : Fin p.m, (p.R : ℤ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h₁ : 0 ≤ (p.R : ℤ) - U j := by linarith only [(hu j).2]
        have h₂ : 0 ≤ (p.R : ℤ) + U j := by linarith only [(hu j).1]
        nlinarith only [mul_nonneg h₁ h₂]
      _ = _ := by simp

private theorem prod_dvd_of_pairwise {ι : Type*} [DecidableEq ι] {J : Finset ι}
    {Q : ι → ℕ} {A : ℕ} (hcop : Pairwise (fun i j => Nat.Coprime (Q i) (Q j)))
    (hd : ∀ i ∈ J, Q i ∣ A) : (∏ i ∈ J, Q i) ∣ A := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro i hi
      exact hcop (by rintro rfl; exact ha hi)
    · exact hd _ (Finset.mem_insert_self _ _)
    · exact ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- No label is attained at three distinct times of a fitted progression. -/
theorem label_no_triple {p : Data} {s : ℕ} {Q : Fin s → ℕ} (h : p.Valid Q)
    {a d : ℕ} (hf : Fits p.N p.k a d) {x y z : Fin p.k} (hxy : x < y) (hyz : y < z)
    (e₁ : p.label Q (a + x.val * d) = p.label Q (a + y.val * d))
    (e₂ : p.label Q (a + y.val * d) = p.label Q (a + z.val * d)) : False := by
  let n (i : Fin p.k) := a + i.val * d
  let A := n x
  let B := n y
  let C := n z
  let r : ℤ := (y.val : ℤ) - x.val
  let t : ℤ := (z.val : ℤ) - y.val
  have hr : 0 < r := sub_pos.mpr (by exact_mod_cast (show x.val < y.val from hxy))
  have ht : 0 < t := sub_pos.mpr (by exact_mod_cast (show y.val < z.val from hyz))
  have hspan : r + t ≤ (p.k : ℤ) - 1 := by
    have hz : (z.val : ℤ) < p.k := by exact_mod_cast z.isLt
    dsimp only [r, t]
    omega
  have hMbig : (2 : ℤ) * p.k < p.M := by exact_mod_cast h.hM
  have hM : 0 < (p.M : ℤ) := by omega
  have hBn : 0 < p.B := by
    have hMn : 0 < p.M := by exact_mod_cast hM
    exact Nat.mul_pos hMn (by have := h.hR; omega)
  have hfit (i : Fin p.k) : n i < p.N := by
    have hi : i.val ≤ p.k - 1 := by have := i.isLt; omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a).trans_lt hf.2
  have htop (i : Fin p.k) : p.F p.m (n i) = 0 := by
    have hi : n i < p.B ^ p.m := hfit i
    simp only [Data.F, Nat.div_eq_of_lt hi, Int.natCast_zero]
  have hl₁ : p.low A = p.low B := congrArg Prod.fst e₁
  have hl₂ : p.low B = p.low C := congrArg Prod.fst e₂
  have hnlin : contrast r t (A : ℤ) (B : ℤ) (C : ℤ) = 0 := by
    dsimp only [A, B, C, n, r, t, contrast]
    push_cast
    ring
  have hF (i : ℕ) (hi : i ≤ p.m) : contrast r t (p.F i A) (p.F i B) (p.F i C) = 0 := by
    rcases hi.lt_or_eq with hlt | rfl
    · have hD : 0 < ((p.B ^ i : ℕ) : ℤ) := by exact_mod_cast (pow_pos hBn i)
      have h₁ := congrFun hl₁ ⟨i, hlt⟩
      have h₂ := congrFun hl₂ ⟨i, hlt⟩
      have hspanM : r + t ≤ (p.M : ℤ) := by omega
      exact contrast_quot_zero hr ht hD hspanM hnlin h₁ h₂
    · simp only [A, B, C, htop, contrast_const]
  let step (P : ℕ) (i : ℕ) := (p.F i P - p.F i A) / (p.M : ℤ)
  let b := step B
  let c := step C
  have hstep (P : Fin p.k) (hl : p.low A = p.low (n P)) (i : ℕ) (hi : i ≤ p.m) :
      p.F i (n P) - p.F i A = (p.M : ℤ) * step (n P) i := by
    rcases hi.lt_or_eq with hlt | rfl
    · have hmod : p.F i A % (p.M : ℤ) = p.F i (n P) % (p.M : ℤ) := congrFun hl ⟨i, hlt⟩
      exact (Int.mul_ediv_cancel_of_dvd (Int.modEq_iff_dvd.mp hmod)).symm
    · simp only [step, A, htop, sub_zero, Int.zero_ediv, mul_zero]
  have hb (i : ℕ) (hi : i ≤ p.m) : p.F i B - p.F i A = (p.M : ℤ) * b i := hstep y hl₁ i hi
  have hc (i : ℕ) (hi : i ≤ p.m) : p.F i C - p.F i A = (p.M : ℤ) * c i :=
    hstep z (hl₁.trans hl₂) i hi
  have hbtop : b p.m = 0 := by simp only [b, step, A, B, htop, sub_zero, Int.zero_ediv]
  have hAB : A < B := Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_right (show x.val < y.val from hxy) hf.1) a
  let E := r * (r + t) * t * (∑ i : Fin p.m, (b i.val - (p.B : ℤ) * b (i.val + 1)) ^ 2)
  have henergy := energy_bounds hM hBn hAB hb hbtop
  have hEpos : 0 < E := mul_pos (mul_pos (mul_pos hr (add_pos hr ht)) ht) henergy.1
  have hk : 0 ≤ (p.k : ℤ) := Int.natCast_nonneg _
  have hrk : r ≤ (p.k : ℤ) := by omega
  have htk : t ≤ (p.k : ℤ) := by omega
  have hspank : r + t ≤ (p.k : ℤ) := by omega
  have hpi : r * (r + t) * t ≤ (p.k : ℤ) ^ 3 := by
    calc
      _ ≤ (p.k : ℤ) * p.k * p.k := mul_le_mul
        (mul_le_mul hrk hspank (add_pos hr ht).le hk) htk ht.le (mul_nonneg hk hk)
      _ = _ := by ring
  have hEbound : E ≤ ((p.m * p.k ^ 3 * p.R ^ 2 : ℕ) : ℤ) := by
    push_cast
    calc
      _ ≤ (p.k : ℤ) ^ 3 * ((p.m : ℤ) * (p.R : ℤ) ^ 2) :=
        mul_le_mul hpi henergy.2 henergy.1.le (pow_nonneg hk _)
      _ = _ := by ring
  have hEdvd (j : Fin s) : (Q j : ℤ) ∣ E := by
    have hq : 0 < (Q j : ℤ) := by exact_mod_cast (show 0 < Q j by have := h.hQ j; omega)
    have ho₁ : p.obs (Q j) A = p.obs (Q j) B := congrFun (congrArg Prod.snd e₁) j
    have ho₂ : p.obs (Q j) B = p.obs (Q j) C := congrFun (congrArg Prod.snd e₂) j
    exact modulus_dvd hr ht hspan hM hq hF hb hc (congrArg Prod.fst ho₁) (congrArg Prod.fst ho₂)
      (congrArg Prod.snd ho₁) (congrArg Prod.snd ho₂)
  have hcast : (E.toNat : ℤ) = E := Int.toNat_of_nonneg hEpos.le
  have hprod : (∏ j, Q j) ∣ E.toNat := prod_dvd_of_pairwise h.hcop (fun j _ =>
    Int.natCast_dvd_natCast.mp (show (Q j : ℤ) ∣ (E.toNat : ℤ) by rw [hcast]; exact hEdvd j))
  have hle := Nat.le_of_dvd (show 0 < E.toNat by omega) hprod
  have hEn : E.toNat ≤ p.m * p.k ^ 3 * p.R ^ 2 := by
    have hh : (E.toNat : ℤ) ≤ ((p.m * p.k ^ 3 * p.R ^ 2 : ℕ) : ℤ) := hcast ▸ hEbound
    exact_mod_cast hh
  exact (not_lt_of_ge (hle.trans hEn)) h.hprod

end Erdos138Construction
