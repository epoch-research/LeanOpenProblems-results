import Submission.R970.EndpointFejer8
import Submission.R970.EndpointLocal8

/-! # A polynomially quantitative finite sawtooth transfer

The translates of the squared Dirichlet kernel constitute an exact discrete
partition on the circle. This estimate includes atoms lying exactly at the
sawtooth seam. Only the weights (not the phases) have to be nonnegative.
-/
namespace Erdos970.Endpoint8
open Finset

private lemma kern_pos' (D : ℕ) (x : ℝ) : 0 ≤ Kern D x := by unfold Kern; positivity

/-- The `B` edge indices at either end of the grid. -/
private def bd (D B : ℕ) : Finset ℕ := range B ∪ Ico (D-B) D

private lemma bd_card (D B : ℕ) : (bd D B).card ≤ 2*B := by
  unfold bd; have := card_union_le (range B) (Ico (D-B) D); simp at this; omega

private lemma bd_sub {D B : ℕ} (h : B ≤ D) : bd D B ⊆ range D := by
  intro a ha; rcases mem_union.mp ha with ha|ha
  · exact mem_range.mpr ((mem_range.mp ha).trans_le h)
  · exact mem_range.mpr (mem_Ico.mp ha).2

private lemma interior {D B a : ℕ} (ha : a ∈ range D) (hb : a ∉ bd D B) : B ≤ a ∧ a+B ≤ D := by
  have hp : a < D := mem_range.mp ha
  simp [bd,hp] at hb; omega

/-- For one endpoint, the error weighted by its Fejér grid is small except for
the grid boundary contribution. The latter is charged by its column mass, not by
the number of original endpoints near an integer. -/
private lemma row_error (D B : ℕ) {δ x : ℝ} (hD : 0 < D) (hBD : B ≤ D)
    (hδ : 0 < δ) (hδB : δ = (B:ℝ)/D) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (∑ a ∈ range D, |x - (a:ℝ)/D| * Kern D (x-(a:ℝ)/D)) ≤
      δ + 1/((D:ℝ)*δ^2) + ∑ a ∈ bd D B, Kern D (x-(a:ℝ)/D) := by
  let k (a : ℕ) := Kern D (x-(a:ℝ)/D)
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hb' := bd_sub hBD
  have h1 : ∀ a ∈ range D, |x-(a:ℝ)/D| ≤ 1 := by
    intro a ha
    have h0 : 0 ≤ (a:ℝ)/D := by positivity
    have hle : (a:ℝ)/D ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast (mem_range.mp ha).le)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have term a (ha : a ∈ range D) : |x-(a:ℝ)/D| *k a ≤ δ*k a + 1/((D:ℝ)^2*δ^2) +
      (if a∈bd D B then k a else 0) := by
    have hk := kern_pos' D (x-(a:ℝ)/D)
    change 0 ≤ k a at hk
    by_cases hab : a∈bd D B
    · rw [if_pos hab]; have h := mul_le_mul_of_nonneg_right (h1 a ha) hk
      nlinarith only [h, mul_nonneg hδ.le hk, show 0 ≤ 1/((D:ℝ)^2*δ^2) from by positivity]
    rw [if_neg hab,add_zero]
    rcases le_or_gt |x-(a:ℝ)/D| δ with hclose|hfar
    · exact (mul_le_mul_of_nonneg_right hclose hk).trans (le_add_of_nonneg_right (by positivity))
    have hw := interior ha hab
    have hw1 : δ ≤ (a:ℝ)/D := by rw [hδB]; exact (div_le_div_iff_of_pos_right hd).mpr (by exact_mod_cast hw.1)
    have hw2 : (a:ℝ)/D ≤ 1-δ := by
      rw [hδB]; apply (le_sub_iff_add_le).mpr
      rw [← add_div,div_le_one hd]; exact_mod_cast hw.2
    have hsmall := EndpointLocal8.kernel_small D hD x ((a:ℝ)/D) δ hx hx1 (by positivity)
      (by linarith) hδ hfar.le (abs_le.mpr ⟨by linarith, by linarith⟩)
    change k a ≤ _ at hsmall
    exact (show _ ≤ k a by simpa using mul_le_mul_of_nonneg_right (h1 a ha) hk).trans
      (hsmall.trans (le_add_of_nonneg_left (mul_nonneg hδ.le hk)))
  change (∑ a ∈ range D, |x-(a:ℝ)/D| *k a) ≤ _
  calc
    _ ≤ ∑ a ∈ range D, (δ*k a+1/((D:ℝ)^2*δ^2)+(if a∈bd D B then k a else 0)) := sum_le_sum term
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, show ∑ a ∈ range D, k a = 1 from grid_sum D hD x,
        mul_one, sum_const, card_range, nsmul_eq_mul, ← sum_filter]
      have hf : (range D).filter (· ∈ bd D B) = bd D B := by ext a; simp; exact fun h => mem_range.mp (hb' h)
      rw [hf]; congr 2; field_simp

/-- Quantitative sawtooth estimate including integer points. Take `B=T², D=T³` to make the
first three errors `O(1/T)`; the tolerance in each of the Fourier modes can be chosen
independently of this smoothing. Valid for any nonnegative weights on a finite table. -/
theorem sawtooth_bound {ι : Type*} (I : Finset ι) (w x : ι → ℝ) (D B : ℕ)
    (hD : 0 < D) (hB : 0 < B) (hBD : B ≤ D) (hw : ∀ i∈I, 0 ≤ w i) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ k : ℤ, k ≠ 0 → k.natAbs < D → ‖∑ i∈I, (w i:ℂ) * E ((k:ℝ)*x i)‖ ≤ ε) :
    |(∑ i∈I, w i*(Int.fract (x i)-1/2))| ≤
      (∑ i∈I,w i)*(3*(B:ℝ)/D + 1/((D:ℝ)*(B/D:ℝ)^2) + 1/(2*(D:ℝ))) + (D+2*(B:ℝ))*ε := by
  let f i := Int.fract (x i)
  let μ := ∑ i∈I, w i
  let v (a : ℕ) := (a:ℝ)/D
  let K i a := Kern D (f i-v a)
  let C a := ∑ i∈I, w i * K i a
  let δ := (B:ℝ)/D
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hδ : 0 < δ := div_pos (Nat.cast_pos.mpr hB) hd
  have hm : 0 ≤ μ := sum_nonneg hw
  have hrow i : ∑ a∈range D, K i a = 1 := grid_sum D hD (f i)
  have hK i a : 0 ≤ K i a := kern_pos' ..
  have hcol a : |C a - μ/D| ≤ ε := by
    apply grid_character I w f D hD (v a) ε hε
    intro k hk hkD; simpa only [f,E, EndpointLocal8.e_fract] using hb k hk hkD
  have hcol' a : C a ≤ μ/D+ε := by have := (abs_le.mp (hcol a)).2; linarith
  have had a (ha:a∈range D) : 0 ≤ v a ∧ v a ≤ 1 := ⟨by unfold v;positivity,
    (div_le_one hd).mpr (by exact_mod_cast (mem_range.mp ha).le)⟩
  have hbound := sum_le_sum (s:=I) fun i hi => mul_le_mul_of_nonneg_left
    (row_error D B (x:=f i) hD hBD hδ rfl (Int.fract_nonneg _) (Int.fract_lt_one _).le) (hw i hi)
  change (∑ i∈I, w i*(∑ a∈range D, |f i-v a| *K i a)) ≤
    ∑ i∈I,w i*(δ+1/((D:ℝ)*δ^2)+∑ a∈bd D B,K i a) at hbound
  simp only [mul_add, mul_sum, sum_add_distrib] at hbound
  rw [← sum_mul, ← sum_mul, sum_comm (s:=I) (t:=bd D B)] at hbound
  have hbad : ∑ a∈bd D B,C a ≤ 2*(B:ℝ)*(μ/D+ε) := calc
    _ ≤ ∑ _a∈bd D B,(μ/D+ε) := sum_le_sum (fun a _ => hcol' a)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast bd_card D B
  have herr₁ : |(∑ i∈I,w i*f i) - ∑ a∈range D, v a*C a| ≤ μ*(δ+1/((D:ℝ)*δ^2)) + 2*B*(μ/D+ε) := by
    have he : (∑ i∈I,w i*f i) - (∑ a∈range D,v a*C a) =
        ∑ i∈I, ∑ a∈range D, w i*((f i-v a)*K i a) := by
      simp only [sub_mul,mul_sub,sum_sub_distrib,C,mul_sum]
      rw [sum_comm (s:=range D) (t:=I)]
      congr 1
      · simp only [← mul_sum,hrow,mul_one]
      · apply sum_congr rfl;intro i _; apply sum_congr rfl; intro a _; ring
    rw [he]
    calc
      _ ≤ ∑ i∈I,∑ a∈range D,w i* (|f i-v a| *K i a) := by
        apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro i hi
        apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum;intro a _
        simp only [abs_mul,abs_of_nonneg (hw i hi),abs_of_nonneg (hK i a)]; exact le_rfl
      _ ≤ _ := hbound.trans (by dsimp [μ,C] at *; linarith)
  have herr₂ : |(∑ a∈range D,v a*C a) - (∑ a∈range D,v a)*(μ/D)| ≤ D*ε := by
    rw [sum_mul, ← sum_sub_distrib]
    calc
      _ ≤ ∑ a∈range D, |v a*(C a-μ/D)| := by
        simpa only [mul_sub] using abs_sum_le_sum_abs (fun a => v a * C a - v a * (μ / D)) (range D)
      _ ≤ ∑ _a∈range D, ε := by
        apply sum_le_sum; intro a ha; rw [abs_mul,abs_of_nonneg (had a ha).1]
        exact (mul_le_mul (had a ha).2 (hcol a) (abs_nonneg _) zero_le_one).trans (one_mul ε).le
      _ = _ := by simp
  have havg : (∑ a∈range D,v a)*(μ/D) - μ/2 = -(μ/(2*D)) := by
    have hc : (∑ a∈range D, (a:ℝ)) * 2 = (D:ℝ)*((D:ℝ)-1) := by
      have h0 : (∑ a∈range D,(a:ℝ))*2=(D:ℝ)*(↑(D-1:ℕ):ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast sum_range_id_mul_two D
      rwa [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one] at h0
    dsimp only [v]; rw [← sum_div]; field_simp; linear_combination μ*hc
  have herr₃ : |(∑ a∈range D,v a)*(μ/D)-μ/2| ≤ μ/(2*D) := by rw [havg,abs_neg,abs_of_nonneg (by positivity)]
  have habs := abs_sub_le (∑ i∈I,w i*f i) (∑ a∈range D,v a*C a) ((∑ a∈range D,v a)*(μ/D))
  have hacs := abs_sub_le (∑ i∈I,w i*f i) ((∑ a∈range D,v a)*(μ/D)) (μ/2)
  rw [show (∑ i∈I,w i*(Int.fract (x i)-1/2))=(∑ i∈I,w i*f i)-μ/2 by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,μ,f]; ring]
  change _ ≤ μ*(3*B/D+1/((D:ℝ)*δ^2)+1/(2*D))+(D+2*(B:ℝ))*ε
  refine (hacs.trans <| add_le_add (habs.trans <| add_le_add herr₁ herr₂) herr₃).trans_eq ?_
  dsimp only [δ]; ring

/-- Cubic cutoff. If the nonzero modes below `T³` are bounded by `ε`, the total error
is at most `5 * mass / T + 3 * T³ * ε`. There are no excluded seam values. -/
theorem sawtooth_power {ι : Type*} (I : Finset ι) (w x : ι → ℝ) (T : ℕ) (hT : 0 < T)
    (hw : ∀ i∈I, 0 ≤ w i) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ k : ℤ, k ≠ 0 → k.natAbs < T^3 → ‖∑ i∈I, (w i:ℂ) * E ((k:ℝ)*x i)‖ ≤ ε) :
    |(∑ i∈I, w i*(Int.fract (x i)-1/2))| ≤ (∑ i∈I,w i)*(5/T) + 3*(T:ℝ)^3*ε := by
  have h23 : T^2 ≤ T^3 := Nat.pow_le_pow_right hT (by norm_num)
  have h := sawtooth_bound I w x (T^3) (T^2) (pow_pos hT _) (pow_pos hT _) h23 hw ε hε hb
  push_cast at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sum_nonneg hw))
    (mul_le_mul_of_nonneg_right ?_ hε))
  · have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    have ht1 : 1 ≤ (T:ℝ) := by exact_mod_cast hT
    field_simp; nlinarith [pow_le_pow_right₀ ht1 (by decide : 2≤4)]
  · linarith [(show (T:ℝ)^2 ≤ (T:ℝ)^3 by exact_mod_cast h23)]

/-- An individual arithmetic endpoint identity in the half-open convention `[0,H)`.
In particular its floor errors are the difference of *two* sawtooths even when an
endpoint belongs to the selected progression. -/
theorem count_endpoint (H d a : ℕ) (hd : 0 < d) (ha : a < d) :
    (#{n ∈ range H | n ≡ a [MOD d]}:ℝ) - (H:ℝ)/d =
      Int.fract (((a:ℝ)-H)/d) - Int.fract ((a:ℝ)/d) := by
  have hh := Nat.count_modEq_card H hd a
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt ha] at hh
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hc : H%d < d := Nat.mod_lt _ hd
  have hc' : ((H%d:ℕ):ℝ) < d := by exact_mod_cast hc
  have ha' : (a:ℝ) < d := by exact_mod_cast ha
  have hid : (H:ℝ) = d*(↑(H/d:ℕ):ℝ) + ↑(H%d:ℕ) := by exact_mod_cast (Nat.div_add_mod H d).symm
  let v := ((a:ℝ)-(↑(H%d:ℕ):ℝ))/d
  have hshift : ((a:ℝ)-H)/d = v-↑(H/d:ℕ) := by dsimp [v]; field_simp; linarith
  rw [hshift, Int.fract_sub_natCast, Int.fract_eq_self.mpr
    ⟨div_nonneg (Nat.cast_nonneg _) hd'.le,(div_lt_one hd').mpr ha'⟩, hh]
  have hlo : -1 < v := (lt_div_iff₀ hd').mpr (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have hhi : v < 1 := (div_lt_one hd').mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (H%d)])
  by_cases h : a < H%d
  · have hv : v < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast h)) hd'
    have hf : ⌊v⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
    rw [if_pos h,Int.fract,hf]; push_cast; dsimp [v]; field_simp; linarith
  · have hle : (↑(H%d:ℕ):ℝ) ≤ a := by exact_mod_cast Nat.le_of_not_gt h
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hle) hd'.le
    rw [if_neg h,add_zero,Int.fract_eq_self.mpr ⟨hv,hhi⟩]; dsimp [v]; field_simp; linarith

/-- Character transfer on the actual half-open CRT rows, with modulus and canonical
residue allowed to vary with *every* summand. Both endpoint hypotheses refer to raw
fractional positions, not to any rounded surrogate. -/
theorem count_discrepancy {ι : Type*} (I : Finset ι) (H : ℕ) (d a : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i∈I, 0 < d i) (ha : ∀ i∈I, a i < d i) (hw : ∀ i∈I, 0 ≤ w i)
    (T : ℕ) (hT : 0 < T) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ b ∈ ({0,H} : Finset ℕ), ∀ k:ℤ, k ≠ 0 → k.natAbs < T^3 →
      ‖∑ i∈I, (w i:ℂ)*E ((k:ℝ)*(((a i:ℝ)-b)/d i))‖ ≤ ε) :
    |∑ i∈I, w i*((#{n ∈ range H | n ≡ a i [MOD d i]}:ℝ) - (H:ℝ)/d i)| ≤
      2*((∑ i∈I,w i)*(5/T)+3*(T:ℝ)^3*ε) := by
  let S (b : ℕ) := ∑ i∈I, w i*(Int.fract (((a i:ℝ)-b)/d i)-1/2)
  have hS b (hm : b∈({0,H}:Finset ℕ)) : |S b| ≤ (∑ i∈I,w i)*(5/T)+3*(T:ℝ)^3*ε :=
    sawtooth_power I w _ T hT hw ε hε (hb b hm)
  have he : (∑ i∈I, w i*((#{n ∈ range H | n ≡ a i [MOD d i]}:ℝ)-(H:ℝ)/d i)) = S H-S 0 := by
    dsimp [S]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i hi
    rw [count_endpoint H _ _ (hd i hi) (ha i hi)]; push_cast; simp only [sub_zero]; ring
  rw [he]; linarith only [abs_sub (S H) (S 0), hS H (by simp), hS 0 (by simp)]

end Erdos970.Endpoint8
#print axioms Erdos970.Endpoint8.sawtooth_bound

#print axioms Erdos970.Endpoint8.count_discrepancy
