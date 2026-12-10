import Submission.Proof.AbelOne

/-! # Rounding a real bilinear phase onto a larger finite Fourier matrix

This is an elementary large-sieve estimate for `e(F (P/p) (Q/q))` on two
arithmetic progressions. No first-derivative test for trigonometric sums is required.
-/
noncomputable section
namespace RealRoundOne
open Finset
open scoped ComplexConjugate
open AbelOne

/-- Orthogonality along an injectively indexed subset of columns of the cyclic DFT. -/
lemma fourier_column_energy {n : ℕ} [NeZero n] {t : Finset ℕ} {b : ℕ → ZMod n}
    (hinj : Set.InjOn b t) (β : ℕ → ℂ) :
    ∑ x : ZMod n, ‖∑ q ∈ t, β q * ZMod.stdAddChar (x * b q)‖^2 =
        (n : ℝ) * ∑ q ∈ t, ‖β q‖^2 := by
  classical
  let w (x : ZMod n) (q : ℕ) := β q * ZMod.stdAddChar (x*b q)
  have ortho (q r : ℕ) (hq : q ∈ t) (hr : r ∈ t) :
      ∑ x : ZMod n, w x q * conj (w x r) = if r=q then (n:ℂ) * ((‖β q‖^2 : ℝ):ℂ) else (0 : ℂ) := by
    have ex (x : ZMod n) : w x q * conj (w x r) =
        (β q * conj (β r)) * ZMod.stdAddChar (x * (b q - b r)) := by
      simp only [w, map_mul, ← AddChar.inv_apply_eq_conj, mul_sub, AddChar.map_sub_eq_div,
        div_eq_mul_inv]
      ring
    simp_rw [ex]; rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
    split_ifs with e e' e'
    · have hrq := sub_eq_zero.mp e
      subst r
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.card]; ring
    · exact (e' (hinj hq hr (sub_eq_zero.mp e)).symm).elim
    · subst r; simp at e
    · simp
  apply Complex.ofReal_injective
  push_cast
  simp_rw [show ∀ z : ℂ, (‖z‖:ℂ)^2 = z * conj z by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
  change ∑ x : ZMod n, (∑ q ∈ t, w x q) * conj (∑ q ∈ t, w x q) = _
  simp_rw [map_sum, sum_mul, mul_sum]
  rw [sum_comm]; conv_lhs => enter [2,q]; rw [sum_comm]
  calc _ = ∑ q ∈ t, ∑ r ∈ t, (if r=q then (n:ℂ) * ((‖β q‖^2 : ℝ):ℂ) else (0:ℂ)) :=
        sum_congr rfl fun _ hq ↦ sum_congr rfl fun _ hr ↦ ortho _ _ hq hr
    _ = _ := by apply sum_congr rfl; intro q hq; simp [hq, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A submatrix of the full Fourier matrix with injective row and column indices. -/
lemma bilinear_dft {n : ℕ} [NeZero n] {s t : Finset ℕ} {a b : ℕ → ZMod n}
    (ha : Set.InjOn a s) (hb : Set.InjOn b t) :
    BilinearBound s t (fun p q ↦ ZMod.stdAddChar (a p * b q))
      (Real.sqrt (n * (s.card : ℝ) * t.card)) := by
  classical
  intro α β hα hβ
  let G : ZMod n → ℂ := fun x ↦ ∑ q ∈ t, β q * ZMod.stdAddChar (x * b q)
  have lb : ∑ p ∈ s, ‖G (a p)‖^2 ≤ (n : ℝ) * t.card := by
    calc _ = ∑ x ∈ s.image a, ‖G x‖^2 := (sum_image ha).symm
      _ ≤ ∑ x : ZMod n, ‖G x‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = (n : ℝ) * ∑ q ∈ t, ‖β q‖^2 := fourier_column_energy hb β
      _ ≤ (n : ℝ) * ∑ _q ∈ t, (1:ℝ) := by
        gcongr with q hq; nlinarith [norm_nonneg (β q), hβ q hq, sq_nonneg (1-‖β q‖),
          mul_nonneg (sub_nonneg.mpr (hβ q hq)) (add_nonneg zero_le_one (norm_nonneg (β q)))]
      _ = _ := by simp
  have ub : ‖∑ p ∈ s, ∑ q ∈ t, α p * β q * ZMod.stdAddChar (a p * b q)‖ ≤ ∑ p ∈ s, ‖G (a p)‖ := by
    simp_rw [mul_assoc, ← mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum fun p hp ↦ by simpa [G] using mul_le_mul_of_nonneg_right (hα p hp) (norm_nonneg (G (a p))))
  apply ub.trans
  apply Real.le_sqrt_of_sq_le
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1:ℝ)) (fun p ↦ ‖G (a p)‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  calc _ ≤ _ := hcs
    _ ≤ (s.card:ℝ) * ((n:ℝ) * t.card) := mul_le_mul_of_nonneg_left lb (by positivity)
    _ = _ := by ring


/-- Complex coefficient convention for the real frequency `exp(2π i x)`. -/
def e (x : ℝ) : ℂ := Real.fourierChar x
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _
lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by simp only [e, AddChar.map_add_eq_mul, Circle.coe_mul]
lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by simp [e, AddChar.map_neg_eq_inv]
lemma e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ (2*Real.pi)*|x-y| := by
  rw [show e x - e y = (e (x-y) - 1) * e y by rw [sub_mul, ← e_add, sub_add_cancel, one_mul],
    norm_mul, norm_e, mul_one]
  rw [e, Real.fourierChar_apply, mul_comm _ Complex.I]
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2 * Real.pi * (x-y)))

lemma stdAddChar_cast_mul {n : ℕ} [NeZero n] (a b : ℕ) :
    ZMod.stdAddChar ((a : ZMod n) * (b : ZMod n)) = e (a*b/(n:ℝ)) := by
  rw [show (a : ZMod n)*(b : ZMod n) = ((((a*b : ℕ) : ℤ) : ℤ):ZMod n) by norm_cast]
  rw [ZMod.stdAddChar_coe, e, Real.fourierChar_apply]
  push_cast; congr 1; ring

lemma conj_bound {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} (hB : BilinearBound s t K B) :
    BilinearBound s t (fun p q ↦ conj (K p q)) B := by
  intro α β hα hβ
  have H := hB (fun p ↦ conj (α p)) (fun q ↦ conj (β q))
    (fun p hp ↦ by simpa using hα p hp) (fun q hq ↦ by simpa using hβ q hq)
  have ex : conj (∑ p ∈ s, ∑ q ∈ t, conj (α p) * conj (β q) * K p q) =
      ∑ p ∈ s, ∑ q ∈ t, α p * β q * conj (K p q) := by simp [map_sum]
  rw [← ex, Complex.norm_conj]; exact H

/-- Transfer the norm bound at most the sup-norm error times the rectangle size. -/
lemma perturb {s t : Finset ℕ} {K K' : ℕ → ℕ → ℂ} {B δ : ℝ} (hB : BilinearBound s t K' B)
    (h : ∀ p∈s, ∀ q∈t, ‖K p q-K' p q‖ ≤ δ) :
    BilinearBound s t K (B + s.card*t.card*δ) := by
  intro α β hα hβ
  have hx (p q : ℕ) : α p*β q*K p q = (α p*β q*K' p q) + α p*β q*(K p q - K' p q) := by ring
  simp_rw [hx, sum_add_distrib]
  refine (norm_add_le ..).trans (add_le_add (hB _ _ hα hβ) ?_)
  calc _ ≤ _ := norm_sum_le ..
    _ ≤ ∑ p ∈ s, ∑ _q ∈ t, δ := sum_le_sum fun p hp ↦ (norm_sum_le ..).trans (sum_le_sum fun q hq ↦ by
      simp only [norm_mul]; calc _ ≤ (1:ℝ)*1*‖K p q-K' p q‖ := by gcongr; exact hα _ hp; exact hβ _ hq
                                 _ ≤ δ := by simpa using h p hp q hq)
    _ = _ := by simp [mul_assoc]

/-- Uniform rounding parameters are real; only the auxiliary DFT modulus must be integral. -/
theorem rounded {n : ℕ} [NeZero n] {s t : Finset ℕ} (x y : ℕ → ℝ) {B f : ℝ}
    (hB : 0 < B) (hf : 0 < f)
    (hx : ∀ p ∈ s, x p ∈ Set.Icc (0:ℝ) 1) (hy : ∀ q ∈ t, y q ∈ Set.Icc (0:ℝ) 1)
    (hxlt : B < n) (hylt : f < B)
    (hxs : Set.InjOn (fun p ↦ ⌊B * x p⌋₊) s)
    (hys : Set.InjOn (fun q ↦ ⌊((n:ℝ)*f/B) * y q⌋₊) t) :
    BilinearBound s t (fun p q ↦ e (f * x p * y q))
      (Real.sqrt (n*s.card*(t.card : ℝ)) + s.card*t.card*(2*Real.pi*(f/B+B/n))) := by
  let C : ℝ := n*f/B
  let a (p:ℕ) := ⌊B*x p⌋₊
  let b (q:ℕ) := ⌊C*y q⌋₊
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hClt : C < n := (div_lt_iff₀ hB).2 (by nlinarith [mul_pos hn (sub_pos.mpr hylt)])
  have injZ (U : Finset ℕ) (d : ℕ → ℕ) (hd : Set.InjOn d U) (hdlt : ∀ i∈U, d i < n) :
      Set.InjOn (fun i ↦ (d i : ZMod n)) U := by
    intro i hi j hj hev
    apply hd hi hj
    simpa only [ZMod.val_natCast_of_lt (hdlt i hi),ZMod.val_natCast_of_lt (hdlt j hj)] using congrArg ZMod.val hev
  have ha := injZ s a hxs (fun i hi ↦ (Nat.floor_lt (mul_nonneg hB.le (hx i hi).1)).2
    (lt_of_le_of_lt (by nlinarith [(hx i hi).2, mul_nonneg hB.le (sub_nonneg.mpr (hx i hi).2)]) hxlt))
  have hb := injZ t b hys (fun j hj ↦ (Nat.floor_lt (mul_nonneg hC.le (hy j hj).1)).2
    (lt_of_le_of_lt (by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr (hy j hj).2)]) hClt))
  refine perturb (bilinear_dft ha hb) (fun i hi j hj ↦ ?_)
  rw [stdAddChar_cast_mul]
  refine (e_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ha0 : 0 ≤ B*x i := mul_nonneg hB.le (hx _ hi).1
  have hb0 : 0 ≤ C*y j := mul_nonneg hC.le (hy _ hj).1
  have ea0 : 0 ≤ B*x i - a i := sub_nonneg.mpr (Nat.floor_le ha0)
  have eb0 : 0 ≤ C*y j - b j := sub_nonneg.mpr (Nat.floor_le hb0)
  have ea1 : B*x i - a i ≤ 1 := by dsimp [a]; linarith [Nat.lt_floor_add_one (B*x i)]
  have eb1 : C*y j - b j ≤ 1 := by dsimp [b]; linarith [Nat.lt_floor_add_one (C*y j)]
  have Cid : B*C = (n:ℝ)*f := by dsimp [C]; field_simp
  have ain : (a i:ℝ) ≤ B := (Nat.floor_le ha0).trans <| by nlinarith [mul_nonneg hB.le (sub_nonneg.mpr (hx i hi).2)]
  have bid : C*y j ≤ C := by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr (hy j hj).2)]
  have zz : f * x i * y j - a i * b j / (n:ℝ) =
    ((B*x i - a i) * (C*y j) + a i * (C*y j-b j)) / n := by
    field_simp; linear_combination (x i * y j) * (-Cid)
  rw [zz, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hn).2
  calc _ ≤ 1*C + B*1 := add_le_add (mul_le_mul ea1 bid hb0 (by norm_num))
                (mul_le_mul ain eb1 eb0 hB.le)
    _ = _ := by dsimp [C]; field_simp


section Spacing
variable {s : Finset ℕ} {m : ℕ} {P B : ℝ}

/-- The points of the set are at least `m` apart. -/
def Spaced (s : Finset ℕ) (m : ℕ) : Prop := ∀ i ∈ s, ∀ j ∈ s, i < j → i + m ≤ j

lemma spaced_of_modEq (h : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD m]) : Spaced s m := by
  intro i hi j hj hij
  have hm := (Nat.modEq_iff_dvd' hij.le).1 (h _ hi _ hj)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hm
  omega

lemma round_recip_inj (hP : 0 < P) (hs : s ⊆ dyadic P) (hm : Spaced s m)
    (hB : 0 < B) (hL : 4*P ≤ B*m) :
    Set.InjOn (fun i : ℕ ↦ ⌊B*(P/i)⌋₊) s := by
  have sep (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
      ⌊B*(P/j)⌋₊ < ⌊B*(P/i)⌋₊ := by
    obtain ⟨h1,h2⟩ := (mem_dyadic hP.le).1 (hs hi)
    obtain ⟨h3,h4⟩ := (mem_dyadic hP.le).1 (hs hj)
    have hi0 : 0 < (i:ℝ) := hP.trans_le h1
    have hj0 : 0 < (j:ℝ) := hP.trans_le h3
    have hh : (i:ℝ) + m ≤ j := by exact_mod_cast hm i hi j hj hij
    have hspan : 1+B*(P/j) ≤ B*(P/i) := by
      field_simp
      nlinarith only [mul_le_mul h2 h4 hj0.le (by linarith),
        mul_le_mul_of_nonneg_left hL hP.le, mul_nonneg (mul_nonneg hB.le hP.le) (sub_nonneg.mpr hh)]
    apply Nat.succ_le_iff.mp
    apply Nat.le_floor (by push_cast; linarith [Nat.floor_le (show 0 ≤ B*(P/j) by positivity)])
  intro i hi j hj e'
  rcases lt_trichotomy i j with h | h | h
  · exact ((sep i j hi hj h).ne e'.symm).elim
  · exact h
  · exact ((sep j i hj hi h).ne e').elim

lemma recip_Icc (hP : 0 < P) {p : ℕ} (hp : p ∈ dyadic P) : P/(p:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have h := ((mem_dyadic hP.le).1 hp).1
  exact ⟨by positivity, (div_le_one (hP.trans_le h)).2 h⟩

lemma card_spaced_dyadic (hP : 0 < P) (hs : s ⊆ dyadic P) (hm : Spaced s m)
    (hm0 : 0 < m) (hmP : (m : ℝ) ≤ P) : (s.card : ℝ) ≤ 9*(P/m) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  let G := 8*(P/m)
  have hG : 0 < G := by dsimp [G]; positivity
  have hGm : 4*P ≤ G*m := by dsimp [G]; field_simp; nlinarith
  have hi := round_recip_inj hP hs hm hG hGm
  have hcard := card_le_card_of_injOn _ (t:=range (⌊G⌋₊+1)) (fun i hi' ↦
    mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (mul_le_of_le_one_right hG.le (recip_Icc hP (hs hi')).2)))) hi
  rw [card_range] at hcard
  have hcard' : (s.card:ℝ) ≤ ⌊G⌋₊+1 := by exact_mod_cast hcard
  have hx : 1 ≤ P/m := (one_le_div hm').2 hmP
  linarith [Nat.floor_le hG.le]

end Spacing

/-- A complete bound on two dyadic subsets spaced by `m`, in the range needed for
rationally aligned markers. Endpoint scales may be real, and masks are arbitrary. -/
theorem bilinear_real_pos {s t : Finset ℕ} {P Q f : ℝ} {m : ℕ} (hm : 0 < m)
    (hf : 1 ≤ f) (hP' : f ≤ P/m) (hQ' : f ≤ Q/m)
    (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q) (hsp : Spaced s m) (htp : Spaced t m) :
    BilinearBound s t (fun p q ↦ e (f * (P/p) * (Q/q)))
      (81*(P/m)*(Q/m)*(1/Real.sqrt f + f/(P/m) + f/(Q/m))) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : 0 < f := by linarith
  let A := P/m; let C := Q/m
  have H : f ≤ A := hP'; have J : f ≤ C := hQ'
  have hA : 0 < A := hpos.trans_le H; have hC : 0 < C := hpos.trans_le J
  have hmp : (m:ℝ) ≤ P := (one_le_div hm').1 (hf.trans hP')
  have hmq : (m:ℝ) ≤ Q := (one_le_div hm').1 (hf.trans hQ')
  have hp : 0 < P := hm'.trans_le hmp; have hq : 0 < Q := hm'.trans_le hmq
  have aid : A*m=P := div_mul_cancel₀ _ hm'.ne'; have cid : C*m=Q := div_mul_cancel₀ _ hm'.ne'
  let n := ⌈64*A*C/f⌉₊
  have low : 64*A*C/f ≤ n := Nat.le_ceil _
  have hinf : 1 ≤ A*C/f := by
    apply (le_div_iff₀ hpos).2; nlinarith [mul_nonneg (sub_nonneg.mpr (hf.trans H)) hC.le]
  have upp : (n:ℝ) ≤ 65*A*C/f := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 64*A*C/f by positivity)
    dsimp [n]; calc _ ≤ _ := h.le
                    _ ≤ 64*A*C/f + A*C/f := add_le_add_right hinf _
                    _ = _ := by ring
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) low
  have : NeZero n := ⟨by exact_mod_cast hn.ne'⟩
  have hnf : 64*A*C ≤ n * f := (div_le_iff₀ hpos).1 low
  have hB : 0 < 8*A := by positivity
  have hD : 8*C ≤ (n:ℝ)*f/(8*A) := (le_div_iff₀ hB).2 (by linarith)
  have hxlt : 8*A < n := by apply (lt_div_iff₀ hpos).2 ?_ |>.trans_le low; nlinarith [mul_nonneg hA.le (sub_nonneg.mpr J), mul_pos hA hC]
  have hfy : f < 8*A := by linarith
  have hi := round_recip_inj hp hs hsp hB (by nlinarith only [aid, hp] : 4*P ≤ 8*A*m)
  have hj := round_recip_inj hq ht htp (lt_of_lt_of_le (by positivity) hD)
            (by nlinarith only [cid,hq,mul_le_mul_of_nonneg_right hD hm'.le] : 4*Q ≤ (n:ℝ)*f/(8*A)*m)
  have hsC := card_spaced_dyadic hp hs hsp hm hmp
  have htC := card_spaced_dyadic hq ht htp hm hmq
  change (s.card : ℝ) ≤ 9*A at hsC; change (t.card : ℝ) ≤ 9*C at htC
  apply (rounded (n:=n) (fun p ↦ P/p) (fun q ↦ Q/q) hB hpos
    (fun _ h ↦ recip_Icc hp (hs h)) (fun _ h ↦ recip_Icc hq (ht h)) hxlt hfy hi hj).mono
  change _ ≤ 81*A*C*(1/Real.sqrt f + f/A + f/C)
  have hcprod : (s.card:ℝ)*t.card ≤ (9*A)*(9*C) := mul_le_mul hsC htC (by positivity) (by positivity)
  have hroot : Real.sqrt (n*s.card*(t.card:ℝ)) ≤ 81*A*C/Real.sqrt f := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hpos.le]
    calc _ = (n:ℝ)*((s.card:ℝ)*t.card) := by ring
      _ ≤ (65*A*C/f)*((9*A)*(9*C)) := mul_le_mul upp hcprod (by positivity) (by positivity)
      _ ≤ _ := by apply (le_div_iff₀ hpos).2; field_simp; nlinarith [sq_nonneg (A*C), mul_nonneg (sq_nonneg (A*C)) hpos.le]
  have hrnd : 8*A/(n:ℝ) ≤ f/(8*C) := (div_le_div_iff₀ hn (by positivity)).2 (by linarith)
  have hπ : 2*Real.pi ≤ (8:ℝ) := by linarith [Real.pi_lt_four]
  calc _ ≤ 81*A*C/Real.sqrt f + (9*A)*(9*C)*(8*(f/(8*A)+ f/(8*C))) := by gcongr
    _ = _ := by ring


/-- Either sign in the exponential. -/
theorem bilinear_real {s t : Finset ℕ} {P Q f : ℝ} {m : ℕ} (hm : 0 < m)
    (hf : 1 ≤ |f|) (hP' : |f| ≤ P/m) (hQ' : |f| ≤ Q/m)
    (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q) (hsp : Spaced s m) (htp : Spaced t m) :
    BilinearBound s t (fun p q ↦ e (f * (P/p) * (Q/q)))
      (81*(P/m)*(Q/m)*(1/Real.sqrt |f| + |f|/(P/m) + |f|/(Q/m))) := by
  have h := bilinear_real_pos hm hf hP' hQ' hs ht hsp htp
  rcases le_total 0 f with hpos|hneg
  · simpa only [abs_of_nonneg hpos] using h
  · rw [abs_of_nonpos hneg] at h ⊢
    have hn := conj_bound h
    simpa only [neg_mul, e_neg, starRingEnd_self_apply] using hn

lemma BilinearBound_classes {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {B : ℝ} {m : ℕ} [NeZero m]
    (W : ZMod m → ZMod m → ℂ) (hW : ∀ a b, ‖W a b‖ ≤ 1)
    (h : ∀ a b : ZMod m, BilinearBound (s.filter (fun p ↦ (p : ZMod m) = a))
      (t.filter (fun q ↦ (q : ZMod m) = b)) K B) :
    BilinearBound s t (fun p q ↦ W p q * K p q) ((m:ℝ)^2 * B) := by
  classical
  intro α β hα hβ
  let s' (a : ZMod m) : Finset ℕ := s.filter fun (p:ℕ) ↦ (p : ZMod m)=a
  let t' (b : ZMod m) : Finset ℕ := t.filter fun (q:ℕ) ↦ (q : ZMod m)=b
  have hh (a b : ZMod m) : ‖∑ p ∈ s' a, ∑ q ∈ t' b, α p * β q * (W p q * K p q)‖ ≤ B := by
    have H := h a b α β (fun p hp ↦ hα p (mem_filter.mp hp).1) (fun q hq ↦ hβ q (mem_filter.mp hq).1)
    calc _ = ‖W a b * ∑ p ∈ s' a, ∑ q ∈ t' b, α p * β q * K p q‖ := by
          congr 1; simp only [mul_sum]; exact sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ by
            rw [show W p q = W a b by rw [(mem_filter.mp hp).2,(mem_filter.mp hq).2]]; ring
      _ ≤ _ := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hW _ _)).trans H
  let v (p q : ℕ) := α p * β q * (W p q * K p q)
  have inn (p : ℕ) : ∑ q ∈ t, v p q = ∑ b, ∑ q ∈ t' b, v p q := (t.sum_fiberwise (fun q ↦ (q:ZMod m)) _).symm
  change ‖∑ p ∈ s, ∑ q ∈ t, v p q‖ ≤ _
  rw [show (∑ p ∈ s, ∑ q ∈ t, v p q) = ∑ a, ∑ b, ∑ p ∈ s' a, ∑ q ∈ t' b, v p q from by
    conv_rhs => enter [2,a]; rw [sum_comm]
    simp_rw [← inn]; exact (s.sum_fiberwise (fun p ↦ (p:ZMod m)) _).symm]
  calc _ ≤ _ := norm_sum_le ..
    _ ≤ ∑ _a : ZMod m, ∑ _b : ZMod m, B := sum_le_sum fun a _ ↦ (norm_sum_le ..).trans (sum_le_sum fun b _ ↦ hh a b)
    _ = _ := by simp [ZMod.card]; ring

/-- Form in which the real phase is pooled over an *arbitrary* bounded matrix on the
residue classes modulo `m` (in particular a modular Kloosterman phase). -/
theorem pooled_real {s t : Finset ℕ} {P Q f : ℝ} {m : ℕ} [NeZero m]
    (hf : 1 ≤ |f|) (hP' : |f| ≤ P/m) (hQ' : |f| ≤ Q/m)
    (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (W : ZMod m → ZMod m → ℂ) (hW : ∀ a b, ‖W a b‖ ≤ 1) :
    BilinearBound s t (fun p q ↦ W p q * e (f * (P/p) * (Q/q)))
      (81*P*Q*(1/Real.sqrt |f| + |f|/(P/m) + |f|/(Q/m))) := by
  have sp (r : Finset ℕ) (a : ZMod m) : Spaced (r.filter fun p ↦ (p:ZMod m)=a) m := by
    apply spaced_of_modEq
    intro i hi j hj
    exact ZMod.natCast_eq_natCast_iff _ _ _ |>.mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have H := BilinearBound_classes W hW (fun a b ↦ bilinear_real (NeZero.pos m) hf hP' hQ'
    (filter_subset _ _ |>.trans hs) (filter_subset _ _ |>.trans ht) (sp s a) (sp t b))
  convert! H using 1
  have hn : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp

/-- Clean `1/sqrt |f|` version. The residue modulus can grow with the dyadic scales. -/
theorem pooled_real_sqrt {s t : Finset ℕ} {P Q f : ℝ} {m : ℕ} [NeZero m]
    (hf : 1 ≤ |f|) (hP' : |f|^2 ≤ P/m) (hQ' : |f|^2 ≤ Q/m)
    (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (W : ZMod m → ZMod m → ℂ) (hW : ∀ a b, ‖W a b‖ ≤ 1) :
    BilinearBound s t (fun p q ↦ W p q * e (f * (P/p) * (Q/q))) (243*P*Q/Real.sqrt |f|) := by
  have hpos : 0 < |f| := zero_lt_one.trans_le hf
  have hf2 : |f| ≤ |f|^2 := by nlinarith [mul_nonneg (abs_nonneg f) (sub_nonneg.mpr hf)]
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hp : 0 < P := zero_mul (m:ℝ) ▸ (lt_div_iff₀ hm').1 (hpos.trans_le (hf2.trans hP'))
  have hq : 0 < Q := zero_mul (m:ℝ) ▸ (lt_div_iff₀ hm').1 (hpos.trans_le (hf2.trans hQ'))
  apply (pooled_real hf (hf2.trans hP') (hf2.trans hQ') hs ht W hW).mono
  have hr : 0 < Real.sqrt |f| := Real.sqrt_pos_of_pos hpos
  have hrt : Real.sqrt |f| ≤ |f| := by apply Real.sqrt_le_iff.mpr; exact ⟨hpos.le, hf2⟩
  have hh (D:ℝ) (hD : |f|^2 ≤ D) : |f|/D ≤ 1/Real.sqrt |f| := by
    apply (div_le_div_iff₀ (hpos.trans_le (hf2.trans hD)) hr).2
    nlinarith [mul_le_mul_of_nonneg_left hrt hpos.le]
  calc _ ≤ 81*P*Q*(1/Real.sqrt |f| + 1/Real.sqrt |f| + 1/Real.sqrt |f|) := by
              exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right (hh _ hP') _) (hh _ hQ')) (by positivity)
    _ = _ := by ring


/-- The actual product of a modular factor, `e(g/(p*q))`, and the smooth Poisson
factor on a dyadic box. This convenient specialization already includes arbitrary
subset restrictions and any separate 1-bounded masks on them. -/
theorem pooled_poisson {s t : Finset ℕ} {P Q g : ℝ} {m : ℕ} [NeZero m]
    (hP : 0 < P) (hQ : 0 < Q) (hf : 1 ≤ |g/(P*Q)|)
    (hSP : |g/(P*Q)|^2 ≤ P/m) (hSQ : |g/(P*Q)|^2 ≤ Q/m)
    (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (W : ZMod m → ZMod m → ℂ) (hW : ∀ a b, ‖W a b‖ ≤ 1)
    (ψ : SchwartzMap ℝ ℂ) {h : ℝ} (hh : h ≠ 0) (X d : ℝ) :
    BilinearBound s t (fun p q ↦ W p q * (Real.fourierChar (g/(p*q)) : ℂ) *
      ((X/(d*p*q)) • ψ (h*(X/(d*p*q)))))
      ((243*P*Q/Real.sqrt |g/(P*Q)|) * ((5/2)*amplitudeConstant ψ/|h|)) := by
  have H := (pooled_real_sqrt hf hSP hSQ hs ht W hW).poisson_real hP hQ hs ht ψ hh X d
  have ex (p q:ℕ) : g / (P*Q) * (P/(p:ℝ)) * (Q/(q:ℝ)) = g/((p:ℝ)*(q:ℝ)) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    field_simp [hP.ne', hQ.ne']
  simpa only [ex,e] using H

end RealRoundOne
