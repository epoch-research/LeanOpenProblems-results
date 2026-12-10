import FormalConjecturesUtil

/-! Sharp support-mass estimate for the ordinary Selberg kernel.
The implied l1 mass of the unnormalised Selberg polynomial is at most `exp 2 * R`.
This is uniform in the set of sieving primes without Mertens or a PNT. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace SelMass1
open Finset
open scoped Classical

def prodIdx (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def support (P : Finset ℕ) (R : ℕ) : Finset (Finset ℕ) := P.powerset.filter fun s => prodIdx s ≤ R

lemma multiplicity_le (P : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (b : Finset ℕ) :
    ((support P R).filter fun s => b ⊆ s).card ≤ R / prodIdx b := by
  classical
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card_of_injOn prodIdx
  · intro s hs
    rcases mem_filter.mp hs with ⟨hm,hbs⟩
    rcases mem_filter.mp hm with ⟨hP,hR⟩
    have hsub := mem_powerset.mp hP
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,hR⟩,Finset.prod_dvd_prod_of_subset _ _ id hbs⟩
    exact Finset.prod_pos fun p hm => (hp p (hsub hm)).pos
  · intro s hs t ht he
    have hsub {t : Finset ℕ} (hh : t ∈ (support P R).filter fun s => b ⊆ s) : t ⊆ P :=
      mem_powerset.mp (mem_filter.mp (mem_filter.mp hh).1).1
    simpa only [prodIdx,Nat.primeFactors_prod fun p hm => hp p (hsub hs hm),
      Nat.primeFactors_prod fun p hm => hp p (hsub ht hm)] using congrArg Nat.primeFactors he

/-- A first-moment bound for multiplicative majorants on squarefree integers up to `R`. -/
lemma sum_prod_le (P : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∑ s ∈ support P R, ∏ p ∈ s, (1 + f p) ≤ (R:ℝ) * ∏ p ∈ P, (1 + f p / p) := by
  classical
  simp_rw [prod_one_add]
  have hs (s) (hm : s ∈ support P R) : s ⊆ P := mem_powerset.mp (mem_filter.mp hm).1
  have heq (s) (hm : s ∈ support P R) :
      (∑ t ∈ s.powerset, ∏ p ∈ t, f p) = ∑ t ∈ P.powerset, if t ⊆ s then ∏ p ∈ t, f p else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [mem_filter,mem_powerset]
    constructor
    · intro h; exact ⟨h.trans (hs s hm),h⟩
    · exact And.right
  rw [sum_congr rfl heq,sum_comm,mul_sum]
  apply sum_le_sum
  intro s hs'
  have hsP := mem_powerset.mp hs'
  have hn : (0:ℝ) < prodIdx s := by exact_mod_cast (Finset.prod_pos (fun p hps => (hp p (hsP hps)).pos))
  have hecard := multiplicity_le P R hp s
  have hc : (((support P R).filter fun t => s ⊆ t).card:ℝ) ≤ (R:ℝ) / prodIdx s := by
    apply (le_div_iff₀ hn).2
    exact_mod_cast (le_trans (Nat.mul_le_mul_right _ hecard) (Nat.div_mul_le_self R (prodIdx s)))
  simp only [sum_ite, sum_const_zero, add_zero,sum_const, nsmul_eq_mul]
  rw [Finset.prod_div_distrib]
  change _ ≤ _ * (_ / (∏ p ∈ s, (p:ℝ)))
  rw [← Nat.cast_prod]
  refine (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun p hpp => hf p (hsP hpp))).trans_eq ?_
  simp [prodIdx, div_mul_eq_mul_div, mul_div_assoc]

private lemma telescope (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ p) :
    ∑ p ∈ P, 2 / ((p:ℝ) - 1) / p ≤ 2 := by
  let M := P.sup id
  have sub : P ⊆ Ico 2 (M+1) := fun p hm => mem_Ico.mpr ⟨hp p hm,by simpa [M] using Nat.lt_succ_of_le (le_sup (f:=id) hm)⟩
  have hpos (p) (hm : p ∈ Ico 2 (M+1)) : 0 ≤ 2/((p:ℝ)-1)/p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hm).1
    exact div_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p hm _ => hpos p hm)).trans ?_
  have h (n : ℕ) : ∑ p ∈ Finset.Ico 2 (n+2), 2/((p:ℝ)-1)/p = 2 - 2/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+2 = (n+2)+1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      push_cast
      rw [show (n:ℝ)+2-1 = n+1 by ring, show (n:ℝ)+1+1 = n+2 by ring]
      field_simp [show (n:ℝ)+1 ≠ 0 by positivity, show (n:ℝ)+2 ≠ 0 by positivity]; ring
  by_cases hm : 1 ≤ M
  · have hv := h (M-1)
    rw [show M-1+2 = M+1 by omega] at hv
    rw [hv]; linarith [(show 0 ≤ 2/((↑(M-1 : ℕ):ℝ)+1) by positivity)]
  · simp [show M=0 by omega]

lemma local_mass_sum (P : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∑ s ∈ support P R, ∏ p ∈ s, ((p:ℝ) + 1) / ((p:ℝ) - 1) ≤ R * Real.exp 2 := by
  have hpos p (hm : p ∈ P) : (1:ℝ) < p := by exact_mod_cast (hp p hm).one_lt
  have hEq s (hm : s ∈ support P R) : ∏ p ∈ s, ((p:ℝ)+1)/((p:ℝ)-1) = ∏ p ∈ s,(1+2/((p:ℝ)-1)) := by
    apply prod_congr rfl
    intro p hm'
    have h := hpos p (mem_powerset.mp (mem_filter.mp hm).1 hm')
    field_simp [ne_of_gt (sub_pos.mpr h)]; ring
  rw [sum_congr rfl hEq]
  refine (sum_prod_le P R hp (fun p => 2/((p:ℝ)-1)) (fun p hm => by have := hpos p hm; positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ p ∈ P, Real.exp (2/((p:ℝ)-1)/p) := by
      apply prod_le_prod
      · intro p hm; have := hpos p hm; positivity
      · intro p hm; linarith [Real.add_one_le_exp (2/((p:ℝ)-1)/p)]
    _ ≤ _ := by rw [← Real.exp_sum, Real.exp_le_exp]; apply telescope _ fun p hm => (hp p hm).two_le


private theorem discrepancy (a : ℤ) (h : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card:ℝ) - (h:ℝ)/d| ≤ 1 := by
  suffices hr : |(((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card:ℚ) - (h:ℚ)/d| ≤ 1 by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).2 hr
  have he := Int.Ico_filter_dvd_card a (a+h) (r := (d:ℤ)) (by exact_mod_cast hd)
  let A : ℚ := a/(d:ℚ)
  let B : ℚ := ((a:ℚ) + h)/d
  have h' : A ≤ B := by dsimp [A,B]; gcongr; simp
  have h'' : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_le_ceil h'
  have he' : ((((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card) : ℤ) = ⌈B⌉ - ⌈A⌉ := by
    simp [A,B] at he ⊢
    exact he.trans (max_eq_left (sub_nonneg.mpr h''))
  have he'' : ((((Ico a (a+h)).filter fun x => (d:ℤ) ∣ x).card) : ℚ) = (⌈B⌉:ℚ) - (⌈A⌉:ℚ) := by exact_mod_cast he'
  have ht : B - A = (h:ℚ)/d := by simp [A,B,add_div]
  rw [he'', ← ht, abs_le]
  constructor <;> linarith [Int.le_ceil A, Int.le_ceil B, Int.ceil_lt_add_one A, Int.ceil_lt_add_one B]

noncomputable def eval (s : Finset ℕ) (f g : ℕ → ℝ) (x : ℤ) :=
  ∏ p ∈ s, (f p + (if (p:ℤ) ∣ x then g p else 0))

private lemma product_test (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (g : ℕ → ℝ) (x : ℤ) :
    (∏ p ∈ s, (if (p:ℤ) ∣ x then g p else 0)) =
       if (prodIdx s:ℤ) ∣ x then ∏ p ∈ s, g p else 0 := by
  classical
  have hd : (prodIdx s:ℤ) ∣ x ↔ ∀ p ∈ s, (p:ℤ) ∣ x := by
    simp only [Int.natCast_dvd]
    constructor
    · exact fun h p hh => (Finset.dvd_prod_of_mem id hh).trans h
    · exact fun h => Finset.prod_primes_dvd _ (fun p hp => (hs p hp).prime) h
  by_cases ht : (prodIdx s:ℤ) ∣ x
  · rw [if_pos ht]
    exact prod_congr rfl fun p hm => if_pos ((hd.mp ht) p hm)
  · rw [if_neg ht]; rw [hd] at ht; push Not at ht
    obtain ⟨p,hp,hh⟩ := ht
    exact prod_eq_zero hp (if_neg hh)

/-- Cubical quadrature: discrepancy from the Bernoulli 1/p model for an arbitrary
multiaffine product on the prime-divisor coordinates of a signed interval. -/
theorem eval_error (a : ℤ) (h : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (f g : ℕ → ℝ) :
    |(∑ x ∈ Ico a (a+h), eval s f g x) - h * (∏ p ∈ s, (f p + g p / p))| ≤
      ∏ p ∈ s,(|f p| + |g p|) := by
  classical
  have flip (x) : eval s f g x = ∏ p ∈ s, ((if (p:ℤ) ∣ x then g p else 0) + f p) := by
    simp only [eval,add_comm]
  simp_rw [flip, Finset.prod_add (fun (p:ℕ) => if (p:ℤ) ∣ _ then g p else 0) f s]
  rw [sum_comm]
  have conv := @Finset.prod_add ℕ ℝ _ _ (fun p => g p / p) f s
  have conv' := @Finset.prod_add ℕ ℝ _ _ (fun p => |g p|) (fun p => |f p|) s
  simp only [← add_comm (f _), ← add_comm (|f _|), Finset.prod_div_distrib] at conv conv'
  rw [conv,conv',mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro b hb
  have hsub := mem_powerset.mp hb
  simp_rw [product_test b (fun p hm => hs p (hsub hm)) g]
  let C : ℝ := ∏ p ∈ b,g p
  let B : ℝ := ∏ p ∈ s \ b, f p
  have hsum : (∑ x ∈ Ico a (a+h), ((if (prodIdx b:ℤ) ∣ x then C else 0)*B)) =
      (((Ico a (a+h)).filter fun x => (prodIdx b:ℤ) ∣ x).card : ℝ) * (C*B) := by
    simp [ite_mul,sum_ite]
  have hrew := discrepancy a h (d := prodIdx b) (prod_pos fun p hm => (hs p (hsub hm)).pos)
  have hmul : |((((Ico a (a+h)).filter fun x => (prodIdx b:ℤ) ∣ x).card:ℝ) * (C*B) - h*(C/(prodIdx b)*B))| ≤ |C| * |B| := by
    let v : ℝ := ((Ico a (a+h)).filter (fun x => (prodIdx b:ℤ) ∣ x)).card
    change |v*(C*B) - h*(C/prodIdx b*B)| ≤ _
    rw [show v*(C*B) - h*(C/prodIdx b*B) = (v - h/prodIdx b)*(C*B) by ring, abs_mul,abs_mul]
    exact mul_le_of_le_one_left (by positivity) hrew
  rw [←hsum] at hmul
  simpa only [C,B,prodIdx,Nat.cast_prod, abs_prod] using hmul

noncomputable def b₀ (s : Finset ℕ) (p : ℕ) : ℝ := if p ∈ s then ((p:ℝ)-1)⁻¹ else 1
noncomputable def b₁ (s : Finset ℕ) (p : ℕ) : ℝ := if p ∈ s then -1 else 1
noncomputable def basis (P s : Finset ℕ) (x : ℤ) : ℝ := ∏ p ∈ P,
  if (p:ℤ) ∣ x then b₁ s p else b₀ s p
noncomputable def vol (P s : Finset ℕ) : ℝ := ∏ p ∈ P,b₀ s p
noncomputable def G (P : Finset ℕ) (R : ℕ) : ℝ := ∑ s ∈ support P R, vol P s
noncomputable def K (P : Finset ℕ) (R : ℕ) (x : ℤ) : ℝ := ∑ s ∈ support P R, basis P s x
noncomputable def loccost (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p:ℝ)+1)/((p:ℝ)-1)

private lemma loccost_eq (s P : Finset ℕ) (hs : s ⊆ P) :
    loccost s = ∏ p ∈ P, (if p ∈ s then ((p:ℝ)+1)/((p:ℝ)-1) else 1) := by
  rw [prod_ite,prod_const_one,mul_one,show P.filter (· ∈ s) = s by ext x; simp_all [Finset.subset_iff]]
  rfl

lemma basis_cross (a : ℤ) (h : ℕ) (P s t : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : s ⊆ P) (ht : t ⊆ P) :
    |(∑ x ∈ Ico a (a+h),basis P s x * basis P t x) - h*(if s=t then vol P s else 0)| ≤
      loccost s * loccost t := by
  classical
  let f (p : ℕ) := b₀ s p * b₀ t p
  let g (p : ℕ) := b₁ s p * b₁ t p - f p
  have he (x : ℤ) : basis P s x * basis P t x = eval P f g x := by
    simp only [basis,←prod_mul_distrib,eval]
    apply prod_congr rfl
    intro p hm; by_cases hd : (p:ℤ) ∣ x <;> simp [hd,f,g]
  have hfact (p) (hm : p ∈ P) : (f p + g p / p) = (if (p ∈ s ↔ p ∈ t) then b₀ s p else 0) := by
    have hp' : 1 < (p:ℝ) := by exact_mod_cast (hp p hm).one_lt
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hpm : ((p:ℝ)-1) ≠ 0 := by linarith
    by_cases a : p ∈ s <;> by_cases b : p ∈ t <;> simp [a,b,f,g,b₀,b₁] <;> field_simp [hp0,hpm] <;> ring
  have hmain : ∏ p ∈ P,(f p + g p /p) = if s=t then vol P s else 0 := by
    rw [prod_congr rfl hfact]
    by_cases H : s=t
    · simp [H,vol]
    · rw [if_neg H]
      have : ∃ p ∈ P, ¬(p ∈ s ↔ p ∈ t) := by
        by_contra! h'
        exact H (by ext p; by_cases h0 : p ∈ P; exact h' p h0; exact ⟨fun hm => (h0 (hs hm)).elim,fun hm => (h0 (ht hm)).elim⟩)
      obtain ⟨p,hp',hh⟩ := this
      exact prod_eq_zero hp' (if_neg hh)
  simp_rw [he,←hmain]
  refine (eval_error a h P hp f g).trans ?_
  rw [loccost_eq s P hs,loccost_eq t P ht,←prod_mul_distrib]
  apply prod_le_prod
  · intro x _; positivity
  intro p hm
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p hm).two_le
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  have hI : 0 ≤ ((p:ℝ) - 1)⁻¹ := inv_nonneg.mpr hp1.le
  have hI' : ((p:ℝ)-1)⁻¹ ≤ 1 := (inv_le_one₀ hp1).mpr (by linarith)
  have hI2 : 0 ≤ 1 - ((p:ℝ)-1)⁻¹*((p:ℝ)-1)⁻¹ := sub_nonneg.mpr ((mul_le_mul hI' hI' hI (by norm_num)).trans_eq (by norm_num))
  have hA : (p:ℝ) + 1 ≥ (p:ℝ)-1 := by linarith
  have hB : 1 ≤ ((p:ℝ)+1)/((p:ℝ)-1) := (one_le_div hp1).mpr hA
  by_cases hps : p ∈ s <;> by_cases hpt : p ∈ t <;>
    simp only [f,g,b₀,b₁, hps,hpt, if_pos, if_false, mul_one, one_mul,neg_one_mul,neg_neg,sub_self,abs_zero, abs_one,add_zero,abs_mul,abs_of_nonneg hI,abs_of_nonneg hI2]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hB)]
  all_goals try rfl
  all_goals rw [abs_of_nonpos (by linarith : -1 - ((p:ℝ)-1)⁻¹ ≤ 0)]; field_simp [hp1.ne']; linarith

lemma K_square (a : ℤ) (h : ℕ) (P : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    |(∑ x ∈ Ico a (a+h),(K P R x)^2) - h*G P R| ≤ ((R:ℝ)*Real.exp 2)^2 := by
  classical
  have hsub (s) (hm : s ∈ support P R) := mem_powerset.mp (mem_filter.mp hm).1
  have heq : (∑ x ∈ Ico a (a+h),(K P R x)^2) = ∑ s ∈ support P R, ∑ t ∈ support P R,
      ∑ x ∈ Ico a (a+h),basis P s x * basis P t x := by
    simp only [K,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    rw [sum_comm]
    simp_rw [mul_comm (basis P s _)]
  have heq₂ : h*G P R = ∑ s ∈ support P R, ∑ t ∈ support P R, (h:ℝ)*(if s=t then vol P s else 0) := by
    simp [G,mul_ite,mul_sum]
  have hcomp : 0 ≤ ∑ s ∈ support P R,loccost s := by
    refine sum_nonneg fun s hs => prod_nonneg ?_
    intro p hm
    have h : (1:ℝ) < p := by exact_mod_cast (hp p (hsub s hs hm)).one_lt
    positivity
  rw [heq,heq₂,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (fun s _ => abs_sum_le_sum_abs ..)) ?_)
  calc
    _ ≤ ∑ s ∈ support P R,∑ t ∈ support P R,loccost s * loccost t :=
      sum_le_sum fun s hs => sum_le_sum fun t ht => basis_cross a h P s t hp (hsub s hs) (hsub t ht)
    _ = (∑ s ∈ support P R, loccost s)^2 := by simp [sq,mul_sum,sum_mul]; rw [sum_comm]
    _ ≤ _ := by gcongr; exact local_mass_sum P R hp

/-- Critical uniform square-sieve upper on a signed interval. If `R=√h` and `P`
contains all primes ≤R one has G≥log R. -/
theorem selberg_bound (a : ℤ) (h : ℕ) (P : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (((Ico a (a+h)).filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ) * (G P R)^2 ≤
      h * G P R + ((R:ℝ)*Real.exp 2)^2 := by
  classical
  have hx (x : ℤ) (hx : ∀ p ∈ P, ¬ (p:ℤ) ∣ x) : K P R x = G P R := by
    unfold K G
    exact sum_congr rfl fun s _ => prod_congr rfl fun p hp => if_neg (hx p hp)
  have hsum := sum_le_sum (s := Ico a (a+h)) (fun x _ => show (if ∀ p ∈ P, ¬ (p:ℤ) ∣ x then (G P R)^2 else 0) ≤ (K P R x)^2 by split_ifs with hh; simp [hx x hh]; positivity)
  simp [Finset.sum_ite] at hsum
  linarith [(abs_le.mp (K_square a h P R hp)).2]

lemma vol_factors (P : Finset ℕ) {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    vol P n.primeFactors = (n.totient:ℝ)⁻¹ := by
  unfold vol
  simp only [b₀,prod_ite,prod_const_one,mul_one]
  rw [show P.filter (· ∈ n.primeFactors) = n.primeFactors by ext x; simp_all [Finset.subset_iff],
    Finset.prod_inv_distrib, Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
    Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero),one_mul, Nat.cast_prod]
  congr 1
  apply prod_congr rfl; intro p hp; rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]

lemma G_ge (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P,Nat.Prime p) (hp : ∀ p ≤ R, Nat.Prime p → p ∈ P) :
    (∑ n ∈ Ioc 0 R with Squarefree n, (n.totient:ℝ)⁻¹) ≤ G P R := by
  let ds := (Ioc 0 R).filter Squarefree
  have hs (n) (hn : n ∈ ds) : n.primeFactors ⊆ P := by
    intro p hpd
    exact hp p ((Nat.le_of_dvd (mem_Ioc.mp (mem_filter.mp hn).1).1 (Nat.dvd_of_mem_primeFactors hpd)).trans
      (mem_Ioc.mp (mem_filter.mp hn).1).2) (Nat.prime_of_mem_primeFactors hpd)
  have hI : ds.image Nat.primeFactors ⊆ support P R := by
    intro s hh
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_powerset.mpr (hs n hn), by rw [prodIdx,Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2]; exact (mem_Ioc.mp (mem_filter.mp hn).1).2⟩
  calc
    _ = ∑ n ∈ ds,vol P n.primeFactors := sum_congr rfl (fun n hn => (vol_factors P (mem_filter.mp hn).2 (hs n hn)).symm)
    _ = ∑ s ∈ ds.image Nat.primeFactors,vol P s := by
      rw [sum_image]
      intro x hx y hy hxy
      simpa only [prodIdx,Nat.prod_primeFactors_of_squarefree (mem_filter.mp hx).2,Nat.prod_primeFactors_of_squarefree (mem_filter.mp hy).2] using congrArg prodIdx hxy
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hI
      intro s hm _; apply prod_nonneg; intro q hq
      by_cases hmem : q ∈ s
      · simp only [b₀,hmem,if_true]
        have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (hP q hq).one_le
        exact inv_nonneg.mpr (sub_nonneg.mpr hq1)
      · simp [b₀,hmem]

#print axioms selberg_bound
#print axioms G_ge
end SelMass1
