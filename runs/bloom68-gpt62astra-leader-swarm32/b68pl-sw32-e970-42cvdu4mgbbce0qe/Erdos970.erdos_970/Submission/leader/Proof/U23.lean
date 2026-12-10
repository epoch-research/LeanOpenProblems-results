import Submission.Proof.A23

/-! Two-cutoff absolute Selberg coefficient estimates. The coefficients are computed at
level `R`, while only those indices `d≤X` with `X≤R` are charged. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Masked23
open Finset Real
open Erdos970.Harmonic23 (mass)
noncomputable section

private theorem mass_le_mass {V W : Finset ℕ} (hVW : V⊆W) (n : ℕ) :
    maskedMass W n ≤ maskedMass V n := by
  have hn : 0 ≤ mass n := by unfold mass; split_ifs <;> positivity
  unfold maskedMass
  by_cases h : ∃ p∈V,p∣n
  · have h' : ∃ p∈W,p∣n := by obtain ⟨p,hp,hd⟩:=h; exact ⟨p,hVW hp,hd⟩
    rw [if_pos h,if_pos h']
  · rw [if_neg h]
    split_ifs
    · exact hn
    · exact le_rfl

/-- A uniform difference bound; no price from masking or from individual endpoint
errors scales with the starting modulus. The endpoint masks on the two masses match. -/
theorem two_mass : ∃ K > (0:ℝ), ∀ (W : Finset ℕ) (X R d : ℕ), 0<d → d≤X → X≤R →
    (∑ m∈Icc 1 (R/d), maskedMass W m) ≤ (∑ m∈Icc 1 (X/d), maskedMass W m) + K + log ((R:ℝ)/X) := by
  obtain ⟨C,hC,h⟩ := expansion
  refine ⟨8*C,by positivity,fun W X R d hd hdX hXR ↦ ?_⟩
  have h0 (N : ℕ) (hN : d≤N) : |(∑ m∈Icc 1 (N/d),maskedMass ∅ m) - (log ((N:ℝ)/d)+constant)| ≤ 4*C := by
    have hy : 1 ≤ (N:ℝ)/d := (one_le_div (by exact_mod_cast hd)).2 (by exact_mod_cast hN)
    have he := h ∅ (by simp) ((N:ℝ)/d) (1/4) (lt_of_lt_of_le zero_lt_one hy) (by norm_num) le_rfl
    simp only [Nat.floor_div_natCast, Nat.floor_natCast,density, inflation, prod_empty, sum_empty,add_zero,one_mul,mul_one] at he
    refine he.trans ?_
    have hp := rpow_le_one_of_one_le_of_nonpos hy (show -(1/4:ℝ)≤0 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hp hC.le]
  have hs : Icc 1 (X/d) ⊆ Icc 1 (R/d) := Icc_subset_Icc_right (Nat.div_le_div_right hXR)
  have hd0 := sum_sdiff (f:=maskedMass ∅) hs
  have hdw := sum_sdiff (f:=maskedMass W) hs
  have hu := sum_le_sum (s:=(Icc 1 (R/d)) \ Icc 1 (X/d)) (fun m _ ↦ mass_le_mass (empty_subset W) m)
  have hx := (abs_le.1 (h0 X hdX)).1
  have hr := (abs_le.1 (h0 R (hdX.trans hXR))).2
  have hR : (0:ℝ)<R := by exact_mod_cast hd.trans_le (hdX.trans hXR)
  have hX : (0:ℝ)<X := by exact_mod_cast hd.trans_le hdX
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [log_div hX.ne' hd'.ne'] at hx
  rw [log_div hR.ne' hd'.ne'] at hr
  rw [log_div hR.ne' hX.ne']
  linarith only [hx,hr,hd0,hdw,hu]


private theorem pos_mass (n : ℕ) : 0 ≤ mass n := by unfold mass; split_ifs <;> positivity

private theorem absolute_base : ∃ K > (0:ℝ), ∀ (X : ℕ), 1≤X →
    (∑ d∈Icc 1 X, numerator ∅ X d) ≤ K*X ∧ first ∅ X ≤ K*X := by
  obtain ⟨a,ha,hea⟩ := cost_bound
  obtain ⟨b,hb,heb⟩ := first_est
  refine ⟨5*a+1+4*b,by positivity,fun X h1 ↦ ?_⟩
  have hX : (1:ℝ)≤X := by exact_mod_cast h1
  have hX' := zero_lt_one.trans_le hX
  have h := hea ∅ (by simp) X h1 (1/4) (by norm_num) le_rfl
  have g := (abs_le.1 (heb ∅ (by simp) X (1/4) hX' (by norm_num) le_rfl)).2
  have hp := rpow_le_self_of_one_le hX (show 1-1/4 ≤ (1:ℝ) by norm_num)
  simp only [density,inflation,prod_empty,one_mul,mul_one] at h g
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hp ha.le, mul_nonneg hb.le hX'.le]
  · nlinarith [mul_le_mul_of_nonneg_left hp hb.le, mul_nonneg ha.le hX'.le]

/-- Two-cutoff cost for the full majorant. -/
theorem truncated_cost : ∃ C > (0:ℝ), ∀ (X R : ℕ), 1≤X → X≤R →
    (∑ d∈Icc 1 X, numerator ∅ R d) ≤ C * X * (1+log ((R:ℝ)/X)) := by
  obtain ⟨a,ha,hea⟩ := two_mass
  obtain ⟨b,hb,heb⟩ := absolute_base
  refine ⟨b*(a+1),by positivity,fun X R hX hXR ↦ ?_⟩
  let L := log ((R:ℝ)/X)
  have hL : 0 ≤ L := log_nonneg ((one_le_div (by exact_mod_cast hX)).2 (by exact_mod_cast hXR))
  have hA (d : ℕ) (hd : d∈Icc 1 X) : numerator ∅ R d ≤
      numerator ∅ X d + (a+L)*((d:ℝ)*maskedMass ∅ d) := by
    obtain ⟨hd1,hdX⟩ := mem_Icc.1 hd
    have hh := hea (∅ ∪ d.primeFactors) X R d hd1 hdX hXR
    have hnn : 0 ≤ maskedMass ∅ d := by simpa [maskedMass] using pos_mass d
    simpa only [numerator, L, mul_add, mul_comm (a+_) _, add_mul, add_assoc, mul_comm (log _) _, mul_comm a _] using mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg d) hnn)
  have hh := sum_le_sum hA
  rw [sum_add_distrib,←mul_sum, show (∑ d∈Icc 1 X, (d:ℝ)*maskedMass ∅ d)=first ∅ X by simp [first]] at hh
  obtain ⟨hu,hv⟩ := heb X hX
  have h := mul_le_mul_of_nonneg_left hv (add_nonneg ha.le hL)
  have hx : 0 ≤ (X:ℝ) := Nat.cast_nonneg _
  change _ ≤ b*(a+1)*X*(1+L)
  nlinarith only [hh,hu,h,mul_nonneg (mul_nonneg (mul_nonneg hb.le ha.le) hx) hL]


private theorem mass_mul (d m : ℕ) : mass (m*d) = mass d * maskedMass d.primeFactors m := by
  by_cases hsd : Squarefree d
  · have hcov : (∃ p∈d.primeFactors, p∣m) ↔ ¬ m.Coprime d := by
      rw [Nat.Prime.not_coprime_iff_dvd]
      constructor
      · rintro ⟨p,hp,hm⟩; exact ⟨p,Nat.prime_of_mem_primeFactors hp,hm,Nat.dvd_of_mem_primeFactors hp⟩
      · rintro ⟨p,hp,hm,hd⟩; exact ⟨p,hp.mem_primeFactors hd hsd.ne_zero,hm⟩
    by_cases hcop : m.Coprime d
    · rw [maskedMass,if_neg (by rw [hcov]; exact not_not.mpr hcop)]
      by_cases hsm : Squarefree m
      · simp only [mass,if_pos (Nat.squarefree_mul_iff.2 ⟨hcop,hsm,hsd⟩),if_pos hsm,if_pos hsd,
          Nat.totient_mul hcop, Nat.cast_mul,mul_inv_rev]
      · simp only [mass,if_neg (mt (fun hs ↦ (Nat.squarefree_mul_iff.1 hs).2.1) hsm),if_neg hsm,mul_zero]
    · simp only [mass,maskedMass,if_pos (hcov.2 hcop),if_neg (mt (fun hs ↦ (Nat.squarefree_mul_iff.1 hs).1) hcop),mul_zero]
  · simp only [mass,if_neg hsd,zero_mul,if_neg (mt (fun hs ↦ (Nat.squarefree_mul_iff.1 hs).2.2) hsd)]

/-- Coefficient of the hit-monomial at squarefree index `e` in the sum of orthogonal
basis polynomials over the integer supports `D`. It vanishes on nonsquarefree `e`
(`mass n` already vanishes on nonsquarefree `n`). -/
def lambda (D : Finset ℕ) (e : ℕ) : ℝ :=
  (-1:ℝ)^e.primeFactors.card * e * ∑ n∈D with e∣n, mass n

/-- The opened cofactor sum, with the support restrictions of `D` exposed. -/
theorem lambda_cofactor {D : Finset ℕ} {R d : ℕ} (hD : D ⊆ Icc 1 R) (hd : 0<d) :
    lambda D d = (-1:ℝ)^d.primeFactors.card * ((d:ℝ)*mass d) *
      ∑ m∈Icc 1 (R/d) with m*d∈D, maskedMass d.primeFactors m := by
  have hset : (D.filter (d ∣ ·)) = ((Icc 1 (R/d)).filter (fun m ↦ m*d∈D)).image (·*d) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,hnd⟩ := mem_filter.1 h
      obtain ⟨hn1,hnR⟩ := mem_Icc.1 (hD hn)
      have he := Nat.div_mul_cancel hnd
      exact mem_image.2 ⟨n/d, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn1 hnd) hd, Nat.div_le_div_right hnR⟩,he.symm ▸ hn⟩,he⟩
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨(mem_filter.1 hm).2,dvd_mul_left d m⟩
  rw [lambda,hset,sum_image (mul_left_injective₀ (Nat.ne_of_gt hd)).injOn]
  simp_rw [mass_mul d,←mul_sum]; ring

private theorem pos_mask (W : Finset ℕ) (n : ℕ) : 0 ≤ maskedMass W n := by
  unfold maskedMass; split_ifs <;> first | exact le_rfl | exact pos_mass _

theorem lambda_le {D : Finset ℕ} {R d : ℕ} (hD : D⊆Icc 1 R) (hd : 0<d) :
    |lambda D d| ≤ numerator ∅ R d := by
  rw [lambda_cofactor hD hd, abs_mul, abs_mul, abs_pow]
  have hnon (s : Finset ℕ) : 0 ≤ ∑ m∈s, maskedMass d.primeFactors m := sum_nonneg (fun m _ ↦ pos_mask _ m)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (pos_mass d)
  simp only [abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hn,abs_of_nonneg (hnon _)]
  simp only [numerator,empty_union,show maskedMass ∅ d = mass d by simp [maskedMass]]
  apply mul_le_mul_of_nonneg_left _ hn
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun m _ _ ↦ pos_mask _ m

/-- A uniform absolute coefficient bound for any collection, including a highly sparse
or irregular collection, of orthogonal basis indices through `R`. -/
theorem lambda_truncated : ∃ C> (0:ℝ), ∀ {D : Finset ℕ} {X R : ℕ},
    D⊆Icc 1 R → 1≤X → X≤R →
    (∑ d∈Icc 1 X, |lambda D d|) ≤ C*X*(1+log ((R:ℝ)/X)) := by
  obtain ⟨C,hC,he⟩ := truncated_cost
  exact ⟨C,hC, fun hD hX hXR ↦ (sum_le_sum (fun d hd ↦ lambda_le hD (mem_Icc.1 hd).1)).trans (he _ _ hX hXR)⟩


/-- Ramanujan basis for arbitrary local hit variables (which need not be idempotent). -/
def orth (hit : ℕ → ℝ) (n : ℕ) : ℝ :=
  mass n * ∏ p∈n.primeFactors, (1-(p:ℝ)*hit p)

def mono (hit : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p∈d.primeFactors, hit p

private def idx (s : Finset ℕ) := ∏ p∈s,p

private theorem factors_id {n : ℕ} (hs : Squarefree n) :
    (n.primeFactors.powerset.image idx) = n.divisors := by
  ext d; constructor
  · intro hd
    obtain ⟨s,hsub,rfl⟩ := mem_image.1 hd
    apply Nat.mem_divisors.2 (⟨?_,hs.ne_zero⟩)
    rw [←Nat.prod_primeFactors_of_squarefree hs]
    exact prod_dvd_prod_of_subset _ _ id (mem_powerset.1 hsub)
  · intro hd
    have hdiv := (Nat.mem_divisors.1 hd).1
    exact mem_image.2 ⟨d.primeFactors, mem_powerset.2 (Nat.primeFactors_mono hdiv hs.ne_zero),Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hdiv)⟩

private theorem basis_expand {n R : ℕ} (hn : n∈Icc 1 R) (hit : ℕ → ℝ) :
    orth hit n = ∑ d∈Icc 1 R, if d∣n then (-1:ℝ)^d.primeFactors.card * d * mono hit d * mass n else 0 := by
  by_cases hs : Squarefree n
  · have hdiv : (Icc 1 R).filter (· ∣ n) = n.divisors := by
      ext d; simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      have ⟨h1,hR⟩ := mem_Icc.1 hn
      exact ⟨fun h ↦ ⟨h.2,hs.ne_zero⟩,fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,(Nat.le_of_dvd h1 h.1).trans hR⟩,h.1⟩⟩
    have fac (s) (h : s∈n.primeFactors.powerset) : (idx s).primeFactors=s :=
      Nat.primeFactors_prod (fun p hm ↦ Nat.prime_of_mem_primeFactors (mem_powerset.1 h hm))
    have hinj : Set.InjOn idx ↑(n.primeFactors.powerset) :=
      fun s hs t ht h ↦ (fac s hs).symm.trans ((congrArg Nat.primeFactors h).trans (fac t ht))
    rw [orth,←sum_filter,hdiv,←factors_id hs,sum_image hinj]
    simp_rw [sub_eq_add_neg,prod_one_add,mul_sum]
    refine sum_congr rfl (fun s hs' ↦ ?_)
    rw [mono,fac s hs',prod_neg,prod_mul_distrib,idx,Nat.cast_prod]
    ring
  · have he : mass n=0 := by simp [mass,hs]
    simp only [orth,he,zero_mul,mul_zero,ite_self,sum_const_zero]

/-- The coefficients are exactly those of the restricted orthogonal square's underlying
polynomial, with no support-completion assumption or loss to absolute values. -/
theorem polynomial_expand {D : Finset ℕ} {R : ℕ} (hD : D⊆Icc 1 R) (hit : ℕ → ℝ) :
    (∑ n∈D, orth hit n) = ∑ d∈Icc 1 R, lambda D d * mono hit d := by
  rw [sum_congr rfl (fun n hn ↦ basis_expand (hD hn) hit),sum_comm]
  apply sum_congr rfl; intro d _
  rw [←sum_filter,lambda,←mul_sum,mul_right_comm]


/-- Pairs in the square through `R` with a coordinate at most `X`. -/
def smallPairs (X R : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 X ×ˢ Icc 1 R) ∪ (Icc 1 R ×ˢ Icc 1 X)

/-- Arbitrary clipped CRT errors of absolute value at most two, on an arbitrary
subcollection of the mixed small-pair block, for TWO independently restricted squares.
In particular the error is `O(Y)` whenever `RX(1+log(R/X))≤Y`. -/
theorem mixed_small : ∃ K > (0:ℝ), ∀ {D E : Finset ℕ} {X R : ℕ}, D⊆Icc 1 R → E⊆Icc 1 R →
    1≤X → X≤R → ∀ {S : Finset (ℕ×ℕ)} (err : ℕ → ℕ → ℝ), S⊆smallPairs X R →
    (∀ v∈S, |err v.1 v.2|≤2) →
    |∑ v∈S, lambda D v.1 * lambda E v.2 * err v.1 v.2| ≤ K*(R*X*(1+log ((R:ℝ)/X))) := by
  obtain ⟨c,hc,hc'⟩ := lambda_truncated
  refine ⟨4*c^2,by positivity,fun {D E X R} hD hE hX hXR S err hS he ↦ ?_⟩
  have hR := hX.trans hXR
  let L := 1+log ((R:ℝ)/X)
  have hL : 0≤L := by have := log_nonneg ((one_le_div (by exact_mod_cast hX)).2 (by exact_mod_cast hXR) : 1≤(R:ℝ)/X); dsimp only [L]; linarith
  let w := fun v : ℕ×ℕ ↦ |lambda D v.1| * |lambda E v.2|
  have hw v : 0 ≤ w v := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrect (A B:Finset ℕ) : (∑ v∈A×ˢB, w v) = (∑ d∈A, |lambda D d|)*(∑ e∈B, |lambda E e|) := by
    rw [sum_product A B w]; simp only [w,←mul_sum,←sum_mul]
  have hbd {D : Finset ℕ} (hD : D⊆Icc 1 R) : (∑ d∈Icc 1 R, |lambda D d|) ≤ c*R := by
    have hR' : (R:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
    simpa only [div_self hR', log_one, add_zero,mul_one] using hc' hD hR le_rfl
  have h1 := mul_le_mul (hc' hD hX hXR) (hbd hE) (sum_nonneg (fun _ _ ↦ abs_nonneg _)) (mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg X)) hL)
  have h2 := mul_le_mul (hbd hD) (hc' hE hX hXR) (sum_nonneg (fun _ _ ↦ abs_nonneg _)) (mul_nonneg hc.le (Nat.cast_nonneg R))
  have htot : (∑ v∈S,w v) ≤ ∑ v∈smallPairs X R,w v := sum_le_sum_of_subset_of_nonneg hS (fun v _ _ ↦ hw v)
  have hall : (∑ v∈smallPairs X R,w v) ≤ (∑ v∈Icc 1 X ×ˢ Icc 1 R,w v) + ∑ v∈Icc 1 R ×ˢ Icc 1 X,w v :=
    (le_add_of_nonneg_right (sum_nonneg (s:=_∩_) (fun v _ ↦ hw v))).trans_eq sum_union_inter
  rw [hrect,hrect] at hall
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp v (hv : v∈S) : |lambda D v.1*lambda E v.2*err v.1 v.2| ≤ 2*w v := by
    simp only [abs_mul]; exact (mul_le_mul_of_nonneg_left (he v hv) (hw v)).trans_eq (mul_comm ..)
  apply (sum_le_sum hp).trans
  rw [←mul_sum]
  dsimp only [L] at *
  linarith only [h1,h2,htot,hall]


/-- The actual signed-interval CRT remainder at a single class after removing a possible
integer anchor. A `drop` outside the interval represents no deletion. -/
def clippedErr (a : ℤ) (H : ℕ) (drop : ℤ) (q : ℕ) (b : ℤ) : ℝ :=
  ((((Ico a (a+H)).filter (fun x ↦ Int.ModEq q x b)).erase drop).card:ℝ) - H/q

private theorem crt_one (a : ℤ) (H q : ℕ) (b : ℤ) (hq : 0<q) :
    |(((Ico a (a+H)).filter (fun x ↦ Int.ModEq q x b)).card:ℝ) - H/q| ≤ 1 := by
  suffices hr : |(((Ico a (a+H)).filter fun x ↦ Int.ModEq q x b).card:ℚ)-(H:ℚ)/q| ≤ 1 by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      (Rat.cast_le (K:=ℝ)).2 hr
  let A : ℚ := ((a:ℚ)-b)/q
  let B : ℚ := ((a:ℚ)+H-b)/q
  have h' : A ≤ B := by dsimp [A,B]; gcongr; simp
  have he := Int.Ico_filter_modEq_card a (a+H) (r:=(q:ℤ)) (by exact_mod_cast hq) b
  have he' : ((((Ico a (a+H)).filter (fun x ↦ Int.ModEq q x b)).card):ℤ) = ⌈B⌉-⌈A⌉ := by
    simp only [Int.cast_add,Int.cast_natCast] at he
    exact he.trans (max_eq_left (sub_nonneg.2 (Int.ceil_le_ceil h')))
  have he'' : ((((Ico a (a+H)).filter (fun x ↦ Int.ModEq q x b)).card):ℚ) = (⌈B⌉:ℚ)-(⌈A⌉:ℚ) := by exact_mod_cast he'
  have hi : B-A=(H:ℚ)/q := by dsimp [A,B]; ring
  rw [he'',←hi,abs_le]
  constructor <;> linarith [Int.le_ceil A,Int.le_ceil B,Int.ceil_lt_add_one A,Int.ceil_lt_add_one B]

theorem clipped_two (a : ℤ) (H : ℕ) (drop : ℤ) (q : ℕ) (b : ℤ) (hq : 0<q) :
    |clippedErr a H drop q b| ≤ 2 := by
  let J := (Ico a (a+H)).filter (fun x ↦ Int.ModEq q x b)
  have he : |(J.card:ℝ) - H/q| ≤ 1 := crt_one a H q b hq
  change |((J.erase drop).card:ℝ) - H/q| ≤ 2
  by_cases hd : drop ∈ J
  · rw [card_erase_of_mem hd, Nat.cast_sub (card_pos.2 ⟨_,hd⟩),Nat.cast_one,abs_le]
    have hh := abs_le.1 he
    constructor <;> linarith
  · rw [erase_eq_of_notMem hd]; exact he.trans (by norm_num)

/-- Direct clipped interval realization, with arbitrary joined residues for each pair.
The `R≤√Y·log^B Y, X≤√Y/log^B Y/(loglog Y)^3` budget is needed only through
`RX(1+log(R/X))≤Y`, so natural cutoffs and endpoint rounding can be chosen externally. -/
theorem interval_mixed_small : ∃ K > (0:ℝ), ∀ {D E : Finset ℕ} {X R : ℕ} {Y : ℝ}, D⊆Icc 1 R → E⊆Icc 1 R →
    1≤X → X≤R → (R:ℝ)*X*(1+log ((R:ℝ)/X))≤Y →
    ∀ {S : Finset (ℕ×ℕ)} (a : ℤ) (H : ℕ) (drop : ℤ) (b : ℕ → ℕ → ℤ), S⊆smallPairs X R →
    |∑ v∈S, lambda D v.1 * lambda E v.2 * clippedErr a H drop (v.1.lcm v.2) (b v.1 v.2)| ≤ K*Y := by
  obtain ⟨K,hK,he⟩ := mixed_small
  refine ⟨K,hK,fun {D E X R Y} hD hE hX hXR hY {S} a H drop b hS ↦ ?_⟩
  refine (he hD hE hX hXR (fun m e ↦ clippedErr a H drop (m.lcm e) (b m e)) hS (fun v hv ↦ ?_)).trans
    (mul_le_mul_of_nonneg_left hY hK.le)
  have hf : 0<v.1 ∧ 0<v.2 := by
    have := mem_union.1 (hS hv)
    rcases this with h|h <;> exact ⟨(mem_Icc.1 (mem_product.1 h).1).1,(mem_Icc.1 (mem_product.1 h).2).1⟩
  exact clipped_two _ _ _ _ _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hf.1.ne' hf.2.ne'))

#print axioms two_mass
#print axioms polynomial_expand
#print axioms lambda_cofactor
#print axioms lambda_truncated
#print axioms interval_mixed_small
end
end Erdos970.Masked23
