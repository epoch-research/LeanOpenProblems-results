import Submission.Proof.U23

/-! Exact mixed-square reduction for the one-sided structured Selberg extension: an
arbitrary pair of restricted integer supports, their common diagonal model, and the
clipped finite signed interval. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Masked23
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Erdos970.Harmonic23 (mass)
noncomputable section

private theorem mu_nat {n : ℕ} (hs : Squarefree n) :
    (μ n : ℝ) = (-1:ℝ)^n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hs,cardFactors_apply]
  have hc : n.primeFactors.card = n.primeFactorsList.length := List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).1 hs)
  rw [hc]; push_cast; rfl

private theorem Icc_dvd {n R : ℕ} (hn : n∈Icc 1 R) :
    (Icc 1 R).filter (· ∣ n) = n.divisors := by
  ext d
  have ⟨h1,hR⟩ := mem_Icc.1 hn
  exact ⟨fun h ↦ Nat.mem_divisors.2 ⟨(mem_filter.1 h).2,Nat.ne_of_gt h1⟩,fun h ↦
    let hd := (Nat.mem_divisors.1 h).1
    mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hd h1,(Nat.le_of_dvd h1 hd).trans hR⟩,hd⟩⟩

private theorem div_mu {r n : ℕ} (hr : 0<r) (hs : Squarefree n) :
    (∑ e∈n.divisors with r∣e, (μ e:ℝ)) = if r=n then (μ r:ℝ) else 0 := by
  by_cases hdiv : r∣n
  · obtain ⟨k,rfl⟩ := hdiv
    obtain ⟨hcop,hsr,hsk⟩ := Nat.squarefree_mul_iff.1 hs
    have hset : ((r*k).divisors.filter (r∣·)) = k.divisors.image (r*·) := by
      ext e; constructor
      · intro h
        obtain ⟨h,r',rfl⟩ := mem_filter.1 h
        exact mem_image.2 ⟨r',Nat.mem_divisors.2 ⟨(Nat.mul_dvd_mul_iff_left hr).1 ((Nat.mem_divisors.1 h).1),hsk.ne_zero⟩,rfl⟩
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.1 h
        exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨mul_dvd_mul_left _ (Nat.mem_divisors.1 hb).1,hs.ne_zero⟩,dvd_mul_right ..⟩
    have hm (b : ℕ) (hb : b∈k.divisors) : (μ (r*b):ℝ) = (μ r:ℝ)*(μ b:ℝ) := by
      rw [isMultiplicative_moebius.map_mul_of_coprime (hcop.of_dvd_right (Nat.dvd_of_mem_divisors hb))]; push_cast; rfl
    have hsum : (∑ b∈k.divisors, (μ b:ℝ)) = if k=1 then 1 else 0 := by
      rw [←Int.cast_sum, ←coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]; split_ifs <;> norm_num
    rw [hset,sum_image (mul_right_injective₀ hr.ne').injOn,sum_congr rfl hm,←mul_sum,hsum]
    by_cases h : k=1
    · simp [h]
    · rw [if_neg h, if_neg (by intro he; apply h; exact (Nat.mul_right_inj hr.ne').1 (he.symm.trans (Nat.mul_one r).symm)),mul_zero]
  · rw [if_neg (show r ≠ n from fun h ↦ hdiv (h ▸ dvd_refl _)),sum_eq_zero]
    rintro e he
    exact (hdiv ((mem_filter.1 he).2.trans (Nat.dvd_of_mem_divisors (mem_filter.1 he).1))).elim

/-- Upper-multiples transform of the exact restricted Selberg monomial coefficients.
This sharp identity holds for *all* `D`, not just divisor-closed supports. -/
theorem lambda_transform {D : Finset ℕ} {R r : ℕ} (hD : D⊆Icc 1 R) (hr : 0<r) :
    (∑ e∈Icc 1 R with r∣e, lambda D e / e) = if r∈D then (μ r:ℝ)*mass r else 0 := by
  have he (e : ℕ) (hm : e∈Icc 1 R) : lambda D e / e =
      ∑ n∈D, if e∣n then (μ e:ℝ)*mass n else 0 := by
    have h0 : (0:ℝ)<e := by exact_mod_cast (mem_Icc.1 hm).1
    rw [lambda,←sum_filter,←mul_sum]
    by_cases hs : Squarefree e
    · rw [mu_nat hs]; field_simp
    · have hzero : (∑ n∈D with e ∣ n,mass n) = 0 := by
        apply sum_eq_zero
        intro n hn; exact if_neg (fun h ↦ hs (Squarefree.squarefree_of_dvd (mem_filter.1 hn).2 h))
      rw [hzero,mul_zero,mul_zero,zero_div]
  rw [sum_congr rfl (fun e hm ↦ he _ (mem_filter.1 hm).1),sum_comm]
  have inner (n : ℕ) (hn : n∈D) :
      (∑ e∈(Icc 1 R).filter (r∣·), if e∣n then (μ e:ℝ)*mass n else 0) =
        if r=n then (μ r:ℝ)*mass r else 0 := by
    by_cases hs : Squarefree n
    · have hset : ((Icc 1 R).filter (r∣·)).filter (·∣n) = n.divisors.filter (r ∣ ·) := by
        rw [←Icc_dvd (hD hn)]; ext d; simp [and_right_comm]
      rw [←sum_filter,hset,←sum_mul,div_mu hr hs]; split_ifs with h <;> simp_all
    · have h0 : mass n=0 := if_neg hs
      simp only [h0,mul_zero,ite_self,sum_const_zero]; split_ifs with h
      · simp [h,h0]
      · rfl
  rw [sum_congr rfl inner, sum_ite_eq]


/-- Mixed independent-model bilinear form, in the unrestricted monomial basis. -/
def quad (D E : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ d∈Icc 1 R, ∑ e∈Icc 1 R, lambda D d * lambda E e / (Nat.lcm d e : ℝ)

/-- The model diagonal is just the mass of the common orthogonal indices. -/
theorem quad_eq {D E : Finset ℕ} {R : ℕ} (hD : D⊆Icc 1 R) (hE : E⊆Icc 1 R) :
    quad D E R = ∑ n∈D∩E, mass n := by
  let v (A : Finset ℕ) (r d : ℕ) := if r∣d then lambda A d / d else 0
  have pair (d) (hd : d∈Icc 1 R) (e) (he : e∈Icc 1 R) :
      lambda D d * lambda E e / (d.lcm e:ℝ) = ∑ r∈Icc 1 R, (r.totient:ℝ) * (v D r d * v E r e) := by
    have ⟨hd0,hdR⟩ := mem_Icc.1 hd
    have ⟨he0,heR⟩ := mem_Icc.1 he
    have hg : d.gcd e ∈ Icc 1 R := mem_Icc.2 ⟨Nat.gcd_pos_of_pos_left e hd0, (Nat.gcd_le_left _ hd0).trans hdR⟩
    have hsel (r : ℕ) : (r.totient:ℝ) * (v D r d * v E r e) =
        if r∣d.gcd e then (r.totient:ℝ) * ((lambda D d / d) * (lambda E e/e)) else 0 := by
      simp only [v,Nat.dvd_gcd_iff]; split_ifs <;> simp_all
    rw [sum_congr rfl (fun r _ ↦ hsel r),←sum_filter,Icc_dvd hg,←sum_mul,←Nat.cast_sum, Nat.sum_totient]
    have hid : (d.gcd e:ℝ) * (d.lcm e:ℝ) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    have hd' : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd0)
    have he' : (e:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt he0)
    have hl : (d.lcm e:ℝ)≠0 := by exact_mod_cast (Nat.lcm_pos hd0 he0).ne'
    field_simp; linear_combination -(lambda D d * lambda E e)*hid
  have hfirst (d) (hd : d∈Icc 1 R) : (∑ e∈Icc 1 R, lambda D d * lambda E e / (d.lcm e:ℝ)) =
      ∑ r∈Icc 1 R, ∑ e∈Icc 1 R, (r.totient:ℝ)*(v D r d*v E r e) := by rw [sum_congr rfl (pair d hd),sum_comm]
  have hdiag (A : Finset ℕ) (hA : A⊆Icc 1 R) (r : ℕ) (hr : r∈Icc 1 R) :
      (∑ d∈Icc 1 R, v A r d) = if r∈A then (μ r:ℝ)*mass r else 0 := by
    simp only [v,←sum_filter,lambda_transform hA (mem_Icc.1 hr).1]
  have hs (r) (hr : r∈Icc 1 R) : (∑ d∈Icc 1 R, ∑ e∈Icc 1 R, (r.totient:ℝ)*(v D r d*v E r e)) = if r∈D∩E then mass r else 0 := by
    simp only [←mul_sum, ←sum_mul]
    simp only [hdiag D hD r hr,hdiag E hE r hr,mem_inter]
    by_cases hd : r∈D <;> by_cases he : r∈E <;> simp [hd,he]
    by_cases hsf : Squarefree r
    · have hm : (μ r:ℝ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hsf
      have hφ : (r.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.2 (mem_Icc.1 hr).1).ne'
      rw [mass,if_pos hsf]; field_simp; nlinarith only [hm]
    · simp [mass,hsf]
  rw [quad,sum_congr rfl hfirst,sum_comm,sum_congr rfl hs,←sum_filter,filter_mem_eq_inter, inter_eq_right.2 ((inter_subset_left : D∩E⊆D).trans hD)]


/-- The m-th one-class congruence is taken with the common CRT translate `b`.
Any prescribed prime classes admit such a translate on a finite bank. -/
def stencil (D : Finset ℕ) (R : ℕ) (b x : ℤ) : ℝ :=
  ∑ d∈Icc 1 R, if Int.ModEq d x b then lambda D d else 0

def raw (a : ℤ) (H : ℕ) (drop b : ℤ) (D E : Finset ℕ) (S : Finset (ℕ×ℕ)) : ℝ :=
  ∑ v∈S, lambda D v.1 * lambda E v.2 * clippedErr a H drop (v.1.lcm v.2) b

def box (R : ℕ) := Icc 1 R ×ˢ Icc 1 R

def gain (D : Finset ℕ) := ∑ n∈D, mass n

/-- Exact clipped bilinear identity. On the diagonal the model mass is `gain D`; on
independent added supports the main term is identically zero. -/
theorem mixed_exact (a : ℤ) (H : ℕ) (drop b : ℤ) {D E : Finset ℕ} {R : ℕ}
    (hD : D⊆Icc 1 R) (hE : E⊆Icc 1 R) :
    (∑ x∈(Ico a (a+H)).erase drop, stencil D R b x * stencil E R b x) =
      H * gain (D∩E) + raw a H drop b D E (box R) := by
  let I := Ico a (a+H)
  let J := I.erase drop
  have hiff (e f : ℕ) (x : ℤ) : Int.ModEq (e.lcm f) x b ↔ Int.ModEq e x b ∧ Int.ModEq f x b := by
    simp only [Int.modEq_iff_dvd,Int.natCast_dvd,Nat.lcm_dvd_iff]
  have hx (x : ℤ) : stencil D R b x * stencil E R b x = ∑ d∈Icc 1 R, ∑ e∈Icc 1 R,
      if Int.ModEq (d.lcm e) x b then lambda D d * lambda E e else 0 := by
    unfold stencil; rw [sum_mul]; simp_rw [mul_sum]
    apply sum_congr rfl; intro d _; apply sum_congr rfl; intro e _
    simp only [hiff]; split_ifs <;> simp_all
  have sumId : (∑ x∈J, stencil D R b x * stencil E R b x) = ∑ d∈Icc 1 R, ∑ e∈Icc 1 R,
      (((J.filter (fun x ↦ Int.ModEq (d.lcm e) x b)).card):ℝ) * (lambda D d * lambda E e) := by
    simp_rw [hx]; rw [sum_comm]; apply sum_congr rfl; intro d _; rw [sum_comm]
    apply sum_congr rfl; intro e _; simp [sum_ite]
  change (∑ x∈J, _) = _
  rw [sumId,raw,box,sum_product,gain,←quad_eq hD hE,quad,mul_sum,←sum_add_distrib]
  apply sum_congr rfl; intro d _
  rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro e _
  simp only [clippedErr,J,I,filter_erase]; ring

private theorem zero_no_multiple (D : Finset ℕ) (e : ℕ) (h : ∀ n∈D, ¬e∣n) : lambda D e=0 := by
  rw [lambda,show D.filter (e∣·) = ∅ by ext n; simp only [mem_filter, notMem_empty, iff_false]; exact fun ⟨hn,hd⟩ ↦ h _ hn hd,sum_empty,mul_zero]

theorem stencil_stable {D : Finset ℕ} {B R : ℕ} (hD : D⊆Icc 1 B) (hBR : B≤R) (b x : ℤ) :
    stencil D B b x = stencil D R b x := by
  apply sum_subset (Icc_subset_Icc_right hBR)
  intro d hd hnot
  have hB : B<d := by simp_all [mem_Icc]
  have hz := zero_no_multiple D d (fun n hn hdvd ↦ (hB.not_ge ((Nat.le_of_dvd (mem_Icc.1 (hD hn)).1 hdvd).trans (mem_Icc.1 (hD hn)).2)))
  simp [hz]

theorem stencil_rough {D P : Finset ℕ} {R : ℕ} (h1 : 1≤R) (hD : D⊆Icc 1 R)
    (hp : ∀ n∈D, n.primeFactors ⊆ P) {b x : ℤ} (hrough : ∀ p∈P, ¬Int.ModEq p x b) :
    stencil D R b x = gain D := by
  rw [stencil,sum_eq_single_of_mem 1 (mem_Icc.2 ⟨le_rfl,h1⟩)]
  · simp [lambda, gain, Int.modEq_iff_dvd]
  · intro d _ hd1; split_ifs with hh
    · apply zero_no_multiple; intro n hn hd
      obtain ⟨p,hprime,hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hp' := hp _ hn (hprime.mem_primeFactors (hpd.trans hd) (Nat.ne_of_gt (mem_Icc.1 (hD hn)).1))
      exact hrough p hp' ((Int.ModEq.of_dvd (by exact_mod_cast hpd)) hh)
    · rfl

/-- An arbitrary finite bank of translated prime classes is represented by a common
integer translate; no bound on the size of this CRT representative is needed. -/
theorem crt_translate (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r : ℕ → ℤ) :
    ∃ b:ℤ, ∀ p∈P, Int.ModEq p b (r p) := by
  let s (p:ℕ) := (r p : ZMod p).val
  let k := Nat.chineseRemainderOfFinset s id P (fun p h ↦ (hp p h).ne_zero)
    (fun p h q h' hne ↦ (Nat.coprime_primes (hp p h) (hp q h')).2 hne)
  refine ⟨(k:ℕ), fun p h ↦ ?_⟩
  let : NeZero p := ⟨(hp p h).ne_zero⟩
  have hk : Int.ModEq p (k:ℕ) (s p) := Int.natCast_modEq_iff.2 (k.property p h)
  exact hk.trans ((ZMod.intCast_eq_intCast_iff _ _ p).1 (by simp [s]))


def largePairs (X R : ℕ) := box R \ smallPairs X R

def survivors (a : ℤ) (H : ℕ) (P : Finset ℕ) (r : ℕ → ℤ) :=
  ((Ico a (a+H)).filter (fun x ↦ ∀ p∈P, ¬Int.ModEq p x (r p))).card

private theorem raw_split {X R : ℕ} (hXR : X≤R) (a : ℤ) (H : ℕ) (drop b : ℤ) (D E : Finset ℕ) :
    raw a H drop b D E (box R) = raw a H drop b D E (largePairs X R) + raw a H drop b D E (smallPairs X R) := by
  have hs := Icc_subset_Icc_right (a:=1) hXR
  exact (sum_sdiff (union_subset (product_subset_product hs (Subset.rfl)) (product_subset_product (Subset.rfl) hs))).symm

/-- The exact one-sided host square with *only* the mixed and extension large/large
remainders left. The base `D` lies at the safe radius `B`, while `E` is any disjoint
extension through `R`. One integer anchor may be omitted in all remainders. `b` is a
CRT representative of the given phases, not necessarily the anchor. -/
theorem host_square_front : ∃ K > (0:ℝ), ∀ {D E P : Finset ℕ} {B X R H : ℕ},
    D⊆Icc 1 B → E⊆Icc 1 R → Disjoint D E → (∀ n∈D∪E, n.primeFactors ⊆ P) →
    1≤B → B≤R → 1≤X → X≤R → (B:ℝ)^2≤H → (R:ℝ)*X*(1+log ((R:ℝ)/X))≤H →
    ∀ (a drop b : ℤ) (r : ℕ → ℤ), (∀ p∈P, Int.ModEq p b (r p)) →
    ((survivors a H P r:ℝ)-1) * (gain D + gain E)^2 ≤ H * (gain D + gain E) + K*H +
      (2*raw a H drop b E D (largePairs X R) + raw a H drop b E E (largePairs X R)) := by
  obtain ⟨c,hc,he⟩ := interval_mixed_small
  refine ⟨4*c,by positivity,fun {D E P B X R H} hd he' hdis hp hB hBR hX hXR hsafe hbudget a drop b r hb ↦ ?_⟩
  have hDR := hd.trans (Icc_subset_Icc_right hBR)
  have hR := hBR.trans' hB
  let I := Ico a (a+H)
  let J := I.erase drop
  let A := I.filter (fun x ↦ ∀ p∈P, ¬Int.ModEq p x (r p))
  let wd := stencil D R b
  let we := stencil E R b
  let G := gain D+gain E
  have hcpt : (survivors a H P r:ℝ)-1 ≤ (A.erase drop).card := by
    change (A.card:ℝ)-1 ≤ (A.erase drop).card
    by_cases hh : drop∈A
    · have hcount : ((A.erase drop).card:ℝ)+1 = A.card := by exact_mod_cast card_erase_add_one hh
      linarith only [hcount]
    · rw [erase_eq_of_notMem hh]; linarith
  have hval (x : ℤ) (hx : x∈A.erase drop) : wd x + we x = G := by
    have hh := (mem_filter.1 (mem_erase.1 hx).2).2
    have hxb : ∀ p∈P, ¬Int.ModEq p x b := fun p h heq ↦ hh p h (heq.trans (hb p h))
    exact congrArg₂ (·+·) (stencil_rough hR hDR (fun n hm ↦ hp n (mem_union_left E hm)) hxb)
      (stencil_rough hR he' (fun n hm ↦ hp n (mem_union_right D hm)) hxb)
  have hsub : A.erase drop ⊆ J := erase_subset_erase _ (filter_subset _ _)
  have hrough : ((survivors a H P r:ℝ)-1) * G^2 ≤ ∑ x∈J,(wd x+we x)^2 := calc
    _ ≤ ((A.erase drop).card:ℝ)*G^2 := mul_le_mul_of_nonneg_right hcpt (sq_nonneg _)
    _ = ∑ x∈A.erase drop, (wd x+we x)^2 := by rw [←nsmul_eq_mul,←sum_const]; exact sum_congr rfl (fun x hx ↦ congrArg (·^2) (hval x hx).symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ sq_nonneg _)
  have hident : (∑ x∈J,(wd x+we x)^2) =
      (∑ x∈J,wd x*wd x) + (2*∑ x∈J,we x*wd x) + ∑ x∈J,we x*we x := by
    rw [mul_sum, ←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl; intro x _; ring
  have hbb : (∑ x∈J,wd x*wd x) = H*gain D + raw a H drop b D D (box B) := by
    dsimp only [wd]; simp_rw [←stencil_stable hd hBR]; rw [mixed_exact _ _ _ _ hd hd,inter_self]
  have hed : (∑ x∈J,we x*wd x) = raw a H drop b E D (box R) := by
    dsimp only [wd,we]; rw [mixed_exact _ _ _ _ he' hDR, disjoint_iff_inter_eq_empty.1 hdis.symm,gain,sum_empty,mul_zero,zero_add]
  have hee : (∑ x∈J,we x*we x) = H*gain E + raw a H drop b E E (box R) := by
    dsimp only [we]; rw [mixed_exact _ _ _ _ he' he',inter_self]
  have mb {D E : Finset ℕ} (hD : D⊆Icc 1 R) (hE : E⊆Icc 1 R) : raw a H drop b D E (smallPairs X R) ≤ c*H :=
    (abs_le.1 (he hD hE hX hXR hbudget a H drop (fun _ _ ↦ b) (Subset.rfl))).2
  have hbase := (abs_le.1 (he hd hd hB (le_refl B) (Y:=(H:ℝ)) (by simpa [div_self (show (B:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt hB)),pow_two] using hsafe) a H drop (fun _ _ ↦ b)
    (show box B ⊆ smallPairs B B from subset_union_left))).2
  change raw a H drop b D D (box B) ≤ c*H at hbase
  rw [hident,hbb,hed,hee,raw_split hXR _ _ _ _ E D,raw_split hXR _ _ _ _ E E] at hrough
  dsimp only [G] at hrough
  linarith only [hrough,hbase,mb he' hDR,mb he' he']


theorem largePairs_eq (X R : ℕ) : largePairs X R = Ioc X R ×ˢ Ioc X R := by
  ext p; simp only [largePairs,box,smallPairs,mem_sdiff, mem_union,mem_product,mem_Icc,mem_Ioc]; omega

/-- Canonical representatives may be chosen separately for each modulus in `raw`. -/
theorem clippedErr_congr (a : ℤ) (H : ℕ) (drop : ℤ) (q : ℕ) {b c : ℤ} (heq : Int.ModEq q b c) :
    clippedErr a H drop q b = clippedErr a H drop q c := by
  unfold clippedErr
  rw [show ((Ico a (a+H)).filter (fun x ↦ Int.ModEq q x b)) = (Ico a (a+H)).filter (fun x ↦ Int.ModEq q x c) by
    ext x; simp only [mem_filter]; exact and_congr_right' ⟨(·.trans heq),(·.trans heq.symm)⟩]

private theorem scalar_level {N G H c T : ℝ} (hN : (N-1)*G^2 ≤ H*G + c*H) (hc : 0≤c)
    (hT : 0<T) (hL : T+c+1≤G) (hH : T*(T+c+1)≤H) : N≤H/T := by
  let M := T+c+1
  have hM : 0<M := by dsimp only [M]; positivity
  have hG := hM.trans_le hL
  have hH0 := (mul_pos hT hM).trans_le hH
  have hn : N≤1+H/G+c*H/G^2 := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hG)).2 hN
    field_simp at hh ⊢; nlinarith only [hh]
  apply hn.trans
  have hmono : 1+H/G+c*H/G^2 ≤ 1+H/M+c*H/M^2 := by
    gcongr
  apply hmono.trans
  rw [le_div_iff₀ hT]; field_simp
  have h1 := mul_le_mul_of_nonneg_left hH hM.le
  have h2 : 0 ≤ c*H*(M-T) := mul_nonneg (mul_nonneg hc hH0.le) (by dsimp only [M]; linarith)
  dsimp only [M] at *; nlinarith only [h1,h2]

/-- A target logarithmic level `T` is achieved as soon as the added orthogonal mass
beats the absolute large/large remainder constant by one unit. In particular a fixed
`B log log H` gain can absorb any fixed price once `H` is sufficiently large. -/
theorem host_level : ∃ K > (0:ℝ), ∀ {D E P : Finset ℕ} {B X R H : ℕ},
    D⊆Icc 1 B → E⊆Icc 1 R → Disjoint D E → (∀ n∈D∪E, n.primeFactors ⊆ P) →
    1≤B → B≤R → 1≤X → X≤R → (B:ℝ)^2≤H → (R:ℝ)*X*(1+log ((R:ℝ)/X))≤H →
    ∀ (a drop b : ℤ) (r : ℕ → ℤ), (∀ p∈P, Int.ModEq p b (r p)) → ∀ A T : ℝ,
    0≤A → 0<T → T+K+A+1 ≤ gain D + gain E → T*(T+K+A+1) ≤ H →
    (2*raw a H drop b E D (largePairs X R) + raw a H drop b E E (largePairs X R) ≤ A*H) →
    (survivors a H P r:ℝ) ≤ H/T := by
  obtain ⟨K,hK,h⟩ := host_square_front
  refine ⟨K,hK, fun {D E P B X R H} hD hE hdis hP hB hBR hX hXR hsafe hbud a drop b r hb A T hA hT hL hH herr ↦ ?_⟩
  have he := h hD hE hdis hP hB hBR hX hXR hsafe hbud a drop b r hb
  exact scalar_level (c:=K+A) (G:=gain D+gain E) (by linarith only [he,herr]) (add_nonneg hK.le hA) hT (by linarith only [hL])
    (by linarith only [hH])

#print axioms lambda_transform
#print axioms mixed_exact
#print axioms host_square_front
#print axioms host_level
end
end Erdos970.Masked23
