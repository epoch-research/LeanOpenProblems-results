import Submission.Proof.SelMass1
import Submission.Proof.Stencil1

/-! The exact Dirichlet coefficients of the unnormalised orthogonal Selberg kernel.
This includes the support and boundary weight needed before using dyadic frontier
bounds for signed mixed row remainders. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace KernelCoeff1
open Finset SelMass1
open scoped Classical

noncomputable def weight (P : Finset ℕ) (R : ℕ) (t : Finset ℕ) : ℝ :=
  (-1)^t.card * (prodIdx t:ℝ) * ∑ s ∈ support P R with t ⊆ s, vol P s

def moduli (P : Finset ℕ) (R : ℕ) : Finset ℕ := (support P R).image prodIdx

lemma vol_prod (P t : Finset ℕ) (ht : t ⊆ P) :
    vol P t = ∏ p ∈ t,((p:ℝ)-1)⁻¹ := by
  simp only [vol,b₀,prod_ite,prod_const_one,mul_one]
  rw [show P.filter (· ∈ t) = t by ext p; simp_all [Finset.subset_iff]]

lemma prodIdx_pos (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) : 0 < prodIdx t :=
  prod_pos fun p hp => (ht p hp).pos

lemma support_sub (P : Finset ℕ) (R : ℕ) {s t : Finset ℕ} (hs : s ∈ support P R)
    (ht : t ⊆ s) (hP : ∀ p ∈ P, Nat.Prime p) : t ∈ support P R := by
  rcases mem_filter.mp hs with ⟨hm,hR⟩
  have hsP := mem_powerset.mp hm
  exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hsP),
    (Nat.le_of_dvd (prodIdx_pos s fun p h => hP p (hsP h))
      (Finset.prod_dvd_prod_of_subset _ _ id ht)).trans hR⟩

private lemma test (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (g : ℕ → ℝ) (x : ℤ) :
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

private lemma local_expand (P s : Finset ℕ) (hs : s ⊆ P) (hP : ∀ p ∈ P, Nat.Prime p) (x : ℤ) :
    basis P s x = vol P s * ∑ t ∈ s.powerset,
      if (prodIdx t:ℤ) ∣ x then (-1)^t.card * (prodIdx t:ℝ) else 0 := by
  have ha : basis P s x = ∏ p ∈ P, (b₀ s p * (if p ∈ s then 1+(if (p:ℤ) ∣ x then -(p:ℝ) else 0) else 1)) := by
    unfold basis
    apply prod_congr rfl; intro p hp
    have h : (p:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (hP p hp).one_lt))
    by_cases hc : p ∈ s <;> by_cases hx : (p:ℤ) ∣ x <;> simp [b₁,b₀,hc,hx]
    field_simp [h]; ring
  rw [ha,prod_mul_distrib,prod_ite,prod_const_one,mul_one,show P.filter (· ∈ s) = s by ext p; simp_all [Finset.subset_iff]]
  congr 1
  rw [prod_one_add]
  apply sum_congr rfl; intro t ht
  have htP := (mem_powerset.mp ht).trans hs
  rw [test t (fun p hp => hP p (htP hp)) (fun p => -(p:ℝ)) x]
  simp [prodIdx,Finset.prod_neg]

theorem K_eq (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P,Nat.Prime p) (x : ℤ) :
    K P R x = ∑ d ∈ moduli P R, if (d:ℤ) ∣ x then weight P R d.primeFactors else 0 := by
  classical
  let S := support P R
  let coeff (t : Finset ℕ) : ℝ := if (prodIdx t:ℤ) ∣ x then (-1)^t.card * (prodIdx t:ℝ) else 0
  have hsum s (hs : s ∈ S) : (∑ t ∈ s.powerset,coeff t) = ∑ t ∈ S with t ⊆ s,coeff t := by
    congr 1; ext t
    simp only [mem_powerset,mem_filter]
    exact ⟨fun ht => ⟨support_sub P R hs ht hP,ht⟩,And.right⟩
  have hsP s (hs : s ∈ S) := mem_powerset.mp (mem_filter.mp hs).1
  have hpf s (hs : s ∈ S) : (prodIdx s).primeFactors = s := Nat.primeFactors_prod fun p hp => hP p (hsP s hs hp)
  unfold moduli
  rw [sum_image (by intro s hs t ht he; simpa only [hpf s hs,hpf t ht] using congrArg Nat.primeFactors he)]
  change (∑ s ∈ S,basis P s x) = ∑ s ∈ S,_
  calc
    _ = ∑ s ∈ S,∑ t ∈ S,if t ⊆ s then vol P s * coeff t else 0 := by
      apply sum_congr rfl; intro s hs
      rw [local_expand P s (hsP s hs) hP x,show (∑ t ∈ s.powerset,_) = ∑ t ∈ S with t ⊆ s,coeff t from hsum s hs,mul_sum,sum_filter]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro t ht
      rw [hpf t ht]; by_cases h : (prodIdx t:ℤ) ∣ x
      · simp only [h,if_true,coeff,weight,sum_filter,mul_sum,S]
        apply sum_congr rfl; intro s hs; by_cases h' : t ⊆ s <;> simp [h',mul_comm]
      · simp [h,coeff]

lemma factor_bound (P t : Finset ℕ) (W : ℕ) (ht : t ⊆ P) (hW : 0 < W)
    (hP : ∀ p ∈ P, W < p) :
    (prodIdx t:ℝ)*vol P t ≤ Real.exp (t.card/W:ℝ) := by
  rw [vol_prod P t ht,prodIdx,Nat.cast_prod,←prod_mul_distrib]
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  calc
    _ ≤ ∏ _p ∈ t, Real.exp ((W:ℝ)⁻¹) := by
      apply prod_le_prod
      · intro p hp
        have hh : (W:ℝ) + 1 ≤ p := by exact_mod_cast hP p (ht hp)
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))
      intro p hp
      have hh : (W:ℝ)+1 ≤ p := by exact_mod_cast hP p (ht hp)
      have hp' : 0 < (p:ℝ)-1 := by linarith
      have hi : ((p:ℝ)-1)⁻¹ ≤ (W:ℝ)⁻¹ := (inv_le_inv₀ hp' hW').mpr (by linarith)
      calc
        _ = 1+((p:ℝ)-1)⁻¹ := by field_simp [hp'.ne']; ring
        _ ≤ Real.exp ((W:ℝ)⁻¹) := (by linarith [Real.add_one_le_exp ((W:ℝ)⁻¹)])
    _ = _ := by rw [prod_const,←Real.exp_nat_mul]; congr 1

private lemma vol_nonneg (P t : Finset ℕ) (ht : t ⊆ P) (hP : ∀ p ∈ P,Nat.Prime p) :
    0 ≤ vol P t := by
  rw [vol_prod P t ht]
  apply prod_nonneg; intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (hP p (ht hp)).one_le
  positivity

/-- Removing compulsory primes from a support index gives a residual index in the
smaller kernel and preserves exact multiplicative volume. -/
lemma residual_weight (P t : Finset ℕ) (R : ℕ) (ht : t ∈ support P R)
    (hP : ∀ p ∈ P,Nat.Prime p) :
    |weight P R t| ≤ (prodIdx t:ℝ) * vol P t * G P (R/prodIdx t) := by
  classical
  let S := (support P R).filter fun s => t ⊆ s
  let T := support P (R/prodIdx t)
  have htP := mem_powerset.mp (mem_filter.mp ht).1
  have htp := prodIdx_pos t fun p hp => hP p (htP hp)
  have hv s (hs : s ∈ S) : vol P s = vol P t * vol P (s\t) := by
    have hsub := (mem_filter.mp hs).2
    have hsP := mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1
    rw [vol_prod P s hsP,vol_prod P t htP,vol_prod P _ ((sdiff_subset).trans hsP),mul_comm]
    exact (Finset.prod_sdiff hsub (f:=fun p:ℕ => ((p:ℝ)-1)⁻¹)).symm
  have hmap s (hs : s ∈ S) : s\t ∈ T := by
    have hsub := (mem_filter.mp hs).2
    obtain ⟨hm,hR⟩ := mem_filter.mp (mem_filter.mp hs).1
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hm)),?_⟩
    apply (Nat.le_div_iff_mul_le htp).mpr
    rwa [show prodIdx (s\t)*prodIdx t = prodIdx s from Finset.prod_sdiff hsub]
  have hsum : (∑ s ∈ S,vol P (s\t)) ≤ ∑ u ∈ T,vol P u := by
    calc
      _ = ∑ u ∈ S.image (·\t),vol P u := by
        rw [sum_image]; intro a ha b hb hab
        have hh := congrArg (· ∪ t) hab
        simpa only [sdiff_union_of_subset (mem_filter.mp ha).2,sdiff_union_of_subset (mem_filter.mp hb).2] using hh
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap)
        (fun u hu _ => vol_nonneg P u (mem_powerset.mp (mem_filter.mp hu).1) hP)
  have hn : 0 ≤ ∑ s ∈ S,vol P s := sum_nonneg fun s hs =>
    vol_nonneg P s (mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1) hP
  unfold weight
  change |(-1:ℝ)^t.card*(prodIdx t:ℝ)*∑ s ∈ S,vol P s| ≤ _
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (show (0:ℝ) ≤ prodIdx t by positivity),abs_of_nonneg hn,sum_congr rfl hv,←mul_sum,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (vol_nonneg P t htP hP))

lemma moduli_spec (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) {d : ℕ}
    (hd : d ∈ moduli P R) : 0 < d ∧ d ≤ R ∧ d.primeFactors ∈ support P R ∧ prodIdx d.primeFactors = d := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  have htP := mem_powerset.mp (mem_filter.mp hs).1
  have hp := fun p hp => hP p (htP hp)
  rw [show (prodIdx s).primeFactors = s from Nat.primeFactors_prod hp]
  exact ⟨prodIdx_pos s hp, (mem_filter.mp hs).2, hs, rfl⟩

lemma G_small (P : Finset ℕ) (r : ℕ) (hr : 0 < r) (hP : ∀ p ∈ P, Nat.Prime p)
    (htiny : ∀ p ∈ P, r < p) : G P r = 1 := by
  have h : support P r = {∅} := by
    ext s
    simp only [mem_singleton]
    constructor
    · intro hm
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hsP := mem_powerset.mp (mem_filter.mp hm).1
      have hps : p ≤ prodIdx s := Nat.le_of_dvd (prodIdx_pos s fun q hq => hP q (hsP hq))
        (Finset.dvd_prod_of_mem id hp)
      exact (htiny p (hsP hp)).not_ge (hps.trans (mem_filter.mp hm).2)
    · rintro rfl
      exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [prodIdx] using Nat.succ_le_of_lt hr⟩
  simp [G,h,vol,b₀]

lemma small_weight (P : Finset ℕ) (R W : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hW : 0 < W) (hrough : ∀ p ∈ P, W < p) {d : ℕ} (hd : d ∈ moduli P R)
    (hcut : R/d ≤ W) : |weight P R d.primeFactors| ≤ Real.exp (d.primeFactors.card/W:ℝ) := by
  obtain ⟨hp,hR,hm,h⟩ := moduli_spec P R hP hd
  have he := residual_weight P d.primeFactors R hm hP
  rw [h,G_small P _ (Nat.div_pos hR hp) hP (fun p hh => hcut.trans_lt (hrough p hh)),mul_one] at he
  refine he.trans ?_
  have he' := factor_bound P _ W (mem_powerset.mp (mem_filter.mp hm).1) hW hrough
  rwa [h] at he'

/-- The ideal lcm main term of these explicit coefficients is exactly `G`. -/
theorem model_eq (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P,Nat.Prime p) :
    Stencil1.model (moduli P R) (moduli P R) (fun d => weight P R d.primeFactors)
      (fun d => weight P R d.primeFactors) = G P R := by
  let D := moduli P R
  let lam (d : ℕ) := weight P R d.primeFactors
  let m := Stencil1.model D D lam lam
  change m = _
  have hid x : K P R x = Stencil1.stencil D lam x := K_eq P R hP x
  by_contra h
  have hp : 0 < |m - G P R| := abs_pos.mpr (sub_ne_zero.mpr h)
  let E := (∑ d ∈ D,|lam d|)^2 + ((R:ℝ)*Real.exp 2)^2
  obtain ⟨N,hN⟩ := exists_nat_gt (E/|m-G P R|)
  have hbad := (div_lt_iff₀ hp).mp hN
  let Z := ∑ x ∈ Ico (0:ℤ) (0+N), (K P R x)^2
  have he : |Z - N * m| ≤ (∑ d ∈ D,|lam d|)^2 := by
    dsimp only [Z]; simp_rw [hid]; exact Stencil1.square _ _ _ _ fun d hd => (moduli_spec P R hP hd).1
  have hg : |Z - N * G P R| ≤ ((R:ℝ)*Real.exp 2)^2 := K_square _ _ _ _ hP
  have hh : |(N:ℝ)*m - N*G P R| ≤ E := (abs_sub_le _ Z _).trans (add_le_add ((abs_sub_comm Z ((N:ℝ)*m)) ▸ he) hg)
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity)] at hh
  exact (not_lt_of_ge hh) hbad

/-- Masked Selberg inequality with the *exact signed* lcm remainder still visible.
An arbitrary subset `A` of shift positions may be selected before squaring. -/
theorem masked (A : Finset ℤ) (P : Finset ℕ) (R : ℕ) (M : ℝ) (hP : ∀ p ∈ P,Nat.Prime p) :
    ((A.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ)*(G P R)^2 ≤ M*G P R +
      ∑ v ∈ moduli P R ×ˢ moduli P R,
        weight P R v.1.primeFactors * weight P R v.2.primeFactors *
        (((A.filter (fun x => (Nat.lcm v.1 v.2:ℤ) ∣ x)).card:ℝ) - M/(Nat.lcm v.1 v.2:ℝ)) := by
  let D := moduli P R
  let w (d : ℕ) := weight P R d.primeFactors
  let N (d : ℕ) := ((A.filter (fun x => (d:ℤ) ∣ x)).card:ℝ)
  have hcap : ((A.filter (fun x => ∀ p ∈ P, ¬ (p:ℤ) ∣ x)).card:ℝ)*(G P R)^2 ≤ ∑ x ∈ A,(K P R x)^2 := by
    have hs (x : ℤ) (hx : ∀ p ∈ P, ¬ (p:ℤ) ∣ x) : K P R x = G P R := by
      unfold K G
      exact sum_congr rfl fun s _ => prod_congr rfl fun p hp => if_neg (hx p hp)
    simpa [sum_ite] using sum_le_sum (s:=A) (fun x _ =>
      show (if ∀ p ∈ P, ¬ (p:ℤ) ∣ x then (G P R)^2 else 0) ≤ (K P R x)^2 by
        split_ifs with h; exact (congrArg (·^2) (hs x h)).symm.le; exact sq_nonneg _)
  have hc (d e : ℕ) (x : ℤ) : (if (d:ℤ) ∣ x then w d else 0)*(if (e:ℤ) ∣ x then w e else 0) =
      (if (Nat.lcm d e:ℤ) ∣ x then w d*w e else 0) := by
    simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  have hex x : (K P R x)^2 = ∑ d ∈ D,∑ e ∈ D, if (Nat.lcm d e:ℤ) ∣ x then w d*w e else 0 := by
    rw [K_eq P R hP]
    change (∑ d ∈ D,if (d:ℤ) ∣ x then w d else 0)^2 = _
    rw [sq,sum_mul]; simp_rw [mul_sum,hc]
  refine hcap.trans_eq ?_
  rw [sum_congr rfl (fun x _ => hex x),sum_comm,←model_eq P R hP]
  change _ = M*Stencil1.model D D w w + ∑ v ∈ D ×ˢ D,w v.1*w v.2*(N (Nat.lcm v.1 v.2) - M/(Nat.lcm v.1 v.2:ℝ))
  rw [Stencil1.model,mul_sum,sum_product,←sum_add_distrib]
  apply sum_congr rfl; intro d hd
  rw [sum_comm,mul_sum,←sum_add_distrib]
  apply sum_congr rfl; intro e he
  simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,N]
  ring

#print axioms K_eq
#print axioms masked
#print axioms residual_weight
end KernelCoeff1
