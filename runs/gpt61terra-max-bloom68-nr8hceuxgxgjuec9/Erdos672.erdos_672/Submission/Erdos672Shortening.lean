import Submission.ExploreAP
import Mathlib

/-!
# Valid shortening through a selected power subprogression

The theorems here are conditional transformations.  They do not assert that a
putative witness contains a power subprogression; arbitrary subsets from
zero-sum arguments do not automatically have this shape.
-/

set_option maxHeartbeats 0
open scoped BigOperators

namespace Erdos672Shortening

/-- If `l` divides the number of factors, dividing a common factor from each
term preserves the `l`th-power character of their product. -/
theorem power_after_common_factor_division (g m l F q : ℕ)
    (hg : 0 < g) (hl : 0 < l) (hdiv : l ∣ m)
    (hprod : g^m * F = q^l) : ∃ r : ℕ, F=r^l := by
  obtain ⟨a, ha⟩ := hdiv
  have hpow : g^m = (g^a)^l := by
    rw [ha, Nat.mul_comm, pow_mul]
  rw [hpow] at hprod
  have hfac : (g^a)^l ∣ q^l := ⟨F, hprod.symm⟩
  obtain ⟨r, hr⟩ := (Nat.pow_dvd_pow_iff hl.ne').mp hfac
  refine ⟨r, ?_⟩
  have hh : (g^a)^l * F = (g^a)^l * r^l := by
    rw [hprod, hr, mul_pow]
  exact Nat.mul_left_cancel (pow_pos (pow_pos hg a) l) hh

/-- Every positive AP whose power exponent divides its length can be made
primitive without losing the full-product power. -/
theorem normalize_multiple_length (m l n d q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hl : 0 < l) (hdiv : l ∣ m)
    (hprod : (∏ i ∈ Finset.range m, (n+i*d)) = q^l) :
    ∃ n' d' q', 0 < n' ∧ 0 < d' ∧ n'.Coprime d' ∧
      (∏ i ∈ Finset.range m, (n'+i*d')) = q'^l := by
  let g := n.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hnpos : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
  have hdpos : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hcop : (n/g).Coprime (d/g) := Nat.coprime_div_gcd_div_gcd hg
  have hn' : n = g*(n/g) := (Nat.mul_div_cancel' hgn).symm
  have hd' : d = g*(d/g) := (Nat.mul_div_cancel' hgd).symm
  have hfact : (∏ i ∈ Finset.range m, (n+i*d)) =
      g^m * ∏ i ∈ Finset.range m, ((n/g)+i*(d/g)) := by
    calc
      (∏ i ∈ Finset.range m, (n+i*d)) =
          ∏ i ∈ Finset.range m, g*((n/g)+i*(d/g)) := by
            apply Finset.prod_congr rfl
            intro i hi
            calc
              n+i*d = g*(n/g)+i*(g*(d/g)) := by
                rw [Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hgd]
              _ = g*((n/g)+i*(d/g)) := by ring
      _ = g^m * ∏ i ∈ Finset.range m, ((n/g)+i*(d/g)) := by
        simp [Finset.prod_mul_distrib]
  have heq : g^m * (∏ i ∈ Finset.range m, ((n/g)+i*(d/g))) = q^l :=
    hfact.symm.trans hprod
  obtain ⟨r,hr⟩ := power_after_common_factor_division g m l _ q hg hl hdiv heq
  exact ⟨n/g,d/g,r,hnpos,hdpos,hcop,hr⟩

/-- A selected arithmetic subprogression whose length is divisible by `l`
provides an actual primitive witness of that length if its product is an
`l`th power.  The final inequality keeps every selected index inside the
original length. -/
theorem primitive_power_from_index_subprogression
    (k m l n d a h q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) (hl : 0 < l)
    (hdiv : l ∣ m) (_hinside : a+(m-1)*h < k)
    (hprod : (∏ j ∈ Finset.range m, (n+(a+j*h)*d)) = q^l) :
    ∃ n' d' q', 0 < n' ∧ 0 < d' ∧ n'.Coprime d' ∧
      (∏ j ∈ Finset.range m, (n'+j*d')) = q'^l := by
  have hn0 : 0 < n+a*d := by omega
  have hd0 : 0 < h*d := Nat.mul_pos hh hd
  have hp : (∏ j ∈ Finset.range m, ((n+a*d)+j*(h*d))) = q^l := by
    convert hprod using 2 <;> ring
  exact normalize_multiple_length m l (n+a*d) (h*d) q hn0 hd0 hl hdiv hp

/-- The corresponding direct bridge to the actual specification.  This
uses the specification's type, not either of its admitted theorem values. -/
theorem selected_subprogression_refutes_case
    (k m l n d a h q : ℕ) (hn : 0 < n) (hd : 0 < d) (hh : 0 < h)
    (hl : 0 < l) (hdiv : l ∣ m) (hinside : a+(m-1)*h < k)
    (hprod : (∏ j ∈ Finset.range m, (n+(a+j*h)*d)) = q^l) :
    ¬ Erdos672.Erdos672With m l := by
  obtain ⟨n',d',q',hn',hd',hcop,hpow⟩ :=
    primitive_power_from_index_subprogression k m l n d a h q hn hd hh hl hdiv hinside hprod
  intro H
  exact ((ExploreAP.erdos_formula_iff m l).mp H) n' hn' d' hd' hcop.gcd_eq_one q' hpow

/-- Nondivisible length is different: normalizing this nonprimitive square
product destroys the square.  This is not an Erdős counterexample. -/
theorem normalization_cannot_be_unconditional :
    (30*60*90*120*150 : ℕ) = 54000^2 ∧ Nat.gcd 30 30 = 30 ∧
      (1*2*3*4*5 : ℕ) = 120 ∧ ¬ IsSquare (120 : ℕ) := by
  norm_num

/-- The primitive numerical witness used for minimal-length descent. -/
def HasWitness (k l : ℕ) : Prop :=
  ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.Coprime d ∧
    (∏ i ∈ Finset.range k, (n+i*d)) = q^l

/-- The unconditional exponent reduction is to a prime divisor of the
original exponent, not necessarily to 2 or 3. -/
theorem witness_reduces_to_prime_exponent {k l : ℕ}
    (hl : 1 < l) (hw : HasWitness k l) :
    ∃ p, p.Prime ∧ p ∣ l ∧ HasWitness k p := by
  obtain ⟨p,hp,hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  obtain ⟨a,ha⟩ := hpl
  obtain ⟨n,d,q,hn,hd,hcop,hprod⟩ := hw
  refine ⟨p,hp,⟨a,ha⟩,n,d,q^a,hn,hd,hcop,?_⟩
  rw [hprod,ha, Nat.mul_comm p a, pow_mul]

/-- The full conjecture is equivalent to its prime-exponent subfamily.
The specification's admitted proof declarations are not used. -/
theorem all_exponents_iff_prime_exponents :
    (∀ k ≥ 4, ∀ l > 1, Erdos672.Erdos672With k l) ↔
      ∀ k ≥ 4, ∀ p, p.Prime → Erdos672.Erdos672With k p := by
  constructor
  · intro H k hk p hp
    exact H k hk p hp.one_lt
  · intro H k hk l hl
    apply (ExploreAP.erdos_formula_iff k l).mpr
    intro n hn d hd hcop q hprod
    obtain ⟨p,hp,hpl,hw⟩ := witness_reduces_to_prime_exponent hl
      ⟨n,d,q,hn,hd,hcop,hprod⟩
    obtain ⟨n',d',q',hn',hd',hc',hp'⟩ := hw
    exact (ExploreAP.erdos_formula_iff k p).mp (H k hk p hp)
      n' hn' d' hd' hc'.gcd_eq_one q' hp'

#print axioms witness_reduces_to_prime_exponent
#print axioms all_exponents_iff_prime_exponents

/-- If a nonzero `l`th-power factor is removed from an `l`th-power product,
the other factor is an `l`th power as well. -/
theorem remaining_factor_power (l r B q : ℕ) (hl : 0 < l) (hr : 0 < r)
    (h : r^l*B=q^l) : ∃ z, B=z^l := by
  have hd : r^l ∣ q^l := ⟨B,h.symm⟩
  obtain ⟨z,hq⟩ := (Nat.pow_dvd_pow_iff hl.ne').mp hd
  refine ⟨z, ?_⟩
  have hh : r^l*B=r^l*z^l := by rw [h,hq,mul_pow]
  exact Nat.mul_left_cancel (pow_pos hr l) hh

/-- Exactly when an mth power is also an lth power. -/
theorem common_scale_power_iff {g m l : ℕ} (hl : 0 < l) :
    (∃ u, g^m=u^l) ↔ ∃ c, g=c^(l/(Nat.gcd m l)) := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨c,hg,_⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inr hl.ne') hu
    exact ⟨c,hg⟩
  · rintro ⟨c,hg⟩
    let t := Nat.gcd m l
    have htm : t ∣ m := Nat.gcd_dvd_left m l
    have htl : t ∣ l := Nat.gcd_dvd_right m l
    refine ⟨c^(m/t), ?_⟩
    rw [hg, ←pow_mul, ←pow_mul]
    congr 1
    calc
      (l/t)*m = (l/t)*(t*(m/t)) := by rw [Nat.mul_div_cancel' htm]
      _ = (m/t)*(t*(l/t)) := by ring
      _ = (m/t)*l := by rw [Nat.mul_div_cancel' htl]

/-- An lth-power total product survives removal of the common scale iff the
common scale is an (l/gcd(m,l))th power. -/
theorem normalized_factor_power_iff {g m l F q : ℕ}
    (hg : 0 < g) (hF : 0 < F) (hl : 0 < l) (hfull : g^m*F=q^l) :
    (∃ r, F=r^l) ↔ (∃ c, g=c^(l/(Nat.gcd m l))) := by
  rw [← common_scale_power_iff hl]
  constructor
  · rintro ⟨r,hr⟩
    have hrpos : 0 < r := by
      by_contra! hz
      have hr0 : r=0 := by omega
      simp [hr0,hl.ne'] at hr
      omega
    apply remaining_factor_power l r (g^m) q hl hrpos
    simpa [hr,Nat.mul_comm] using hfull
  · rintro ⟨u,hu⟩
    have hupos : 0 < u := by
      have hp : 0 < u^l := by rw [←hu]; exact pow_pos hg m
      by_contra! hz
      have hu0 : u=0 := by omega
      simp [hu0,hl.ne'] at hp
    apply remaining_factor_power l u F q hl hupos
    simpa [hu] using hfull

/-- For a positive AP of arbitrary length, the gcd-normalized product is an
lth power iff the gcd itself is an (l/gcd(m,l))th power. -/
theorem normalized_AP_product_iff (m l n d q : ℕ)
    (hn : 0 < n) (_hd : 0 < d) (hl : 0 < l)
    (hprod : (∏ i ∈ Finset.range m, (n+i*d))=q^l) :
    let g := Nat.gcd n d
    (∃ r, (∏ i ∈ Finset.range m, (n/g+i*(d/g)))=r^l) ↔
      ∃ c, g=c^(l/(Nat.gcd m l)) := by
  dsimp only
  let g := Nat.gcd n d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hnpos : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
  have hFpos : 0 < ∏ i ∈ Finset.range m, (n/g+i*(d/g)) := by
    apply Finset.prod_pos
    intro i hi
    omega
  have hfact : (∏ i ∈ Finset.range m, (n+i*d)) =
      g^m * ∏ i ∈ Finset.range m, ((n/g)+i*(d/g)) := by
    calc
      (∏ i ∈ Finset.range m, (n+i*d)) =
          ∏ i ∈ Finset.range m, g*((n/g)+i*(d/g)) := by
            apply Finset.prod_congr rfl
            intro i hi
            calc
              n+i*d = g*(n/g)+i*(g*(d/g)) := by
                rw [Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hgd]
              _ = g*((n/g)+i*(d/g)) := by ring
      _ = g^m * ∏ i ∈ Finset.range m, ((n/g)+i*(d/g)) := by
        simp [Finset.prod_mul_distrib]
  have hh := normalized_factor_power_iff hg hFpos hl (hfact.symm.trans hprod)
  exact hh

/-- If the exact gcd criterion holds, normalization yields a primitive
power-product AP, without any divisibility restriction on its length. -/
theorem normalize_if_gcd_is_reduced_power (m l n d q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hl : 0 < l)
    (hprod : (∏ i ∈ Finset.range m, (n+i*d))=q^l)
    (hscale : ∃ c, Nat.gcd n d=c^(l/(Nat.gcd m l))) :
    ∃ n' d' q', 0 < n' ∧ 0 < d' ∧ n'.Coprime d' ∧
      (∏ i ∈ Finset.range m, (n'+i*d'))=q'^l := by
  let g := Nat.gcd n d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hnpos : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
  have hdpos : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hcop : (n/g).Coprime (d/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨r,hr⟩ := (normalized_AP_product_iff m l n d q hn hd hl hprod).mpr hscale
  exact ⟨n/g,d/g,r,hnpos,hdpos,hcop,hr⟩

/-- Removing a perfect-power prefix preserves both the power and
primitivity of the remaining consecutive AP. -/
theorem delete_power_prefix (m s l n d q r : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d)
    (hfull : (∏ i ∈ Finset.range (m+s), (n+i*d))=q^l)
    (hprefix : (∏ i ∈ Finset.range m, (n+i*d))=r^l) : HasWitness s l := by
  have hrpow : 0 < r^l := by
    rw [← hprefix]
    apply Finset.prod_pos
    intro i hi
    omega
  have hr : 0 < r := by
    by_contra! h0
    have hzero : r=0 := by omega
    simp [hzero,hl.ne'] at hrpow
  have hsplit : r^l * (∏ j ∈ Finset.range s, (n+(m+j)*d))=q^l := by
    rw [← hprefix, ← Finset.prod_range_add]
    exact hfull
  obtain ⟨z,hz⟩ := remaining_factor_power l r _ q hl hr hsplit
  refine ⟨n+m*d,d,z,by omega,hd,?_,?_⟩
  · exact (Nat.coprime_add_mul_right_left n d m).mpr hcop
  · convert hz using 2 <;> ring

/-- Removing a perfect-power suffix preserves both the power and primitivity
of the initial consecutive AP. -/
theorem delete_power_suffix (m s l n d q r : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d)
    (hfull : (∏ i ∈ Finset.range (m+s), (n+i*d))=q^l)
    (hsuffix : (∏ j ∈ Finset.range s, (n+(m+j)*d))=r^l) : HasWitness m l := by
  have hrpow : 0 < r^l := by
    rw [← hsuffix]
    apply Finset.prod_pos
    intro i hi
    omega
  have hr : 0 < r := by
    by_contra! h0
    have hzero : r=0 := by omega
    simp [hzero,hl.ne'] at hrpow
  have hsplit : r^l * (∏ i ∈ Finset.range m, (n+i*d))=q^l := by
    rw [← hsuffix, Nat.mul_comm, ← Finset.prod_range_add]
    exact hfull
  obtain ⟨z,hz⟩ := remaining_factor_power l r _ q hl hr hsplit
  exact ⟨n,d,z,hn,hd,hcop,hz⟩

/-- In a minimum-length counterexample with `k ≥ 7`, neither side of any
proper cut has an `l`th-power product.  At least one side has length ≥ 4;
if it is the other side, the preceding deletion theorems are essential. -/
theorem minimal_witness_no_power_cut {k l n d q : ℕ}
    (hk : 7 ≤ k) (hl : 0 < l) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hfull : (∏ i ∈ Finset.range k, (n+i*d))=q^l)
    (hminimal : ∀ m, 4 ≤ m → m < k → ¬ HasWitness m l)
    (m : ℕ) (hm : 0 < m) (hmk : m < k) :
    (∀ r, (∏ i ∈ Finset.range m, (n+i*d)) ≠ r^l) ∧
    (∀ r, (∏ j ∈ Finset.range (k-m), (n+(m+j)*d)) ≠ r^l) := by
  have heq : m+(k-m)=k := Nat.add_sub_of_le (Nat.le_of_lt hmk)
  have hfull' : (∏ i ∈ Finset.range (m+(k-m)), (n+i*d))=q^l := by simpa [heq] using hfull
  constructor
  · intro r hr
    by_cases hm4 : 4 ≤ m
    · exact hminimal m hm4 hmk ⟨n,d,r,hn,hd,hcop,hr⟩
    · have hs4 : 4 ≤ k-m := by omega
      have hslt : k-m < k := by omega
      exact hminimal (k-m) hs4 hslt
        (delete_power_prefix m (k-m) l n d q r hn hd hl hcop hfull' hr)
  · intro r hr
    by_cases hs4 : 4 ≤ k-m
    · have hslt : k-m < k := by omega
      have hcop' : (n+m*d).Coprime d := (Nat.coprime_add_mul_right_left n d m).mpr hcop
      apply hminimal (k-m) hs4 hslt
      refine ⟨n+m*d,d,r,by omega,hd,hcop',?_⟩
      convert hr using 2 <;> ring
    · have hm4 : 4 ≤ m := by omega
      exact hminimal m hm4 hmk
        (delete_power_suffix m (k-m) l n d q r hn hd hl hcop hfull' hr)

#print axioms common_scale_power_iff
#print axioms normalized_factor_power_iff
#print axioms normalized_AP_product_iff
#print axioms normalize_if_gcd_is_reduced_power
#print axioms remaining_factor_power
#print axioms delete_power_prefix
#print axioms delete_power_suffix
#print axioms minimal_witness_no_power_cut
#print axioms power_after_common_factor_division
#print axioms normalize_multiple_length
#print axioms primitive_power_from_index_subprogression
#print axioms selected_subprogression_refutes_case
#print axioms normalization_cannot_be_unconditional

end Erdos672Shortening
