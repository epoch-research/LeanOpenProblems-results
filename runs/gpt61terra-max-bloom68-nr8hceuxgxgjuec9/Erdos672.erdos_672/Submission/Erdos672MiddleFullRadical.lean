import Submission.Erdos672MiddleExplicit
import Mathlib.Tactic

/-!
# A square-supported all-length obstruction

The two-prime middle cut persists even if every small prime occurs squared in
some term, and even if the common difference is coprime to every such prime.
This module constructs that phenomenon uniformly using an arbitrary radical
R coprime to the distinguished primes and then the radical of all the other
primes below the length.  No theorem in the Erdos 672 specification is used.
-/
open scoped BigOperators
namespace Erdos672MiddleFullRadical
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

/-- Primes below k except the two distinguished primes. -/
def smallRadical (k p q : ℕ) : ℕ :=
  ∏ r ∈ (Finset.range k).filter (fun r => r.Prime ∧ r ≠ p ∧ r ≠ q), r

lemma radical_pos (k p q : ℕ) : 0 < smallRadical k p q := by
  classical
  unfold smallRadical
  apply Finset.prod_pos
  intro r hr
  exact (Finset.mem_filter.mp hr).2.1.pos

lemma radical_dvd {k p q r : ℕ} (hr : r.Prime) (hrk : r < k)
    (hrp : r ≠ p) (hrq : r ≠ q) : r ∣ smallRadical k p q := by
  classical
  unfold smallRadical
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hr, hrp, hrq⟩

lemma prime_coprime_radical (k p q : ℕ) (hp : p.Prime) : p.Coprime (smallRadical k p q) := by
  classical
  unfold smallRadical
  apply Nat.Coprime.prod_right
  intro r hr
  have hs := Finset.mem_filter.mp hr
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases (Nat.dvd_prime hs.2.1).mp h with h | h
  · exact hp.ne_one h
  · exact hs.2.2.1 h.symm

lemma other_prime_coprime_radical (k p q : ℕ) (hq : q.Prime) : q.Coprime (smallRadical k p q) := by
  classical
  unfold smallRadical
  apply Nat.Coprime.prod_right
  intro r hr
  have hs := Finset.mem_filter.mp hr
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  rcases (Nat.dvd_prime hs.2.1).mp h with h | h
  · exact hq.ne_one h
  · exact hs.2.2.2 h.symm

/-- Explicit radical-supported family for any two primes satisfying the
middle-index inequalities.  The product valuations at p and q are forced to
be 3 and 4, hence the product is not any nontrivial power. -/
theorem explicit_radical_family {k p q j R : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hpk : k ≤ 2*p) (hj : j < k) (hjp : j < p) (hpend : k ≤ j+p)
    (hqj : q ≤ j) (hjq : j+q < k) (hleft : j < 2*q) (hright : k ≤ j+2*q)
    (hR : 0 < R) (hpR : p.Coprime R) (hqR : q.Coprime R) (u : ℕ) :
    let M := p^3*q^2
    let L := R^2
    let b := L*(u+1)-1
    let d := M*b+L
    let A := M*(M*L*d+1)
    let n := A-j*d
    u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧ M.Coprime d ∧ R.Coprime d ∧
      n+j*d=A ∧ R^2 ∣ n+(j+1)*d ∧
      padicValNat p (n+j*d)=3 ∧ padicValNat q (n+j*d)=2 ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) := by
  dsimp only
  let M := p^3*q^2
  let L := R^2
  let b := L*(u+1)-1
  let d := M*b+L
  let A := M*(M*L*d+1)
  let n := A-j*d
  change u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧ M.Coprime d ∧ R.Coprime d ∧
      n+j*d=A ∧ R^2 ∣ n+(j+1)*d ∧
      padicValNat p (n+j*d)=3 ∧ padicValNat q (n+j*d)=2 ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l)
  have hneq : p ≠ q := by omega
  have hpq : ¬p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h
    · exact hp.ne_one h
    · exact hneq h
  have hqp : ¬q ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h
    · exact hq.ne_one h
    · exact hneq h.symm
  have hMpos : 0 < M := by
    dsimp [M]
    exact mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hLpos : 0 < L := by dsimp [L]; exact pow_pos hR _
  have hbplus : b+1 = L*(u+1) := by
    dsimp [b]
    apply Nat.sub_add_cancel
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hLpos.ne' (by omega))
  have hbu : u ≤ b := by
    have h := Nat.le_mul_of_pos_left (u+1) hLpos
    omega
  have hdpos : 0 < d := by dsimp [d]; omega
  have hud : u < d := by
    have h := Nat.le_mul_of_pos_left b hMpos
    dsimp [d]
    omega
  have hpM : p ∣ M := by
    dsimp [M]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num : 3 ≠ 0)) _
  have hqM : q ∣ M := by
    dsimp [M]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by norm_num : 2 ≠ 0)) _
  have hp_le_M : p ≤ M := Nat.le_of_dvd hMpos hpM
  have hjM : j < M := lt_of_lt_of_le hjp hp_le_M
  have hleftlt : j*d < M*d := Nat.mul_lt_mul_of_pos_right hjM hdpos
  have hMd_le_A : M*d ≤ A := by
    have hh := Nat.le_mul_of_pos_left d (mul_pos hMpos hLpos)
    dsimp [A]
    exact Nat.mul_le_mul_left M (by omega : d ≤ M*L*d+1)
  have hAgt : j*d < A := lt_of_lt_of_le hleftlt hMd_le_A
  have hnpos : 0 < n := by dsimp [n]; omega
  have hanchor : n+j*d=A := by dsimp [n]; exact Nat.sub_add_cancel (by omega)
  have hMR : M.Coprime R := by
    dsimp [M]
    exact (hpR.pow_left 3).mul_left (hqR.pow_left 2)
  have hMcopL : M.Coprime L := by dsimp [L]; exact hMR.pow_right 2
  have hMcopd : M.Coprime d := by
    dsimp [d]
    rw [Nat.add_comm (M*b) L, Nat.coprime_add_mul_left_right]
    exact hMcopL
  have hBcopd : (M*L*d+1).Coprime d := by
    rw [Nat.add_comm (M*L*d) 1, Nat.coprime_add_mul_right_left]
    simp
  have hAcopd : A.Coprime d := by
    dsimp [A]
    exact hMcopd.mul_left hBcopd
  have hcop : n.Coprime d := by
    apply (Nat.coprime_add_mul_right_left n d j).mp
    rw [hanchor]
    exact hAcopd
  have hdplus : d+M=L*(M*(u+1)+1) := by
    calc
      d+M = M*(b+1)+L := by dsimp [d]; ring
      _ = L*(M*(u+1)+1) := by rw [hbplus]; ring
  have hRcopd : R.Coprime d := by
    apply Nat.coprime_of_dvd
    intro r hr hrR hrd
    have hrM : ¬r ∣ M := (hr.coprime_iff_not_dvd).mp ((hMR.coprime_dvd_right hrR).symm)
    have hrL : r ∣ L := by
      dsimp [L]
      exact hrR.trans (dvd_pow_self R (by norm_num : 2 ≠ 0))
    have hrplus : r ∣ d+M := by
      rw [hdplus]
      exact dvd_mul_of_dvd_left hrL _
    have hrMd : r ∣ M := by
      have h := Nat.dvd_sub hrplus hrd
      simpa using h
    exact hrM hrMd
  have hnext : R^2 ∣ n+(j+1)*d := by
    have hidentity : n+(j+1)*d = L*(M*M*d+M*(u+1)+1) := by
      calc
        n+(j+1)*d = A+d := by rw [← hanchor]; ring
        _ = M*M*L*d+(d+M) := by dsimp [A]; ring
        _ = L*(M*M*d+M*(u+1)+1) := by rw [hdplus]; ring
    rw [hidentity]
    dsimp [L]
    exact dvd_mul_right _ _
  have hpB : ¬p ∣ M*L*d+1 := by
    intro h
    have hdiv : p ∣ M*L*d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpM L) d
    have hp1 : p ∣ 1 := by simpa using Nat.dvd_sub h hdiv
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hqB : ¬q ∣ M*L*d+1 := by
    intro h
    have hdiv : q ∣ M*L*d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqM L) d
    have hq1 : q ∣ 1 := by simpa using Nat.dvd_sub h hdiv
    exact hq.ne_one (Nat.dvd_one.mp hq1)
  have hpval : padicValNat p A = 3 := by
    let : Fact p.Prime := ⟨hp⟩
    have hvM : padicValNat p M = 3 := by
      dsimp [M]
      rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        padicValNat.pow, padicValNat.pow, padicValNat.self hp.one_lt,
        padicValNat.eq_zero_of_not_dvd hpq]
    dsimp [A]
    rw [padicValNat.mul hMpos.ne' (by omega), hvM, padicValNat.eq_zero_of_not_dvd hpB]
  have hqval : padicValNat q A = 2 := by
    let : Fact q.Prime := ⟨hq⟩
    have hvM : padicValNat q M = 2 := by
      dsimp [M]
      rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        padicValNat.pow, padicValNat.pow, padicValNat.self hq.one_lt,
        padicValNat.eq_zero_of_not_dvd hqp]
    dsimp [A]
    rw [padicValNat.mul hMpos.ne' (by omega), hvM, padicValNat.eq_zero_of_not_dvd hqB]
  have hpc : padicValNat p (n+j*d) = 3 := by rw [hanchor]; exact hpval
  have hqc : padicValNat q (n+j*d) = 2 := by rw [hanchor]; exact hqval
  have hpnd : ¬p ∣ d := (hp.coprime_iff_not_dvd).mp (hMcopd.coprime_dvd_left hpM)
  have hqnd : ¬q ∣ d := (hq.coprime_iff_not_dvd).mp (hMcopd.coprime_dvd_left hqM)
  have hpprod : padicValNat p (∏ i ∈ Finset.range k, (n+i*d)) = 3 := by
    rw [Erdos672AnchorCut.ap_product_valuation hnpos hp]
    exact Erdos672AnchorCut.valuation_sum_single hnpos hdpos hp hpk hpnd hj hjp hpend hpc (by norm_num)
  have hqprod : padicValNat q (∏ i ∈ Finset.range k, (n+i*d)) = 4 := by
    rw [Erdos672AnchorCut.ap_product_valuation hnpos hq]
    have h := Erdos672MiddleTwoPrime.valuation_sum_triple hnpos hdpos hq hqnd
      hj hqj hjq hleft hright hqc (by norm_num : 2 ≤ 2)
    norm_num at h
    exact h
  refine ⟨hud,hnpos,hdpos,hcop,hMcopd,hRcopd,hanchor,hnext,hpc,hqc,hpprod,hqprod,?_⟩
  intro l z hl
  exact Erdos672MiddleTwoPrime.two_prime_middle_cut hnpos hdpos hp hq hcop hpk hj hjp hpend
    hqj hjq hleft hright (by norm_num : 3 ≤ 3) hpc (by simpa using hqc) l hl z


/-- Bertrand's two primes can both be chosen below the length. -/
theorem middle_primes_below_length {k : ℕ} (hk : 5 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k ∧ q < k ∧ k ≤ 2*p ∧
      (k-1)/2 < p ∧ k ≤ (k-1)/2+p ∧
      q ≤ (k-1)/2 ∧ (k-1)/2+q < k ∧
      (k-1)/2 < 2*q ∧ k ≤ (k-1)/2+2*q := by
  by_cases hk6 : 6 ≤ k
  · let m := k/2
    have hm : 3 ≤ m := by dsimp [m]; omega
    have hpbig : 4 ≤ 2*m := by omega
    obtain ⟨p, hp, hpLt, hpGt⟩ := Erdos672FactorialSecond.upper_prime_lt hpbig
    have hqexists : ∃ q : ℕ, q.Prime ∧ q < m ∧ m < 2*q := by
      by_cases hm4 : 4 ≤ m
      · exact Erdos672FactorialSecond.upper_prime_lt hm4
      · have hm3 : m=3 := by omega
        refine ⟨2, by norm_num, ?_, ?_⟩ <;> omega
    obtain ⟨q,hq,hqLt,hqGt⟩ := hqexists
    refine ⟨p,q,hp,hq,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [m] at * <;> omega
  · have hk5 : k=5 := by omega
    subst k
    refine ⟨3,2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num

/-- For every k >= 5, Bertrand primes and the displayed radical yield an
explicit infinite family with all small primes squared in at least one term,
the step coprime to all of them, and total valuations 3 and 4. -/
theorem every_length_radical_explicit (k u : ℕ) (hk : 5 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k ∧ q < k ∧
      let j := (k-1)/2
      let M := p^3*q^2
      let R := smallRadical k p q
      let L := R^2
      let b := L*(u+1)-1
      let d := M*b+L
      let A := M*(M*L*d+1)
      let n := A-j*d
      u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ r : ℕ, r.Prime → r < k → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → r < k → ∃ i < k, r^2 ∣ n+i*d) ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) := by
  obtain ⟨p,q,hp,hq,hp_lt,hq_lt,hpk,hjp,hpend,hqj,hjq,hleft,hright⟩ :=
    middle_primes_below_length hk
  let j := (k-1)/2
  let M := p^3*q^2
  let R := smallRadical k p q
  let L := R^2
  let b := L*(u+1)-1
  let d := M*b+L
  let A := M*(M*L*d+1)
  let n := A-j*d
  have hj : j < k := by dsimp [j]; omega
  have hjnext : j+1 < k := by dsimp [j]; omega
  have hf := explicit_radical_family (R:=R) hp hq hpk hj hjp hpend hqj hjq hleft hright
    (radical_pos k p q) (prime_coprime_radical k p q hp) (other_prime_coprime_radical k p q hq) u
  dsimp only at hf
  change u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧ M.Coprime d ∧ R.Coprime d ∧
      n+j*d=A ∧ R^2 ∣ n+(j+1)*d ∧
      padicValNat p (n+j*d)=3 ∧ padicValNat q (n+j*d)=2 ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) at hf
  obtain ⟨hud,hn,hd,hcop,hMcopd,hRcopd,hanchor,hnext,hpc,hqc,hpprod,hqprod,hno⟩ := hf
  have hpM : p ∣ M := by
    dsimp [M]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num : 3 ≠ 0)) _
  have hqM : q ∣ M := by
    dsimp [M]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by norm_num : 2 ≠ 0)) _
  have hpanchor : p^2 ∣ n+j*d := by
    let : Fact p.Prime := ⟨hp⟩
    apply (padicValNat_dvd_iff_le (by omega : n+j*d ≠ 0)).mpr
    rw [hpc]
    omega
  have hqanchor : q^2 ∣ n+j*d := by
    let : Fact q.Prime := ⟨hq⟩
    apply (padicValNat_dvd_iff_le (by omega : n+j*d ≠ 0)).mpr
    rw [hqc]
  have hstep : ∀ r : ℕ, r.Prime → r < k → ¬r ∣ d := by
    intro r hr hrk
    by_cases hrp : r=p
    · subst r
      exact (hp.coprime_iff_not_dvd).mp (hMcopd.coprime_dvd_left hpM)
    by_cases hrq : r=q
    · subst r
      exact (hq.coprime_iff_not_dvd).mp (hMcopd.coprime_dvd_left hqM)
    · have hrR : r ∣ R := radical_dvd hr hrk hrp hrq
      exact (hr.coprime_iff_not_dvd).mp (hRcopd.coprime_dvd_left hrR)
  have hsquare : ∀ r : ℕ, r.Prime → r < k → ∃ i < k, r^2 ∣ n+i*d := by
    intro r hr hrk
    by_cases hrp : r=p
    · subst r
      exact ⟨j,hj,hpanchor⟩
    by_cases hrq : r=q
    · subst r
      exact ⟨j,hj,hqanchor⟩
    · have hrR : r ∣ R := radical_dvd hr hrk hrp hrq
      exact ⟨j+1,hjnext,(pow_dvd_pow_of_dvd hrR 2).trans hnext⟩
  refine ⟨p,q,hp,hq,hp_lt,hq_lt,?_⟩
  dsimp only
  change u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ r : ℕ, r.Prime → r < k → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → r < k → ∃ i < k, r^2 ∣ n+i*d) ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l)
  exact ⟨hud,hn,hd,hcop,hstep,hsquare,hpprod,hqprod,hno⟩


/-- The companion construction at k=4.  At index one, the 3-valuation
is 3 and the 2-valuation is 3; the extra 2-hit changes only the latter. -/
theorem four_length_square_supported (u : ℕ) :
    let d := 216*u+1
    let n := 216+46655*d
    u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ r : ℕ, r.Prime → r < 4 → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → r < 4 → ∃ i < 4, r^2 ∣ n+i*d) ∧
      padicValNat 3 (∏ i ∈ Finset.range 4, (n+i*d))=3 ∧
      padicValNat 2 (∏ i ∈ Finset.range 4, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range 4, (n+i*d)) ≠ z^l) := by
  dsimp only
  let d := 216*u+1
  let n := 216+46655*d
  change u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ r : ℕ, r.Prime → r < 4 → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → r < 4 → ∃ i < 4, r^2 ∣ n+i*d) ∧
      padicValNat 3 (∏ i ∈ Finset.range 4, (n+i*d))=3 ∧
      padicValNat 2 (∏ i ∈ Finset.range 4, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range 4, (n+i*d)) ≠ z^l)
  have hf := Erdos672MiddleExplicit.explicit_four_family u
  dsimp only at hf
  change 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range 4, (n+i*d)) ≠ z^l) at hf
  obtain ⟨hn,hd,hcop,hno⟩ := hf
  have hud : u < d := by dsimp [d]; omega
  have hcd : (216 : ℕ).Coprime d := by
    dsimp [d]
    rw [Nat.add_comm (216*u) 1, Nat.coprime_add_mul_left_right]
    simp
  have h2nd : ¬2 ∣ d := (Nat.prime_two.coprime_iff_not_dvd).mp
    (hcd.coprime_dvd_left (by norm_num : 2 ∣ 216))
  have h3nd : ¬3 ∣ d := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).mp
    (hcd.coprime_dvd_left (by norm_num : 3 ∣ 216))
  have hstep : ∀ r : ℕ, r.Prime → r < 4 → ¬r ∣ d := by
    intro r hr hrk
    have htwo := hr.two_le
    have hor : r=2 ∨ r=3 := by omega
    rcases hor with h | h <;> subst r
    · exact h2nd
    · exact h3nd
  have hanchor : n+1*d = 216*(216*d+1) := by dsimp [n]; ring
  have hsquare : ∀ r : ℕ, r.Prime → r < 4 → ∃ i < 4, r^2 ∣ n+i*d := by
    intro r hr hrk
    have htwo := hr.two_le
    have hor : r=2 ∨ r=3 := by omega
    rcases hor with h | h <;> subst r
    · refine ⟨1,by norm_num,?_⟩
      rw [hanchor]
      exact dvd_mul_of_dvd_left (by norm_num : 2^2 ∣ 216) _
    · refine ⟨1,by norm_num,?_⟩
      rw [hanchor]
      exact dvd_mul_of_dvd_left (by norm_num : 3^2 ∣ 216) _
  have h2B : ¬2 ∣ 216*d+1 := by
    intro h
    have hdiv : 2 ∣ 216*d := dvd_mul_of_dvd_left (by norm_num : 2 ∣ 216) d
    have h1 : 2 ∣ 1 := by simpa using Nat.dvd_sub h hdiv
    norm_num at h1
  have h3B : ¬3 ∣ 216*d+1 := by
    intro h
    have hdiv : 3 ∣ 216*d := dvd_mul_of_dvd_left (by norm_num : 3 ∣ 216) d
    have h1 : 3 ∣ 1 := by simpa using Nat.dvd_sub h hdiv
    norm_num at h1
  have h2M : padicValNat 2 216 = 3 := by
    apply Erdos672MiddleTwoPrime.valuation_of_dvd_not_next (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  have h3M : padicValNat 3 216 = 3 := by
    apply Erdos672MiddleTwoPrime.valuation_of_dvd_not_next (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  have h2 : padicValNat 2 (n+1*d) = 3 := by
    let : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    rw [hanchor, padicValNat.mul (by norm_num) (by omega), h2M,
      padicValNat.eq_zero_of_not_dvd h2B]
  have h3 : padicValNat 3 (n+1*d) = 3 := by
    let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [hanchor, padicValNat.mul (by norm_num) (by omega), h3M,
      padicValNat.eq_zero_of_not_dvd h3B]
  have h3prod : padicValNat 3 (∏ i ∈ Finset.range 4, (n+i*d)) = 3 := by
    rw [Erdos672AnchorCut.ap_product_valuation hn (by norm_num : Nat.Prime 3)]
    exact Erdos672AnchorCut.valuation_sum_single hn hd (by norm_num : Nat.Prime 3)
      (by norm_num) h3nd (by norm_num) (by norm_num) (by norm_num) h3 (by norm_num)
  have h2prod : padicValNat 2 (∏ i ∈ Finset.range 4, (n+i*d)) = 4 := by
    rw [Erdos672AnchorCut.ap_product_valuation hn (by norm_num : Nat.Prime 2)]
    have h := Erdos672AnchorCut.valuation_sum_double (k:=4) hn hd (by norm_num : Nat.Prime 2)
      (by norm_num) h2nd (by norm_num) (by norm_num) h2 (by norm_num : 2 ≤ 3)
    norm_num at h
    exact h
  exact ⟨hud,hn,hd,hcop,hstep,hsquare,h3prod,h2prod,hno⟩

/-- For every length at least four and every step bound, there is a positive
primitive AP with larger step, all primes below the length appearing squared
in some term, step coprime to all those primes, and total valuations 3 and 4
at two primes below the length.  In particular, its product is no nontrivial
perfect power. -/
theorem all_k_square_supported_obstruction (k u : ℕ) (hk : 4 ≤ k) :
    ∃ n d p q : ℕ, u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      p.Prime ∧ q.Prime ∧ p < k ∧ q < k ∧
      (∀ r : ℕ, r.Prime → r < k → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → r < k → ∃ i < k, r^2 ∣ n+i*d) ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) := by
  by_cases hk5 : 5 ≤ k
  · obtain ⟨p,q,hp,hq,hplt,hqlt,hf⟩ := every_length_radical_explicit k u hk5
    let j := (k-1)/2
    let M := p^3*q^2
    let R := smallRadical k p q
    let L := R^2
    let b := L*(u+1)-1
    let d := M*b+L
    let A := M*(M*L*d+1)
    let n := A-j*d
    dsimp only at hf
    change u<d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ r : ℕ, r.Prime → r < k → ¬r ∣ d) ∧
      (∀ r : ℕ, r.Prime → r < k → ∃ i < k, r^2 ∣ n+i*d) ∧
      padicValNat p (∏ i ∈ Finset.range k, (n+i*d))=3 ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i*d))=4 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) at hf
    obtain ⟨hud,hn,hd,hcop,hstep,hsquare,hpval,hqval,hno⟩ := hf
    exact ⟨n,d,p,q,hud,hn,hd,hcop,hp,hq,hplt,hqlt,hstep,hsquare,hpval,hqval,hno⟩
  · have hk4 : k=4 := by omega
    subst k
    have hf := four_length_square_supported u
    dsimp only at hf
    obtain ⟨hud,hn,hd,hcop,hstep,hsquare,hpval,hqval,hno⟩ := hf
    exact ⟨216+46655*(216*u+1),216*u+1,3,2,hud,hn,hd,hcop,
      by norm_num,by norm_num,by norm_num,by norm_num,hstep,hsquare,hpval,hqval,hno⟩

#print axioms radical_pos
#print axioms radical_dvd
#print axioms prime_coprime_radical
#print axioms other_prime_coprime_radical
#print axioms explicit_radical_family
#print axioms middle_primes_below_length
#print axioms every_length_radical_explicit
#print axioms four_length_square_supported
#print axioms all_k_square_supported_obstruction
end Erdos672MiddleFullRadical
