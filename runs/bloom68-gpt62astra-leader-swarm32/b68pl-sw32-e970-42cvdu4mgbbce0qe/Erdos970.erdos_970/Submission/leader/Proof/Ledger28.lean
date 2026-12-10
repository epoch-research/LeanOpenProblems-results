import FormalConjecturesUtil
import Submission.Proof.NonDirectJoin4

/-! # Small-period frozen-parameter summation for one-sided tagged boxes -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
open scoped Classical
namespace Erdos970.Ledger28

/-- Active dyad exponents for `L  ≤  s*n  ≤  R`. The cardinal is controlled by the
relative width of the outer shell, not by the absolute cofactor scale. -/
def levels (L R s : ℕ) : Finset ℕ :=
  (range (Nat.log 2 R+1)).filter fun k ↦ s*2^k  ≤  R ∧ L ≤ s*2^(k+1)

lemma hit {L R s n : ℕ} (hs : 0 < s) (hn : 0 < n) (hl : L ≤ s*n) (hr : s*n ≤ R) :
    Nat.log 2 n ∈ levels L R s := by
  have hb := Nat.pow_log_le_self 2 hn.ne'
  have ha := Nat.lt_pow_succ_log_self (b:=2) (by norm_num) n
  have hx : n ≤ s*n := Nat.le_mul_of_pos_left n hs
  simp only [levels,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨Nat.le_log_of_pow_le (by norm_num) (hb.trans (hx.trans hr)),(Nat.mul_le_mul_left _ hb).trans hr,
    hl.trans (Nat.mul_le_mul_left _ ha.le)⟩

/-- Includes both boundary-cut dyads. -/
theorem levels_card {L R s b : ℕ} (hs : 0 < s) (h : R ≤ L*2^b) :
    (levels L R s).card  ≤  b+2 := by
  let S := levels L R s
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a∈S := min'_mem ..
    have h0 : L ≤ s*2^(a+1) := (mem_filter.mp ha).2.2
    have sub : S⊆Icc a (a+1+b) := by
      intro k hk;apply mem_Icc.mpr;refine ⟨min'_le S k hk,?_⟩
      have hk0 : s*2^k ≤ R := (mem_filter.mp hk).2.1
      apply (Nat.pow_le_pow_iff_right (a:=2) (by norm_num)).mp
      apply Nat.le_of_mul_le_mul_left _ hs
      rw [pow_add (2:ℕ) (a+1),←mul_assoc]
      exact (hk0.trans h).trans (Nat.mul_le_mul_right _ h0)
    exact (card_le_card sub).trans (by rw [Nat.card_Icc];omega)
  · change S.card  ≤  _;rw [not_nonempty_iff_eq_empty.mp hS];simp

private lemma prime_ratio_aux (S : Finset ℕ) (hs : ∀ p∈S, 2 ≤ p) :
    ∏ p∈S, (p:ℝ)/(p-1)  ≤  1+S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p s hlt ih =>
    have hn : p∉s := fun h ↦ (hlt p h).false
    have P : 2 ≤ p := hs p (mem_insert_self ..)
    have hh : ∀ x∈s, 2 ≤ x := fun x hx ↦ hs x (mem_insert_of_mem hx)
    have b := card_le_card (fun x hx ↦ mem_Ico.mpr ⟨hh x hx,hlt x hx⟩ : s⊆Ico 2 p)
    rw [Nat.card_Ico] at b
    have pc : (s.card:ℝ)+2  ≤  p := by exact_mod_cast (show s.card+2 ≤ p by omega)
    have pp : (0:ℝ)<p-1 := by linarith [(Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)]
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    calc _  ≤  (p:ℝ)/(p-1)*(1+s.card) := mul_le_mul_of_nonneg_left (ih hh) (by positivity)
         _  ≤  _ := by field_simp; nlinarith

/-- An elementary, non-asymptotic bound growing logarithmically: sufficient for
`j` up to a fixed power of `log Y`, which occurs twice. -/
theorem totient_inv (n : ℕ) (hn : 0 < n) :
    (n.totient:ℝ)⁻¹  ≤  (1+Real.log n/Real.log 2)/(n:ℝ) := by
  have hp (p:ℕ) (h:p∈n.primeFactors) := (Nat.prime_of_mem_primeFactors h).two_le
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have h1 : 2^n.primeFactors.card  ≤  n := by
    have H := prod_le_prod (s:=n.primeFactors) (f:=fun _ ↦ (2:ℕ)) (g:=id) (by simp) hp
    simpa using H.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))
  have h2 : (n.primeFactors.card:ℝ)*Real.log 2  ≤  Real.log n := by
    rw [←Real.log_pow];apply Real.log_le_log (by positivity);exact_mod_cast h1
  have h2' := (le_div_iff₀ (show 0 < Real.log 2 by positivity)).mpr h2
  suffices H : (n:ℝ)/n.totient  ≤  1+Real.log n/Real.log 2 by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn),inv_mul_eq_div];exact H
  apply le_trans (b:=1+(n.primeFactors.card:ℝ)) _ (by linarith only [h2'])
  have h3 := Nat.totient_mul_prod_primeFactors n
  have hr : (n.totient:ℝ)*(∏ p∈n.primeFactors,(p:ℝ)) = (n:ℝ)*∏ p∈n.primeFactors,((p:ℝ)-1) := by
    have Z := congrArg (fun x:ℕ ↦ (x:ℝ)) h3;push_cast at Z
    rw [Z];congr 1;apply prod_congr rfl;intro p h;rw [Nat.cast_sub (show 1≤p by have :=hp p h;omega),Nat.cast_one]
  apply le_trans (le_of_eq (b:=∏ p∈n.primeFactors,(p:ℝ)/(p-1)) ?_) (prime_ratio_aux _ hp)
  have H : (0:ℝ)<∏ p∈n.primeFactors,((p:ℝ)-1) := by
    apply prod_pos;intro p h; have H : (2:ℝ) ≤ p := by exact_mod_cast hp p h
    linarith
  rw [prod_div_distrib,div_eq_div_iff ht.ne' H.ne'];linarith only [hr]

/-- Sum of reciprocal primes on a positive exponent shelf, with no analytic prime
estimate needed. Distinct divisors of a nonzero integer have product at most `J`;
each prime accounts for at least `J/(2p)` multiples. -/
theorem tag_harmonic {J : ℕ} (hJ : 0 < J) (P : Finset ℕ) {z : ℝ} (hz : 1 < z)
    (hP : ∀ p∈P, p.Prime ∧ z ≤ p ∧ p ≤ J) :
    (∑ p∈P,(p:ℝ)⁻¹) ≤ 2*Real.log J/Real.log z := by
  have zpos : 0<z := by linarith
  let D (n:ℕ) := P.filter (fun p ↦ p∣n+1)
  have hD (n : ℕ) (hn:n∈range J) : ((D n).card:ℝ) ≤ Real.log J/Real.log z := by
    have hD' : D n⊆(n+1).primeFactors := by
      intro p hp;obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hd,by omega⟩
    have H := (prod_dvd_prod_of_subset _ _ id hD').trans (Nat.prod_primeFactors_dvd _)
    have hy : (∏ p∈D n,(p:ℝ)) ≤ (J:ℝ) := by
      rw [←Nat.cast_prod];exact_mod_cast (Nat.le_of_dvd (by omega : 0<n+1) H).trans (mem_range.mp hn)
    have hx : z^(D n).card ≤ (J:ℝ) := by
      rw [←prod_const]; refine (prod_le_prod (fun _ _ ↦ zpos.le) (fun p hp ↦ (hP p (mem_filter.mp hp).1).2.1)).trans hy
    rw [le_div_iff₀ (Real.log_pos hz),←Real.log_pow];exact Real.log_le_log (pow_pos zpos _) hx
  have he : (∑ p∈P, ((J/p:ℕ):ℝ)) = ∑ n∈range J, ((D n).card:ℝ) := by
    have h : (∑ p∈P, J/p) = ∑ n∈range J,(D n).card := by
      simp only [←Nat.card_multiples, D,card_filter]; rw [sum_comm]
    exact_mod_cast h
  have ha (p : ℕ) (hp:p∈P) : (J:ℝ)*(p:ℝ)⁻¹ ≤ 2*(J/p:ℕ) := by
    obtain ⟨pp,_,hle⟩ := hP p hp
    have hd : 1≤J/p := Nat.div_pos hle pp.pos
    have H := Nat.lt_mul_div_succ J pp.pos
    have H1 : (J:ℝ) ≤ (p:ℝ)*((J/p:ℕ)+1:ℝ) := by exact_mod_cast H.le
    have H2 : (1:ℝ) ≤ (J/p:ℕ) := by exact_mod_cast hd
    rw [←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr pp.pos)]
    nlinarith [mul_le_mul_of_nonneg_left H2 (show (0:ℝ) ≤ p by positivity)]
  have H : (J:ℝ)*(∑ p∈P,(p:ℝ)⁻¹) ≤ (J:ℝ)*(2*Real.log J/Real.log z) := by
    rw [mul_sum];calc
      _ ≤ ∑ p∈P,2*((J/p:ℕ):ℝ) := sum_le_sum ha
      _ = 2*∑ n∈range J, ((D n).card:ℝ) := by rw [←mul_sum,he]
      _ ≤ 2*∑ _n∈range J, Real.log J/Real.log z := by gcongr with n hn;exact hD n hn
      _ = _ := by simp;ring
  exact le_of_mul_le_mul_left H (Nat.cast_pos.mpr hJ)

/-- Upper cutoff and positive exponent lower cutoff yield a uniform constant. -/
theorem power_tags {Y δ : ℝ} (hY : 1<Y) (hd : 0<δ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ Y^δ≤(p:ℝ) ∧ (p:ℝ)≤Y) : ∑ p∈P,(p:ℝ)⁻¹ ≤ 2/δ := by
  have hJ : 0<⌊Y⌋₊ := Nat.floor_pos.mpr hY.le
  have h := tag_harmonic hJ P (z:=Y^δ) (Real.one_lt_rpow hY hd) (fun p hp ↦
    ⟨(hP p hp).1,(hP p hp).2.1,Nat.le_floor (hP p hp).2.2⟩)
  rw [Real.log_rpow (by positivity)] at h
  have hj := Real.log_le_log (Nat.cast_pos.mpr hJ) (Nat.floor_le (by positivity : 0≤Y))
  have hlp := Real.log_pos hY
  apply h.trans;rw [div_le_div_iff₀ (mul_pos hd hlp) hd];nlinarith [mul_le_mul_of_nonneg_left hj hd.le]

private lemma harm_le (K:ℕ) : ∑ z∈Icc 1 K, (z:ℝ)⁻¹ ≤ 1+Real.log K := by
  have h := harmonic_le_one_add_log K;rw [harmonic_eq_sum_Icc] at h;push_cast at h;exact h

private lemma phi_sum {K:ℕ} (hK:0<K) : (∑ j∈Icc 1 K,(j.totient:ℝ)⁻¹) ≤
    (1+Real.log K/Real.log 2)*(1+Real.log K) := by
  have HK : 0≤Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have H0 : 0≤1+Real.log K/Real.log 2 := by positivity
  calc _ ≤ ∑ j∈Icc 1 K,(1+Real.log K/Real.log 2)*(j:ℝ)⁻¹ := by
         apply sum_le_sum;intro j hj;obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
         apply (totient_inv j hj).trans;rw [←div_eq_mul_inv];gcongr
       _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (harm_le _) H0

/-- Coordinates: `g,r,E1,E2,tag1,tag2,j1,j2`. A neutral tag `1` permits an
untagged second arm with exactly the same theorem. -/
abbrev Row := Fin 8 → ℕ
def arm1 (z : Row) : ℕ := z 0*z 1*z 2*z 4
def arm2 (z : Row) : ℕ := z 0*z 1*z 3*z 5
def ws (z : Row) : ℕ := z 0 * z 1^2 * z 2 * z 3 * z 4 * z 5
noncomputable def price (z : Row) : ℝ := (ws z:ℝ)⁻¹ * ((z 6).totient:ℝ)⁻¹ * ((z 7).totient:ℝ)⁻¹

/-- All frozen numbers except the tags are small; independent boxes can be
subselected arbitrarily, including by congruence or coprimality. -/
def allowed (K : ℕ) (P : Finset ℕ) (k : Fin 8) : Finset ℕ :=
  if k=4 ∨ k=5 then insert 1 P else Icc 1 K

private noncomputable def cost (k : Fin 8) (n : ℕ) : ℝ := if k=6 ∨ k=7 then (n.totient:ℝ)⁻¹ else (n:ℝ)⁻¹
private lemma cost_nn (k:Fin 8) (n:ℕ) : 0≤cost k n := by unfold cost;split <;> positivity

private lemma price_le {z : Row} (hr : 0 < z 1) : price z ≤ ∏ k,cost k (z k) := by
  simp [price,ws,Fin.prod_univ_succ,cost, mul_assoc, mul_inv_rev]
  have h : ((z 1:ℝ)⁻¹)^2 ≤ (z 1:ℝ)⁻¹ := by
    have p : (1:ℝ)≤z 1 := by exact_mod_cast hr
    have h' : ((z 1:ℝ)⁻¹)≤1 := inv_le_one_of_one_le₀ p
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0≤((z 1:ℝ)⁻¹) by positivity)]
  -- Unpack the finite product and compare just the duplicated `r` divisor.
  have Z {x y : ℝ} (hx:0≤x) (hy:0≤y) : x*((z 1:ℝ)⁻¹)^2*y ≤ x*((z 1:ℝ)⁻¹)*y := by gcongr
  convert Z (x:=((z 0:ℝ)⁻¹)) (y:=((z 2:ℝ)⁻¹)*((z 3:ℝ)⁻¹)*((z 4:ℝ)⁻¹)*((z 5:ℝ)⁻¹)*
    (((z 6).totient:ℝ)⁻¹)*(((z 7).totient:ℝ)⁻¹)) (by positivity) (by positivity) using 1 <;> ring

/-- Quantitative ledger with the correct reciprocal of `g*r^2*E1*E2*tag1*tag2`
and the two actual totient denominators from the orthogonal weight opening. Only
polylogarithms of the cutoff `K` and of the relative shell ratio occur. -/
theorem frozen_sum {K L R b : ℕ} (hK : 0<K) (hR : R ≤ L*2^b) (P : Finset ℕ) {H U : ℝ}
    (hP : ∀ p∈P, 0<p) (hH : ∑ p∈P,(p:ℝ)⁻¹ ≤ H) (hU : 0≤U)
    (S : Finset Row) (hS : ∀ z∈S, ∀ k, z k∈allowed K P k)
    (Z : Row→Finset (ℕ×ℕ)) (hZ : ∀ z∈S, Z z ⊆ levels L R (arm1 z) ×ˢ levels L R (arm2 z))
    (F : Row → ℕ×ℕ → ℝ) (hF : ∀ z∈S, ∀ i∈Z z, |F z i| ≤ U*price z) :
    |∑ z∈S, ∑ i∈Z z, F z i| ≤
      U*(b+2:ℝ)^2*(1+Real.log K)^6*(1+Real.log K/Real.log 2)^2*(1+H)^2 := by
  have Hz z (hz:z∈S) (k:Fin 8) : 0 < z k := by
    have h := hS z hz k;unfold allowed at h; split at h
    · rcases mem_insert.mp h with h|h
      · omega
      · exact hP _ h
    · exact (mem_Icc.mp h).1
  have Pos z (hz:z∈S) : 0<arm1 z ∧ 0<arm2 z := by
    have H (e p : Fin 8) := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Hz z hz 0) (Hz z hz 1)) (Hz z hz e)) (Hz z hz p)
    exact ⟨H 2 4,H 3 5⟩
  have Sbound : S⊆Fintype.piFinset (allowed K P) := fun z hz ↦ Fintype.mem_piFinset.mpr (hS z hz)
  have Zbound z (hz:z∈S) : ((Z z).card:ℝ) ≤ (b+2:ℝ)^2 := by
    have n := card_le_card (hZ z hz);rw [card_product] at n
    exact_mod_cast n.trans ((Nat.mul_le_mul (levels_card (Pos z hz).1 hR) (levels_card (Pos z hz).2 hR)).trans_eq (sq _).symm)
  let cap (k:Fin 8) : ℝ := if k=6 ∨ k=7 then (1+Real.log K/Real.log 2)*(1+Real.log K)
    else if k=4 ∨ k=5 then 1+H else 1+Real.log K
  have hi : ∑ p∈insert 1 P,(p:ℝ)⁻¹ ≤ 1+H := by
    by_cases h : 1∈P
    · rw [insert_eq_of_mem h];linarith
    · rw [sum_insert h];norm_num;exact hH
  have ha k : (∑ j∈allowed K P k,cost k j) ≤ cap k := by
    fin_cases k <;> first
      | simpa [allowed,cost,cap] using harm_le K
      | simpa [allowed,cost,cap] using phi_sum hK
      | simpa [allowed,cost,cap] using hi
  have H1 : (∑ z∈S, ∏ k,cost k (z k)) ≤ ∏ k, cap k := by
    calc _ ≤ ∑ z∈Fintype.piFinset (allowed K P),∏ k,cost k (z k) :=
                sum_le_sum_of_subset_of_nonneg Sbound (fun _ _ _ ↦ prod_nonneg (fun _ _ ↦ cost_nn ..))
         _ = _ := (prod_univ_sum _ _).symm
         _ ≤ _ := prod_le_prod (fun k _ ↦ sum_nonneg (fun j _ ↦ cost_nn k j)) (fun k _ ↦ ha k)
  calc _ ≤ ∑ z∈S, ∑ i∈Z z,|F z i| := (abs_sum_le_sum_abs ..).trans <| sum_le_sum (fun z _ ↦ abs_sum_le_sum_abs ..)
       _ ≤ ∑ z∈S, U*(b+2:ℝ)^2*(∏ k,cost k (z k)) := by
              apply sum_le_sum;intro z hz
              calc _ ≤ ∑ _i∈Z z,U*price z := sum_le_sum (fun i hi ↦ hF z hz i hi)
                   _ = ((Z z).card:ℝ) * (U*price z) := by simp
                   _ ≤ (b+2:ℝ)^2*(U*∏ k,cost k (z k)) := by
                     apply mul_le_mul (Zbound _ hz) (mul_le_mul_of_nonneg_left (price_le (Hz z hz 1)) hU) _ (sq_nonneg _)
                     dsimp [price];positivity
                   _ = _ := by ring
       _ ≤ U*(b+2:ℝ)^2*(∏ k,cap k) := by rw [←mul_sum];gcongr
       _ = _ := by simp [Fin.prod_univ_succ,cap];ring

end Erdos970.Ledger28
