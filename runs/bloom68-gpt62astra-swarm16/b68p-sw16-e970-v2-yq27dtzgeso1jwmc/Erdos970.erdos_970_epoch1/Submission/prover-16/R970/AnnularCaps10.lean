import Submission.R970.AnnularRows10

/-! # CRT adapter and absolute cap on any single physical row -/
namespace Erdos970.Annulus
open Fundamental Finset Filter Real Topology
noncomputable section

private theorem modEq_set {m n : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    m ≡ n [MOD ∏ p ∈ P, p] ↔ ∀ p ∈ P, m ≡ n [MOD p] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p P hnot ih =>
    have hpr := hp p (mem_insert_self p P)
    have htail := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hpr (htail q hq)).mpr (fun he => hnot (he ▸ hq)))
    rw [prod_insert hnot,← Nat.modEq_and_modEq_iff_modEq_mul hc, ih htail,forall_mem_insert]

theorem modEq_squarefree {h m n : ℕ} (hsq : Squarefree h) :
    m ≡ n [MOD h] ↔ ∀ p ∈ h.primeFactors, m ≡ n [MOD p] := by
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
    (modEq_set (m:=m) (n:=n) (P:=h.primeFactors) (fun p hp => Nat.prime_of_mem_primeFactors hp))

/-- May use *any* correct representative from the endpoint CRT construction. -/
theorem joint_eq_lane {d r h R : ℕ} (start H : ℕ) (b : ℕ → ℕ) (hsq : Squarefree h)
    (hcop : d.Coprime h) (hb : R ≡ r [MOD d]) (hr : ∀ p ∈ h.primeFactors, R ≡ b p [MOD p]) :
    joint start H d r b h = lane start H (d*h) R := by
  ext n; simp only [joint,lane,mem_filter]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop,modEq_squarefree hsq]
  constructor
  · rintro ⟨⟨h,hn⟩,hp⟩
    exact ⟨h,hn.trans hb.symm,fun p hm => (hp p hm).trans (hr p hm).symm⟩
  · rintro ⟨h,hd,hp⟩; exact ⟨⟨h,hd.trans hb⟩,fun p hm => (hp p hm).trans (hr p hm)⟩

theorem exists_joint_rep {d h : ℕ} (r : ℕ) (b : ℕ → ℕ) (hd : 0 < d) (hsq : Squarefree h)
    (hcop : d.Coprime h) : ∃ R < d*h, R ≡ r [MOD d] ∧ ∀ p ∈ h.primeFactors, R ≡ b p [MOD p] := by
  have hn (p) (hp : p ∈ h.primeFactors) : id p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpair : Set.Pairwise (↑h.primeFactors : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr
  let c := Nat.chineseRemainderOfFinset b id h.primeFactors hn hpair
  let R := Nat.chineseRemainder hcop r c
  exact ⟨R,Nat.chineseRemainder_lt_mul hcop r c hd.ne' hsq.ne_zero,R.2.1,
    fun p hp => (R.2.2.of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans (c.2 p hp)⟩

theorem lane_error {d : ℕ} (start H r : ℕ) (hd : d ≠ 0) :
    |((lane start H d r).card : ℝ) - H/d| ≤ 1 := by
  have hdQ : 0 < (d:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  let A := ((start:ℚ)-r)/d
  let B := ((start:ℚ)+H-r)/d
  have hab : A ≤ B := by dsimp [A,B]; gcongr; linarith [Nat.cast_nonneg (α:=ℚ) H]
  have hf : (((lane start H d r).card:ℕ):ℚ) = (⌈B⌉:ℚ) - ⌈A⌉ := by
    have h := Nat.Ico_filter_modEq_card start (start+H) (Nat.pos_of_ne_zero hd) r
    push_cast at h
    change ((lane start H d r).card:ℤ) = max (⌈B⌉-⌈A⌉) 0 at h
    rw [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil hab))] at h
    exact_mod_cast h
  have he : (H:ℚ)/d = B-A := by dsimp [A,B]; ring
  have hQ : |((lane start H d r).card:ℚ) - H/d| ≤ 1 := by
    rw [he,hf,abs_le]
    constructor <;> linarith [Int.ceil_lt_add_one B,Int.ceil_lt_add_one A,Int.le_ceil A,Int.le_ceil B]
  simpa using Rat.cast_le (K:=ℝ) |>.mpr hQ

def siftedSites (start H d r : ℕ) (b : ℕ → ℕ) (P : Finset ℕ) := (lane start H d r).filter
  (fun n => ∀ p ∈ P, ¬ n ≡ b p [MOD p])

theorem upper_row {P : Finset ℕ} {D : ℕ} {eps : ℝ} (U : Bracket P D eps)
    (start H d r : ℕ) (b : ℕ → ℕ) (hd : 0 < d) (hc : ∀ p ∈ P, d.Coprime p) :
    ((siftedSites start H d r b P).card:ℝ) ≤ (H:ℝ)/d*((1+eps)*euler P) + D := by
  let A := lane start H d r
  let hit := hitMask P b
  have hE (h : ℕ) (hsq : Squarefree h) (hs : h.primeFactors ⊆ P) (_ : h ≤ D) :
      |forced A (fun _ => 1) hit h - ((H:ℝ)/d)/h| ≤ 1 := by
    have hcop : d.Coprime h := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]; exact Nat.coprime_prod_right_iff.mpr
        (fun p hm => hc p (hs hm))
    obtain ⟨R,_,hR,hfac⟩ := exists_joint_rep r b hd hsq hcop
    have hmatch := joint_eq_lane start H b hsq hcop hR hfac
    have hx := lane_error start H R (mul_ne_zero hd.ne' hsq.ne_zero)
    rw [← hmatch] at hx
    simpa only [A,hit,forced,weighted,one_mul,allHit,hit_mask hs, sum_boole, joint,div_div,Nat.cast_mul] using hx
  have hup := (U.transfer (err:=1) (fun _ _ => zero_le_one) (show 0 ≤ (H:ℝ)/d by positivity)
    zero_le_one hE).2
  simpa only [weighted,A,hit,one_mul,misses,miss_mask (Subset.rfl : P⊆P),sum_boole,siftedSites,mul_one] using hup

/-- A coarse presieve through `Q^theta` gives the cap needed for the *actual*
rows and the artificial graph rows, without restrictions on any small labels. -/
theorem uniform_cap : ∃ C > (0:ℝ), ∀ᶠ Q : ℝ in atTop, ∀ (start H d r : ℕ) (b : ℕ → ℕ),
    0 < d → (H:ℝ)/d ≤ 2*Q → (∀ p ∈ inner Q, d.Coprime p) →
    ((siftedSites start H d r b (inner Q)).card:ℝ) ≤ C*(Q/log Q) := by
  obtain ⟨J,hJ⟩ := fundamental 1 one_pos
  let theta : ℝ := 1/(4*(J+1:ℕ))
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have hθsmall : theta ≤ 1/3 := by
    dsimp [theta]; have hn : (3:ℝ) ≤ 4 * ((J+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) J]
    exact one_div_le_one_div_of_le (by norm_num) hn
  have hθJ : theta*J ≤ 1/2 := by
    dsimp [theta]; push_cast; rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) J]
  refine ⟨4/theta+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), (tendsto_rpow_atTop htheta).eventually_ge_atTop (2:ℝ),
      (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound one_pos] with Q hQ hw hlog
  have hQ0 : 0 < Q := by linarith
  have hlogQ := log_pos (by linarith : 1<Q)
  let z := Q^theta
  let P := primes z
  let D := ⌊z⌋₊^J
  have hP : P ⊆ inner Q := by
    apply primes_mono
    exact (rpow_le_rpow_of_exponent_le (by linarith) hθsmall).trans
      (rpow_le_rpow hQ0.le (by linarith : Q≤2*Q) (by norm_num))
  obtain ⟨B⟩ := hJ ⌊z⌋₊ (Nat.le_floor hw) P (fun p hp => (Nat.mem_primesLE.mp hp).symm)
  have hz : 0 < z := rpow_pos_of_pos hQ0 _
  have hdD : (D:ℝ) ≤ Q^(1/2:ℝ) := by
    dsimp [D]; push_cast
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hz.le) J).trans ?_
    calc z^J = Q^(theta*J) := by rw [rpow_mul hQ0.le,rpow_natCast]
         _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) hθJ
  have hQpow := rpow_pos_of_pos hQ0 (1/2:ℝ)
  have hD : (D:ℝ) ≤ Q/log Q := by
    apply hdD.trans; rw [le_div_iff₀ hlogQ]
    simp only [Real.norm_eq_abs,abs_of_pos hlogQ,abs_of_pos hQpow,one_mul] at hlog
    calc _ ≤ (Q^(1/2:ℝ))*(Q^(1/2:ℝ)) := mul_le_mul_of_nonneg_left hlog hQpow.le
         _ = Q := by rw [← rpow_add hQ0]; norm_num
  have hvol := euler_le_inv_log (x:=z) (by change 1 < Q^theta; linarith)
  rw [show log z = theta*log Q by exact log_rpow hQ0 _] at hvol
  intro start H d r b hd hrow hcop
  have hcard : ((siftedSites start H d r b (inner Q)).card:ℝ) ≤ (siftedSites start H d r b P).card := by
    exact_mod_cast card_le_card (show siftedSites start H d r b (inner Q) ⊆ siftedSites start H d r b P from
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, fun p hp => (mem_filter.mp hi).2 p (hP hp)⟩)
  have hup := upper_row B start H d r b hd (fun p hp => hcop p (hP hp))
  have hmass := mul_le_mul hrow hvol (euler_pos (P:=P) (fun p hp => Nat.prime_of_mem_primesLE hp)).le
    (show 0 ≤ 2*Q by positivity)
  have hres : (H:ℝ)/d *((1+1)*euler P) ≤ (4/theta)*(Q/log Q) := by
    calc
      _ = 2*((H:ℝ)/d * euler P) := by ring
      _ ≤ 2*((2*Q)*(theta*log Q)⁻¹) := mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ = _ := by field_simp; norm_num
  apply hcard.trans (hup.trans ?_)
  linarith only [hres,hD,show (⌊z⌋₊^J:ℕ) = D from rfl]

theorem markedSites_sub_sifted (start H d r : ℕ) (b : ℕ → ℕ) (F E : Finset ℕ) :
    markedSites start H d r b F E ⊆ siftedSites start H d r b F :=
  fun _ hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩

end
end Erdos970.Annulus
