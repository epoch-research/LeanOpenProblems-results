import Submission.LargeMass
import Submission.Mixing
import Submission.ClassBound
import Submission.Dense
import Submission.TupleProducts
import Submission.CountSizes
import Submission.Scales
import Submission.Window
import Submission.WindowModulus
import Submission.Counting

/-!
# From primes with smooth predecessors to Carmichael numbers

We use primes `P` with all `p-1` dividing a common modulus `L`.
A bounded number of much larger primes is used to correct a popular product
residue modulo `L`. Their predecessors enlarge the modulus, but by choosing
these primes suitably, all characters depending on the new part of the
modulus have cancellation on `P`. Thus a large proportion (on a logarithmic
scale) of subsets still lead to Carmichael numbers.
-/

namespace Erdos1057
open Finset Filter
open scoped Topology

/-- Many primes up to `n^u` have `n^a`-smooth predecessor. -/
def SmoothShifts (a u n : ℕ) : Prop :=
  ∃ P : Finset ℕ, n^(u-1) ≤ P.card ∧
    ∀ p ∈ P, p.Prime ∧ p ≤ n^u ∧ ∀ q ∈ (p-1).primeFactors, q ≤ n^a

private lemma class_size {r s L Z B : ℕ} (hZ : 1 < Z) (hB : 1 ≤ B)
    (hl : (r:ℝ)*L*Real.log Z ≤ B) (hs : (4*s^2+1)*B ≤ Z)
    (U : Finset ℕ) (hU : (Z:ℝ) ≤ (r:ℝ) * U.card * L.totient * Real.log Z) :
    4*s^2+1 ≤ U.card := by
  have hlo : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ)
  have : (Z:ℝ) ≤ (U.card:ℝ)*B := calc
    _ ≤ _ := hU
    _ = (U.card:ℝ) * (r * (L.totient:ℝ) * Real.log Z) := by ring
    _ ≤ (U.card:ℝ) * (r * (L:ℝ) * Real.log Z) := by gcongr; exact Nat.totient_le _
    _ ≤ _ := by gcongr
  exact Nat.le_of_mul_le_mul_right (hs.trans (by exact_mod_cast this)) hB

private lemma exceptional_weight {a n u w L B s W V : ℕ} (hn : 64 ≤ n) (hL : 0 < L)
    (hu : 10*(a+16)*(a+3) ≤ u) (hw : 1 ≤ w) (hw' : w ≤ n^(a+1))
    (hL' : L ≤ n^(n^(a+1)))
    (hW : W = n^(10*(a+16)*(a+3)*n^(a+1))) (hV : V = n^(n^(a+5)))
    (hB : 16*B^s ≤ n^(n^(a+1))) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n^(u*w)) (hN : n^((u-4)*w) ≤ P.card)
    (G : Finset ℕ) (hG : ∀ f ∈ G, W ≤ f ∧ f ≤ V ∧ Rough (n^(a+3)) f ∧
      f.Coprime L ∧ NearPhase P L f (1/2)) :
    (∑ f ∈ G, divWeight (n^(a+2)) f) * (B:ℝ)^s ≤ 1/16 := by
  subst W V
  have hb : (B:ℝ)^s * 16 ≤ (n:ℝ)^(n^(a+1)) := by rw [mul_comm]; exact_mod_cast hB
  rw [le_div_iff₀ (by norm_num), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (sum_nonneg fun _ _ => divWeight_nonneg ..)).trans
    (window_large_mass hn hL hu hw hw' hL' P G hP hN hG)

set_option maxHeartbeats 1200000 in
/-- Common construction. Use `r! * ⌊n^d / w⌋` prime factors from the
window so that the output scale is independent of its position `w`. -/
theorem transfer_aux {a u r : ℕ} (ha : 1000000 ≤ a) (hu : 10*(a+16)*(a+3) ≤ u)
    (hr : 12288 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ w d L : ℕ, 1 ≤ w → w ≤ 3*n → d ≤ 3*a+22 → n^(3*a+20)*w ≤ n^d →
      n^(u*w) ≤ L → L ≤ n^(2*u*a*n^a) → Nat.primesLE (n ^ a) ⊆ L.primeFactors →
      L.primeFactors.card ≤ 2*n^a → (∀ p ∈ L.primeFactors, n^(a+3) ≤ p^L.factorization p) →
      ∀ P : Finset ℕ, n^((u-1)*w) ≤ P.card →
      (∀ p ∈ P, p.Prime ∧ p ≤ n^(u*w) ∧ p-1 ∣ L) →
      ∃ C : Finset ℕ, n^((u-(d+10))*(r.factorial*n^d)) ≤ C.card ∧
        ∀ z ∈ C, IsCarmichael z ∧ z ≤ n^((u+1)*(r.factorial*n^d)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have ha1 : 1 ≤ a := by omega
  have hu' : a+3 ≤ u := (Nat.le_mul_of_pos_left _ (by positivity)).trans hu
  obtain ⟨R, hdense⟩ := dense_correction r hr1
  obtain ⟨Z₀, hcan⟩ := eventually_atTop.mp window_candidates
  filter_upwards [aux_scales (R := R) ha1 hu hr1, eventually_ge_atTop 128,
    eventually_ge_atTop r, eventually_ge_atTop r.factorial, eventually_ge_atTop Z₀,
    eventually_ge_atTop (3*u)]
    with n hsc hn hrn htn hnZ hun
  intro w d L hw hw' hd hwd hX hLmax hsupp hcount hpow P₀ hN₀ hP₀
  let k := r.factorial * (n^d / w)
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn64 : 64 ≤ n := by omega
  let T := n^(a+3)
  let J := 10*(a+16)*(a+3)*n^(a+1)
  let W := n^J
  let Z := n^(n^(a+4))
  let V := n^(n^(a+5))
  let e := 1 / (n:ℝ)^(a+4)
  have he : 0 < e := by unfold e; positivity
  have hnZ' : n ≤ Z := Nat.le_self_pow (by positivity) _
  have hZ : 1 < Z := by omega
  have hT : n ≤ T := Nat.le_self_pow (by omega) _
  have hwK : w ≤ n^(a+1) := hw'.trans ((Nat.mul_le_mul_right n (by omega : 3 ≤ n)).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right hn0 (by omega)))
  have hTL : T ≤ L := (Nat.pow_le_pow_right hn0 (hu'.trans (Nat.le_mul_of_pos_right _ hw))).trans hX
  have hL2 : 2 ≤ L := hn2.trans (hT.trans hTL)
  have hL : 0 < L := by omega
  let : NeZero L := ⟨hL.ne'⟩
  have hLZ : L^2 ≤ Z := (hsc L R hL hLmax le_rfl).2.1
  obtain ⟨Y, hY, E, hE, hclasses⟩ := hcan Z (hnZ.trans hnZ') n a r L hn64 ha hr hTL hLZ hsupp
    hcount hpow
  obtain ⟨P₁, hsub₁, hN₁, hlow⟩ := window_thin hn64 hu hw hcount P₀ hN₀
  obtain ⟨P, hsub, hN', s, _, hsR, b, hb, hpop⟩ :=
    hdense E hE P₁ (asUnit L) k (dvd_mul_right ..)
  obtain ⟨hL', _, hLW, hWV, hZV, _, hsF, hF, hRs, hCs, he', heJ,
    B, hB, hB', hBW, hZB⟩ := hsc L s hL hLmax hsR
  have hNW : L ≤ W := hL'.trans (Nat.pow_le_pow_right hn0
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 10*(a+16)*(a+3))))
  have h34 : 3 ≤ (u-1)*w := (by omega : 3 ≤ u-1).trans (Nat.le_mul_of_pos_right _ hw)
  have hN : n^((u-4)*w) ≤ P.card := by
    have heq : (u-4)*w+1 ≤ (u-1)*w-2 := by
      rw [show u-4 = u-1-3 by omega, Nat.sub_mul]
      omega
    apply Nat.le_of_mul_le_mul_left _ hn0
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right hn0 heq).trans (hN₁ ▸ hN'.trans (Nat.mul_le_mul_right _ hrn))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ n^(u*w) ∧ p-1 ∣ L := hP₀ p (hsub₁ (hsub hp))
  have hpMix (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p.Coprime L ∧ p ≤ W ∧ 16*(96*r*s)*P.card ≤ p := by
    obtain ⟨hpr, hle, _⟩ := hP p hp
    obtain ⟨hl, hnot⟩ := hlow p (hsub hp)
    refine ⟨hpr, hpr.coprime_iff_not_dvd.mpr (fun h => hnot (hpr.mem_primeFactors h hL.ne')),
      hle.trans (hX.trans hNW), ?_⟩
    calc
      _ ≤ n * P₁.card := Nat.mul_le_mul hCs (card_le_card hsub)
      _ = n ^ ((u-1)*w-1) := by rw [hN₁, ← pow_succ', show (u-1)*w-2+1 = (u-1)*w-1 by omega]
      _ ≤ p := hl.le
  -- Use the prescribed classes for the auxiliary primes. For each class
  -- control the probability of every divisibility event in two ranges.
  choose U hU hmem using fun i => hclasses (b i) (hb i)
  have hclass (i : Fin s) := class_bound (b := (b i).val.val) hL hZ hr1 hLW hB' (U i) (hU i)
    (fun q hq => by
      obtain ⟨hpr, hle, hqy, _, heq, _, hcop⟩ := hmem i q hq
      have hqL := hpr.coprime_iff_not_dvd.mpr (fun hd =>
        (hY.trans_lt hqy).not_ge (Nat.le_of_dvd hL hd))
      exact ⟨hpr, hle, modEq_of_asUnit hqL heq, hcop⟩)
  have hprod (q : Fin s → ℕ) (hq : ∀ i, q i ∈ U i) :
      Rough T (∏ i, remainderPart L (q i)) ∧ L.Coprime (∏ i, remainderPart L (q i)) ∧
        (∏ i, remainderPart L (q i)) ≤ V := by
    have hrough := Rough.prod (S := univ) (f := fun i => remainderPart L (q i))
      (fun i _ => (hmem i _ (hq i)).2.2.2.2.2.1)
    refine ⟨hrough, Nat.coprime_prod_right_iff.mpr (fun i _ => (hmem i _ (hq i)).2.2.2.2.2.2),
      le_trans (prod_le_pow_card _ _ Z ?_) ?_⟩
    · intro i _
      obtain ⟨hpr, hle, _⟩ := hmem i _ (hq i)
      exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hpr.one_lt) (remainderPart_dvd L _)).trans
        ((Nat.sub_le _ _).trans hle)
    · simpa only [card_univ, Fintype.card_fin] using hZV
  have hmass := exceptional_weight hn64 hL hu hw hwK hL' (W := W) (V := V) rfl rfl hBW P
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hN
  obtain ⟨q, hq, hi, hp, hmix⟩ := mixing_tuple P U (remainderPart L) hn2 hL hT
    (show W = n^J from rfl) hWV hB hsF hF hRs he he' heJ hpMix
    (fun i => class_size hZ hB hB' hZB _ (hU i))
    (fun i => (hclass i).1) (fun i => (hclass i).2) hprod hmass
  -- Count distinct subsets and use the product construction.
  have hV : L ≤ V := hL'.trans (Nat.pow_le_pow_right hn0
    (Nat.pow_le_pow_right hn0 (by omega)))
  obtain ⟨hk, hk', hsmall, hlo, hhi⟩ := window_count_sizes hn (Nat.factorial_pos r) htn hu
    hun hw hw' hd hwd hN (k := k) rfl rfl hV (e := e) rfl
  have hδ : e^2/2 ≤ 1/2 := by nlinarith
  have hq' (i : Fin s) := hmem i (q i) (hq i)
  obtain ⟨h₁, h₂, _⟩ := hprod q hq
  obtain ⟨C, hCc, hC⟩ := tuple_products P q b hL2 hX hY hZV hP (fun i => by
    obtain ⟨hpr, hle, hlow, hupp, hb, _⟩ := hq' i
    exact ⟨hpr, hle, hlow, hupp, hb⟩) hi h₁.pos h₂ hp hk (by positivity : 0 < e^2/2) hδ
    hk' hsmall hmix hpop
  refine ⟨C, Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2*(L*V)), ?_⟩
  · rw [mul_comm C.card]
    exact hlo.trans hCc
  · exact fun z hz => ⟨(hC z hz).1, (hC z hz).2.trans hhi⟩

/-- Quantitative transfer at a fixed scale. -/
theorem transfer {a u r : ℕ} (ha : 1000000 ≤ a) (hu : 10*(a+16)*(a+3) ≤ u)
    (hr : 12288 ≤ r) :
    ∀ᶠ n : ℕ in atTop, SmoothShifts a u n →
      let d := 3*a+20
      let k := r.factorial * n^d
      ∃ C : Finset ℕ, n^((u-(d+10))*k) ≤ C.card ∧
        ∀ z ∈ C, IsCarmichael z ∧ z ≤ n^((u+1)*k) := by
  have ha1 : 1 ≤ a := by omega
  have hu' : a+3 ≤ u := (Nat.le_mul_of_pos_left _ (by positivity)).trans hu
  filter_upwards [transfer_aux ha hu hr, eventually_ge_atTop 2] with n h hn
  rintro ⟨P,hN,hP⟩ d k
  obtain ⟨L, hX, hLmax, hsupp, hpow, hdvd⟩ := factorial_modulus ha1 hn hu'
  have hcount : L.primeFactors.card ≤ 2*n^a := by
    rw [hsupp, Nat.primesLE_eq_filter_Ioc_zero]
    exact (card_filter_le ..).trans (by simp; omega)
  apply h 1 d L le_rfl (by omega) (by unfold d; omega) (by simp [d]) (by simpa) hLmax
    (by rw [hsupp]) hcount hpow P (by simpa)
  intro p hp
  obtain ⟨hpr, hle, hshift⟩ := hP p hp
  exact ⟨hpr, by simpa, hdvd _ (Nat.sub_pos_of_lt hpr.one_lt)
      ((Nat.sub_le p 1).trans hle) hshift⟩

/-- Quantitative transfer with a variable prime window. -/
theorem window_transfer {a u r : ℕ} (ha : 1000000 ≤ a) (hu : 10*(a+16)*(a+3) ≤ u)
    (hr : 12288 ≤ r) :
    ∀ᶠ n : ℕ in atTop, PrimeWindow u n →
      let d := 3*a+22
      let k := r.factorial * n^d
      ∃ C : Finset ℕ, n^((u-(d+10))*k) ≤ C.card ∧
        ∀ z ∈ C, IsCarmichael z ∧ z ≤ n^((u+1)*k) := by
  filter_upwards [transfer_aux ha hu hr, eventually_ge_atTop 64] with n h hn
  rintro ⟨R,w,hR,hR',hw,hw',P,hN,hP⟩ d k
  obtain ⟨L, hdiv, hX, hLmax, hsupp, hcount, hpow⟩ :=
    window_modulus (by omega : 10 ≤ a) hn hu hR hR'
  have hwd : n^(3*a+20)*w ≤ n^d := by
    have hle : w ≤ n^2 := by rw [sq]; exact hw'.trans (Nat.mul_le_mul_right _ (by omega))
    exact (Nat.mul_le_mul_left _ hle).trans (by rw [← pow_add])
  apply h w d L hw hw' le_rfl hwd
    ((Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hw')).trans hX)
    hLmax hsupp hcount hpow P hN
  intro p hp
  obtain ⟨hpr, hle, hd⟩ := hP p hp
  exact ⟨hpr, hle, hd.trans hdiv⟩

/-- It suffices to find smooth shifted primes at arbitrarily large fixed ratios
of the size exponent to the smoothness exponent. -/
theorem carmichael_of_smooth_shifts {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ u : ℕ, M ≤ u ∧ ∀ᶠ n in atTop, SmoothShifts a u n) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 12288 ≤ r := ⟨12288, le_rfl⟩
  apply counting_asymptotic (3*a+20) r.factorial (by omega) (Nat.factorial_pos r)
  intro M
  obtain ⟨u, hu, hh⟩ := h (max M (10*(a+16)*(a+3)))
  exact ⟨u, (le_max_left ..).trans hu, hh.mp (transfer ha ((le_max_right ..).trans hu) hr)⟩

/-- A variable prime window for each sufficiently high precision suffices. -/
theorem carmichael_of_prime_window
    (h : ∀ M : ℕ, 2 ≤ M → ∀ᶠ n : ℕ in atTop, PrimeWindow M n) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 12288 ≤ r := ⟨12288, le_rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 1000000 ≤ a := ⟨1000000, le_rfl⟩
  apply counting_asymptotic (3*a+22) r.factorial (by omega) (Nat.factorial_pos r)
  intro M
  let u := max M (10*(a+16)*(a+3))
  have hu : 10*(a+16)*(a+3) ≤ u := le_max_right ..
  have hu' : a+3 ≤ u := (Nat.le_mul_of_pos_left _ (by positivity)).trans hu
  exact ⟨u, le_max_left .., (h u (by omega)).mp (window_transfer ha hu hr)⟩

end Erdos1057
