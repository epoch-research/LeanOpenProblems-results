import Submission.E773.Laws

/-! The square-Sidon upper bound for the Gaussian quartic and its use against a density law. -/

namespace E773
namespace Sidon29
open Finset

lemma D_spin (a b : Ang) : D (spin a b) = D a * D b := by
  simp only [D, spin, sq_abs]; ring

private lemma ne_square_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (r : ℕ) : p * q ≠ r^2 := by
  intro h
  have hpd : p ∣ r := hp.dvd_of_dvd_pow (h ▸ dvd_mul_right p q)
  obtain ⟨k, rfl⟩ := hpd
  have h' : p * q = p * (p * k^2) := by rw [h]; ring
  have heq := Nat.eq_of_mul_eq_mul_left hp.pos h'
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨k^2, heq⟩)

lemma angle_bounds {l : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles) :
    a.2 ≠ 0 ∧ a.1 ≠ a.2 ∧ D a ≤ (height l : ℤ) := by
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨hu,hv⟩,hne⟩ : (u ∈ B.reps ∧ v ∈ B.reps) ∧ u ≠ v := by simpa using huv
  have hn₁ : 0 ≤ D u := by dsimp [D]; positivity
  have hn₂ : 0 ≤ D v := by dsimp [D]; positivity
  have h₁ := B.prime u hu
  have h₂ := B.prime v hv
  obtain ⟨huy,hux⟩ := B.octant u hu
  obtain ⟨hvy,hvx⟩ := B.octant v hv
  constructor
  · intro hzero
    have hspin := D_spin u v
    change (spin u v).1^2+(spin u v).2^2 = _ at hspin
    rw [hzero, zero_pow (by decide : 2 ≠ 0), add_zero] at hspin
    have hpos : 0 ≤ (spin u v).1 := by
      change 0 ≤ u.1*v.1+u.2*v.2
      exact add_nonneg (mul_nonneg (huy.trans hux).le (hvy.trans hvx).le) (mul_nonneg huy.le hvy.le)
    apply ne_square_prime_product h₁ h₂ (r := (spin u v).1.toNat) _ ?_
    · intro h
      exact hne (B.norm_inj _ hu _ hv (by omega))
    · zify
      simpa only [Int.toNat_of_nonneg hn₁, Int.toNat_of_nonneg hn₂, Int.toNat_of_nonneg hpos]
        using hspin.symm
  constructor
  · change u.1*v.1+u.2*v.2 ≠ |u.2*v.1-u.1*v.2|
    apply ne_of_gt
    apply abs_lt.mpr
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hvx) (huy.trans hux), mul_pos huy (hvy.trans hvx), mul_pos huy hvy]
    · nlinarith [mul_pos (sub_pos.mpr hux) (hvy.trans hvx), mul_pos (huy.trans hux) hvy, mul_pos huy hvy]
  · rw [D_spin]
    calc D u * D v ≤ (short l : ℤ) * (short l : ℤ) := by
               exact mul_le_mul (B.band u hu).2 (B.band v hv).2 hn₂ (by positivity)
         _ = _ := by simp only [short, height, Nat.cast_pow]; ring

/-- Positive integer roots of a finite set of square values in `Icc 1 N`. -/
def roots (A : Finset ℕ) : Finset ℤ := A.image (fun n => (n.sqrt:ℤ))

abbrev squares (N : ℕ) := (Icc 1 N).image (fun n : ℕ => n^2)

private lemma roots_data {N : ℕ} {A : Finset ℕ} (hA : A ⊆ squares N) :
    roots A ⊆ pos N ∧ (∀ n ∈ roots A, n.toNat ^ 2 ∈ A) ∧ (roots A).card = A.card := by
  have hs {m : ℕ} (hm : m ∈ A) : m.sqrt ∈ Icc 1 N ∧ m.sqrt^2 = m := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (hA hm)
    simpa [Nat.sqrt_eq'] using hn
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    have hn := mem_Icc.mp (hs hm).1
    apply mem_Icc.mpr
    exact_mod_cast hn
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    simpa only [Int.toNat_natCast, (hs hm).2] using hm
  · apply card_image_of_injOn
    intro m hm n hn he
    have h : m.sqrt = n.sqrt := Int.natCast_inj.mp he
    rw [← (hs hm).2, ← (hs hn).2, h]

def ind (R : Finset ℤ) (n : ℤ) : ℝ := if n ∈ R then 1 else 0

lemma ind_supp {N : ℕ} {R : Finset ℤ} (hR : R ⊆ pos N) : supp (pos N) (ind R) := by
  exact fun n hn => if_neg (fun h => hn (hR h))

lemma ind_bdd (R : Finset ℤ) (n : ℤ) : |ind R n| ≤ 1 := by
  by_cases h : n ∈ R <;> simp [ind,h]

lemma mean_ind {N : ℕ} {R : Finset ℤ} (hR : R ⊆ pos N) : mean N (ind R) = R.card / (N:ℝ) := by
  have hRB : R ⊆ box N := fun n hn => by
    obtain ⟨hh₁,hh₂⟩ := mem_Icc.mp (hR hn)
    exact mem_Icc.mpr ⟨by omega,hh₂⟩
  have h : (box N).filter (· ∈ R) = R := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hRB h)
  simp only [mean, ind, Finset.sum_boole, h]

/-- With square-Sidon root values, every nonzero positive-sector tuple is on `x=y`. -/
lemma diagonal_of_sidon {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) {a : Ang}
    (he : a.2 ≠ 0) (hde : a.1 ≠ a.2) (x y : ℤ)
    (h₁ : 0 ≤ L₁ a (x,y)) (h₂ : 0 ≤ L₂ a (x,y))
    (h₃ : 0 < L₃ a (x,y)) (h₄ : 0 < L₄ a (x,y))
    (s₁ : (L₁ a (x,y)).toNat^2 ∈ A) (s₂ : (L₂ a (x,y)).toNat^2 ∈ A)
    (s₃ : (L₃ a (x,y)).toNat^2 ∈ A) (s₄ : (L₄ a (x,y)).toNat^2 ∈ A) : x = y := by
  have heq := norm_eq a (x,y)
  have hnat : (L₁ a (x,y)).toNat^2 + (L₄ a (x,y)).toNat^2 =
      (L₂ a (x,y)).toNat^2 + (L₃ a (x,y)).toNat^2 := by
    zify
    simpa only [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂, Int.toNat_of_nonneg h₃.le,
      Int.toNat_of_nonneg h₄.le] using heq
  rcases hs _ s₁ _ s₂ _ s₄ _ s₃ hnat with h | h
  · have hh : (L₁ a (x,y)).toNat = (L₂ a (x,y)).toNat := by nlinarith [h.1]
    have hb : a.2 * y = 0 := by
      have hh' : L₁ a (x,y) = L₂ a (x,y) := by omega
      dsimp [L₁,L₂] at hh'; linarith
    obtain rfl : y = 0 := (mul_eq_zero.mp hb).resolve_left he
    simp [L₃,L₄] at h₃ h₄
    omega
  · have hh : (L₁ a (x,y)).toNat = (L₃ a (x,y)).toNat := by nlinarith [h.1]
    have hh' : L₁ a (x,y) = L₃ a (x,y) := by omega
    have hx : (a.1-a.2)*(x-y) = 0 := by dsimp [L₁,L₃] at hh'; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hde))

/-- A simultaneous collision in four positive roots has at most one ordinate for each abscissa. -/
theorem sidon_form_le {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ squares N)
    (hs : IsSidon (A : Set ℕ)) {a : Ang} (he : a.2 ≠ 0) (hde : a.1 ≠ a.2) :
    form N a (ind (roots A)) (ind (roots A)) (ind (roots A)) (ind (roots A)) ≤
      3 * (D a : ℝ) / N := by
  obtain ⟨hp, hm, _⟩ := roots_data hA
  let f := ind (roots A)
  have hpos {z : ℤ} (h : z ∈ roots A) : 0 < z := (mem_Icc.mp (hp h)).1
  have hpt (x y : ℤ) :
      f (L₁ a (x,y)) * f (L₂ a (x,y)) * f (L₃ a (x,y)) * f (L₄ a (x,y)) ≤
      if x=y then 1 else 0 := by
    by_cases h₁ : L₁ a (x,y) ∈ roots A
    case neg => simp [f,ind,h₁]; positivity
    by_cases h₂ : L₂ a (x,y) ∈ roots A
    case neg => simp [f,ind,h₂]; positivity
    by_cases h₃ : L₃ a (x,y) ∈ roots A
    case neg => simp [f,ind,h₃]; positivity
    by_cases h₄ : L₄ a (x,y) ∈ roots A
    case neg => simp [f,ind,h₄]; positivity
    have hxy := diagonal_of_sidon hs he hde x y (hpos h₁).le (hpos h₂).le (hpos h₃) (hpos h₄)
      (hm _ h₁) (hm _ h₂) (hm _ h₃) (hm _ h₄)
    rw [if_pos hxy]
    simp [f,ind,h₁,h₂,h₃,h₄]
  have hrow (x : ℤ) (hx : x ∈ box N) :
      (∑ y ∈ box N, f (L₁ a (x,y)) * f (L₂ a (x,y)) * f (L₃ a (x,y)) * f (L₄ a (x,y))) ≤
        1 := calc
    _ ≤ ∑ y ∈ box N, (if x=y then 1 else (0:ℝ)) := sum_le_sum (fun y _ => hpt x y)
    _ = 1 := by simp [hx]
  have hb : (box N).card ≤ 3*N := by simp [box,Int.card_Icc]; omega
  have hD : 0 ≤ (D a : ℝ) := by exact_mod_cast (show 0 ≤ D a by dsimp [D]; positivity)
  have hnpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  unfold form
  calc
    _ ≤ (D a : ℝ) / (N:ℝ)^2 * (∑ x ∈ box N, (1:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum hrow) (div_nonneg hD (sq_nonneg _))
    _ ≤ (D a : ℝ) / (N:ℝ)^2 * (3*N) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (div_nonneg hD (sq_nonneg _))
    _ = _ := by field_simp

/-- The Sidon side of the averaged correlation estimate, including an empty band. -/
theorem sidon_avg_le {l N : ℕ} (B : PrimeBand l) (hN : 1 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ squares N) (hs : IsSidon (A : Set ℕ)) :
    avg B.angles (fun a => form N a (ind (roots A)) (ind (roots A)) (ind (roots A))
      (ind (roots A))) ≤ 3 * (height l : ℝ) / N := by
  unfold avg
  by_cases h : B.angles.card = 0
  · simp [h]; positivity
  have hpos : 0 < (B.angles.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  apply (div_le_iff₀ hpos).mpr
  rw [← nsmul_eq_mul', ← sum_const]
  apply sum_le_sum
  intro a ha
  obtain ⟨he,hde,hD⟩ := angle_bounds B ha
  apply (sidon_form_le hN hA hs he hde).trans
  gcongr
  exact_mod_cast hD


/-- Choose the largest admissible endpoint, and control the loss from its successor. -/
theorem exists_endpoint_parameter {E l J : ℕ} (hJ : 2 ≤ J) (hJl : J ^ (E + 1) ≤ l) :
    ∃ K : ℕ, J ≤ K ∧ 2 ≤ K ∧ K ≤ l ∧ K ^ E ≤ l ∧ K ^ (E + 1) ≤ l ∧
      l < (K + 1) ^ (E + 1) ∧ (K + 1) ^ (E + 1) ≤ K ^ (2 * (E + 1)) ∧
      l ^ 100000 ≤ K ^ (200000 * (E + 1)) := by
  let P (x : ℕ) := x ^ (E + 1) ≤ l
  let K := Nat.findGreatest P l
  have hbound : J ≤ l := (Nat.le_pow (Nat.succ_pos E)).trans hJl
  have hJK : J ≤ K := Nat.le_findGreatest (P := P) hbound hJl
  have hK2 : 2 ≤ K := hJ.trans hJK
  have hKl : K ≤ l := Nat.findGreatest_le (P := P) l
  have hKP : K ^ (E + 1) ≤ l := Nat.findGreatest_spec (P := P) hbound hJl
  have hKE : K ^ E ≤ l :=
    (Nat.pow_le_pow_right (by omega : 0 < K) (Nat.le_succ E)).trans hKP
  have hnext : l < (K + 1) ^ (E + 1) := by
    apply lt_of_not_ge
    intro h
    have hfit : K + 1 ≤ l := (Nat.le_pow (Nat.succ_pos E)).trans h
    exact Nat.not_succ_le_self K (Nat.le_findGreatest (P := P) hfit h)
  have hsq : K + 1 ≤ K ^ 2 := by
    have := Nat.mul_le_mul_right K hK2
    rw [pow_two]
    omega
  have hupper : (K + 1) ^ (E + 1) ≤ K ^ (2 * (E + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hsq _
  refine ⟨K, hJK, hK2, hKl, hKE, hKP, hnext, hupper, ?_⟩
  have he : 200000 * (E + 1) = (2 * (E + 1)) * 100000 := by omega
  rw [he, pow_mul]
  exact pow_le_pow_left' (hnext.le.trans hupper) 100000

/-- The root bound on `n` turns the given lower bound on `m` into one on `m / n`. -/
theorem inv_le_density_of_le_pow {n k T : ℕ} {m : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hnk : n ≤ k ^ T) (hm : (n : ℝ) ^ (1 - 1 / (T : ℝ)) ≤ m) :
    (k : ℝ)⁻¹ ≤ m / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hroot : (n : ℝ) ^ (1 / (T : ℝ)) ≤ (k : ℝ) := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos hn'.le hk'.le hT', Real.rpow_natCast]
    exact_mod_cast hnk
  rw [Real.rpow_sub hn', Real.rpow_one] at hm
  apply (le_div_iff₀ hn').mpr
  calc
    (k : ℝ)⁻¹ * (n : ℝ) = (n : ℝ) / k := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ (n : ℝ) / (n : ℝ) ^ (1 / (T : ℝ)) :=
      div_le_div_of_nonneg_left hn'.le (Real.rpow_pos_of_pos hn' _) hroot
    _ ≤ m := hm

/-- The error quotient is taken in `ℝ`, with both its natural numerator and denominator cast. -/
theorem endpoint_error_lt_inv_pow_six {l K : ℕ} (hl : 2 ≤ l) (hKl : K ≤ l) (hK : 2 ≤ K) :
    ((3 * l ^ 4 : ℕ) : ℝ) / ((l ^ 100000 : ℕ) : ℝ) < ((K : ℝ)⁻¹) ^ 6 := by
  have hl0 : 0 < l := by omega
  have h3 : 3 < l ^ 2 := lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_left hl 2)
  have hprod : 3 * l ^ 4 * K ^ 6 < l ^ 100000 := calc
    3 * l ^ 4 * K ^ 6 ≤ 3 * l ^ 4 * l ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKl 6)
    _ = 3 * l ^ (4 + 6) := by rw [pow_add, mul_assoc]
    _ < l ^ 2 * l ^ (4 + 6) := Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos hl0)
    _ = l ^ (2 + (4 + 6)) := (pow_add l 2 (4 + 6)).symm
    _ ≤ l ^ 100000 := pow_le_pow_right' hl0 (by decide : 2 + (4 + 6) ≤ 100000)
  have hden : (0 : ℝ) < ↑(l ^ 100000 : ℕ) := Nat.cast_pos.mpr (pow_pos hl0 100000)
  have hKden : (0 : ℝ) < (K : ℝ) ^ 6 := pow_pos (Nat.cast_pos.mpr (by omega : 0 < K)) 6
  rw [inv_pow, inv_eq_one_div]
  apply (div_lt_div_iff₀ hden hKden).mpr
  rw [one_mul]
  exact_mod_cast hprod

/-- No lower-bound assumption on `l` is needed. -/
theorem le_pow_100000 (l : ℕ) : l ≤ l ^ 100000 := by
  have h (d : ℕ) (hd : 0 < d) : l ≤ l ^ d := Nat.le_pow hd
  exact h 100000 (by decide)

/-- In a finite host, the Sidon cardinality supremum is attained. -/
lemma max_sidon_witness (S : Finset ℕ) : ∃ A ⊆ S, IsSidon (A : Set ℕ) ∧
    S.maxSidonSubsetCard = A.card := by
  classical
  let J := S.powerset.filter (fun A : Finset ℕ => IsSidon (A : Set ℕ))
  have hJ : J.Nonempty := ⟨∅, by simp [J, IsSidon]⟩
  obtain ⟨A,hA,hm⟩ := exists_mem_eq_sup J hJ card
  obtain ⟨hsubs,hs⟩ : A ⊆ S ∧ IsSidon (A : Set ℕ) := by simpa [J] using hA
  exact ⟨A,hsubs,hs,hm⟩

end Sidon29

open Sidon29 Filter

/-- The precise finite density statement delivered by the two-stage replacement theorem. -/
def DensityLaw : Prop := ∃ E Kmin : ℕ, ∀ (l K : ℕ) (B : PrimeBand l),
    Kmin ≤ K → Budget l K → B.enough K → K^E ≤ l → ∀ f : RF,
    supp (pos (bigN l)) f → (∀ n, |f n| ≤ 1) → (K:ℝ)⁻¹ ≤ mean (bigN l) f →
    ((K:ℝ)⁻¹)^6 ≤ avg B.angles (fun a => form (bigN l) a f f f f)

/-- The finite correlation lower bound, with just a cofinal supply of good levels, contradicts
near-linear growth of the maximum size of a Sidon subset of the squares. -/
theorem disproof_of_density (htel : DensityLaw) (hsupply : SupplyLaw) :
    ¬ (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) := by
  intro hc
  obtain ⟨E,Kmin,htel⟩ := htel
  let T₀ : ℕ := 200000*(E+1)
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  obtain ⟨Nmin,hlower⟩ := eventually_atTop.mp (hc (1/(T₀:ℝ)) (by positivity))
  obtain ⟨l,hl,J,hJmin,B,hbudget,henough,hscale⟩ := hsupply (E+1) (max Nmin 2) Kmin
  obtain ⟨K,hJK,hK,hKl,hKE,_,_,_,hpow⟩ := exists_endpoint_parameter hbudget.1 hscale
  have hl2 : 2 ≤ l := (le_max_right _ _).trans hl
  have hlN : l ≤ bigN l := le_pow_100000 l
  have hN : 1 ≤ bigN l := by omega
  obtain ⟨A,hA,hs,hmax⟩ := max_sidon_witness (squares (bigN l))
  have hm := hlower (bigN l) ((le_max_left _ _).trans (hl.trans hlN))
  rw [hmax] at hm
  obtain ⟨hpos,_,hcard⟩ := Sidon29.roots_data hA
  let f := ind (roots A)
  have hmass : (K:ℝ)⁻¹ ≤ mean (bigN l) f := by
    rw [show f = ind (roots A) by rfl, mean_ind hpos, hcard]
    exact inv_le_density_of_le_pow hN (by omega) hT₀ hpow hm
  have hlo := htel l K B (hJmin.trans hJK) (hbudget.mono hJK) (B.enough_mono henough hJK)
    hKE f (ind_supp hpos) (ind_bdd _) hmass
  have hup := sidon_avg_le B hN hA hs
  have hstrict : 3 * (height l : ℝ) / (bigN l : ℝ) < ((K:ℝ)⁻¹)^6 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, height, bigN] using endpoint_error_lt_inv_pow_six hl2 hKl hK
  exact (not_lt_of_ge (hlo.trans hup)) hstrict

end E773
