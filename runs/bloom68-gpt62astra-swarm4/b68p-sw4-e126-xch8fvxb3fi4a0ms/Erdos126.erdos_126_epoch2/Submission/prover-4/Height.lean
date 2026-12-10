import FormalConjecturesUtil

/-! # Heights of reduced ratios and normalization of finite sets -/

namespace Erdos126

/-- The logarithmic multiplicative height of `a / b` for positive `a,b`. -/
noncomputable def pdist (a b : ℕ) : ℝ :=
  Real.log ((max a b : ℕ) : ℝ) - Real.log (Nat.gcd a b)

theorem pdist_comm (a b : ℕ) : pdist a b = pdist b a := by
  simp only [pdist, max_comm a b, Nat.gcd_comm a b]

@[simp] theorem pdist_self (a : ℕ) : pdist a a = 0 := by simp [pdist]

private theorem log_add_log_le {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hle : a*b ≤ c*d) :
    Real.log a + Real.log b ≤ Real.log c + Real.log d := by
  rw [← Real.log_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0),
    ← Real.log_mul (by positivity : (c : ℝ) ≠ 0) (by positivity : (d : ℝ) ≠ 0)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hle)

theorem pdist_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pdist a c ≤ pdist a b + pdist b c := by
  have hmax : max a c * b ≤ max a b * max b c := by
    rcases le_total a c with h | h
    · rw [max_eq_right h, mul_comm c b]
      exact Nat.mul_le_mul (le_max_right a b) (le_max_right b c)
    · rw [max_eq_left h]
      exact Nat.mul_le_mul (le_max_left a b) (le_max_left b c)
  have hdvd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    refine Nat.dvd_gcd ?_ ?_
    · rw [mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hm := log_add_log_le (ha.trans_le (le_max_left a c)) hb
    (ha.trans_le (le_max_left a b)) (hc.trans_le (le_max_right b c)) hmax
  have hg := log_add_log_le (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_pos_of_pos_left c hb)
    hb (Nat.gcd_pos_of_pos_left c ha)
    (Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha)) hdvd)
  unfold pdist
  linarith

private theorem log_div_gcd_le {a b : ℕ} (ha : 0 < a) :
    Real.log ((a / a.gcd b : ℕ) : ℝ) ≤ pdist a b := by
  have hg : 0 < (a.gcd b : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  rw [pdist, Nat.cast_div (Nat.gcd_dvd_left a b) hg.ne', Real.log_div (by positivity) hg.ne']
  exact sub_le_sub_right (Real.log_le_log (by positivity) (by exact_mod_cast le_max_left a b)) _

theorem log_two_le_pdist {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ pdist a b := by
  wlog hlt : b < a generalizing a b
  · rw [pdist_comm]; exact this hb ha (Ne.symm hab) (by omega)
  have hgap : a.gcd b < a := (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)).trans_lt hlt
  have h2 : 2 ≤ a / a.gcd b := by
    have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    by_contra! hlt
    interval_cases e : a / a.gcd b <;> simp_all
  exact le_trans (Real.log_le_log (by norm_num) (by exact_mod_cast h2)) (log_div_gcd_le ha)

/-- For a set with no common divisor, each prime-power part of the gcd of a pair
is bounded by the maximum height of a ratio. This controls the ordinary height. -/
theorem log_height_le (A S : Finset ℕ) (D : ℝ) (hcard : 1 < A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hnorm : A.gcd id = 1)
    (hsm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD : ∀ a ∈ A, ∀ b ∈ A, pdist a b ≤ D) {x : ℕ} (hx : x ∈ A) :
    Real.log x ≤ (S.card + 1 : ℝ) * D := by
  classical
  have hxpos := hpos x hx
  have hD0 : 0 ≤ D := by simpa using hD x hx x hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ A, x ≠ y := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    by_cases h : x = a
    · exact ⟨b, hb, h ▸ hab⟩
    · exact ⟨a, ha, h⟩
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hxpos
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgs : g.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.dvd_add hgx (Nat.gcd_dvd_right x y)) (by omega)).trans
      (hsm x hx y hy hxy)
  have hval (p : ℕ) (hp : p ∈ g.primeFactors) : (g.factorization p : ℝ) * Real.log p ≤ D := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨z, hz, hzp⟩ : ∃ z ∈ A, ¬ p ∣ z := by
      by_contra! hall
      have h := @Finset.dvd_gcd _ _ _ _ A id p hall
      rw [hnorm] at h
      exact hprime.not_dvd_one h
    let e := x.gcd z
    have he : 0 < e := Nat.gcd_pos_of_pos_left z hxpos
    have hex : e ∣ x := Nat.gcd_dvd_left x z
    have hxquot : 0 < x / e := Nat.div_pos (Nat.le_of_dvd hxpos hex) he
    have hep : ¬ p ∣ e := fun hp' => hzp (dvd_trans hp' (Nat.gcd_dvd_right x z))
    have hdiv : p ^ g.factorization p ∣ x / e := by
      apply (hprime.pow_dvd_iff_le_factorization hxquot.ne').2
      rw [Nat.factorization_div hex, Finsupp.tsub_apply, Nat.factorization_eq_zero_of_not_dvd hep,
        tsub_zero]
      exact (Nat.factorization_le_iff_dvd hg.ne' hxpos.ne').2 hgx p
    calc
      (g.factorization p : ℝ) * Real.log p = Real.log ((p ^ g.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      _ ≤ Real.log ((x / e : ℕ) : ℝ) := Real.log_le_log
        (by exact_mod_cast pow_pos hprime.pos _) (by exact_mod_cast Nat.le_of_dvd hxquot hdiv)
      _ ≤ pdist x z := log_div_gcd_le hxpos
      _ ≤ D := hD x hx z hz
  have hlog : Real.log g ≤ (S.card : ℝ) * D := by
    calc
      Real.log g = ∑ p ∈ g.primeFactors, (g.factorization p : ℝ) * Real.log p :=
        Real.log_nat_eq_sum_factorization g
      _ ≤ ∑ _p ∈ g.primeFactors, D := Finset.sum_le_sum hval
      _ = (g.primeFactors.card : ℝ) * D := by simp
      _ ≤ (S.card : ℝ) * D := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hgs) hD0
  have hlogx : Real.log x - Real.log g ≤ D := by
    calc
      _ ≤ pdist x y := sub_le_sub_right
        (Real.log_le_log (by positivity) (by exact_mod_cast le_max_left x y)) _
      _ ≤ D := hD x hx y hy
  linarith

theorem normalize_set (A S : Finset ℕ) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a)
    (hsm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∃ B : Finset ℕ, B.card = A.card ∧ (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x + y).primeFactors ⊆ S) := by
  obtain ⟨a, ha⟩ := hne
  let d := A.gcd id
  have hd (x : ℕ) (hx : x ∈ A) : d ∣ x := Finset.gcd_dvd (f := id) hx
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (hd a ha) (hpos a ha)
  refine ⟨A.image (fun x ↦ x / d), Finset.card_image_of_injOn ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (Nat.div_left_inj (hd x hx) (hd y hy)).mp hxy
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.div_pos (Nat.le_of_dvd (hpos y hy) (hd y hy)) hd₀
  · rw [← Finset.gcd_eq_gcd_image]
    exact Finset.gcd_div_id_eq_one ha (hpos a ha).ne'
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hdiv : u / d + v / d ∣ u + v := by
      use d
      rw [add_mul, Nat.div_mul_cancel (hd u hu), Nat.div_mul_cancel (hd v hv)]
    exact (Nat.primeFactors_mono hdiv (by have := hpos u hu; omega)).trans
      (hsm u hu v hv fun huv ↦ hxy (congrArg (· / d) huv))

end Erdos126
