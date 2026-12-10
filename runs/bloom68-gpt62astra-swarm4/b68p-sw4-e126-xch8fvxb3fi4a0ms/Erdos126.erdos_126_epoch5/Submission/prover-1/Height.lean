import FormalConjecturesUtil

/-!
# Projective heights of positive integers

The pair height `pairHt x y` is the maximum of numerator and denominator of `x/y`
in lowest terms. When all restricted sums have prime factors in a set `S`,
a bound on the projective diameter of a set also controls its largest entry
once we cancel its overall gcd.
-/

namespace Erdos126

/-- Multiplicative height of a pair of natural numbers. -/
def pairHt (a b : ℕ) : ℕ := max a b / a.gcd b

private theorem gcd_dvd_max (a b : ℕ) : a.gcd b ∣ max a b :=
  (le_total a b).elim (fun h => (max_eq_right h).symm ▸ Nat.gcd_dvd_right a b)
    (fun h => (max_eq_left h).symm ▸ Nat.gcd_dvd_left a b)

theorem pairHt_mul_gcd (a b : ℕ) : pairHt a b * a.gcd b = max a b :=
  Nat.div_mul_cancel (gcd_dvd_max _ _)

theorem pairHt_comm (a b : ℕ) : pairHt a b = pairHt b a := by
  simp only [pairHt, max_comm a b, Nat.gcd_comm a b]

theorem pairHt_pos {a b : ℕ} (ha : 0 < a) : 0 < pairHt a b := by
  have ht := lt_of_lt_of_le ha (le_max_left a b)
  exact Nat.div_pos (Nat.le_of_dvd ht (gcd_dvd_max a b)) (Nat.gcd_pos_of_pos_left _ ha)

private theorem gcd_mul_gcd_le (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a.gcd b * b.gcd c ≤ b * a.gcd c := by
  have h₁ : (a.gcd b).lcm (b.gcd c) ∣ b :=
    Nat.lcm_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have h₂ : (a.gcd b).gcd (b.gcd c) ∣ a.gcd c :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
      ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
  rw [← Nat.lcm_mul_gcd]
  exact Nat.mul_le_mul (Nat.le_of_dvd hb h₁) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left c ha) h₂)

theorem pairHt_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    pairHt a c ≤ pairHt a b * pairHt b c := by
  have hx : max a c * b ≤ max a b * max b c := by
    rcases le_total c a with h | h
    · rw [max_eq_left h]; exact Nat.mul_le_mul (le_max_left ..) (le_max_left ..)
    · rw [max_eq_right h, mul_comm c b]; exact Nat.mul_le_mul (le_max_right ..) (le_max_right ..)
  have hp : 0 < (a.gcd b * b.gcd c) * a.gcd c :=
    mul_pos (mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb))
      (Nat.gcd_pos_of_pos_left _ ha)
  apply Nat.le_of_mul_le_mul_right (c := (a.gcd b * b.gcd c) * a.gcd c) _ hp
  calc
    pairHt a c * (a.gcd b * b.gcd c * a.gcd c) = pairHt a c * a.gcd c * (a.gcd b * b.gcd c) := by ac_rfl
    _ = max a c * (a.gcd b * b.gcd c) := by rw [pairHt_mul_gcd]
    _ ≤ max a c * (b * a.gcd c) := Nat.mul_le_mul_left _ (gcd_mul_gcd_le a b c ha hb)
    _ ≤ max a b * max b c * a.gcd c := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hx
    _ = _ := by rw [← pairHt_mul_gcd a b, ← pairHt_mul_gcd b c]; ac_rfl

/-- Cancelling a common divisor does not change the reduced numerator. -/
private theorem numerator_div_gcd (a b g : ℕ) (hg : 0 < g) (ha : g ∣ a) (hb : g ∣ b) :
    (a / g) / (a / g).gcd (b / g) = a / a.gcd b := by
  rw [← Nat.mul_div_mul_left _ _ hg, Nat.mul_div_cancel' ha,
    ← Nat.gcd_mul_left, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]

/-- Each member after cancelling the common gcd is bounded by the `(card S + 1)`st
power of any projective diameter bound. -/
theorem normalized_member_le (A S : Finset ℕ) (D : ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hsm : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x + y).primeFactors ⊆ S)
    (hD : ∀ x ∈ A, ∀ y ∈ A, pairHt x y ≤ D) (a : ℕ) (ha : a ∈ A) :
    a / A.gcd id ≤ D ^ (S.card + 1) := by
  classical
  let g := A.gcd id
  have hg_div (x : ℕ) (hx : x ∈ A) : g ∣ x := Finset.gcd_dvd hx
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hg_div a ha) (hpos a ha)
  have hDpos := (pairHt_pos (b := a) (hpos a ha)).trans_le (hD a ha a ha)
  have hav_pos (x : ℕ) (hx : x ∈ A) : 0 < x / g :=
    Nat.div_pos (Nat.le_of_dvd (hpos x hx) (hg_div x hx)) hg
  have quotient_le (b : ℕ) (hb : b ∈ A) :
      (a/g) / (a/g).gcd (b/g) ≤ D := by
    rw [numerator_div_gcd _ _ _ hg (hg_div a ha) (hg_div b hb)]
    exact (Nat.div_le_div_right (le_max_left a b)).trans (hD a ha b hb)
  by_cases ho : ∃ b ∈ A, b ≠ a
  · obtain ⟨b, hb, hba⟩ := ho
    let K := (a / g).gcd (b / g)
    have hK₁ : K ∣ a/g := Nat.gcd_dvd_left ..
    have hK₂ : K ∣ b/g := Nat.gcd_dvd_right ..
    have hKpos : 0 < K := Nat.gcd_pos_of_pos_left _ (hav_pos a ha)
    have hKs : K.primeFactors ⊆ S := by
      apply Finset.Subset.trans _ (hsm a ha b hb hba.symm)
      apply Nat.primeFactors_mono _ (by have := hpos a ha; omega)
      exact Nat.dvd_add (hK₁.trans (Nat.div_dvd_of_dvd (hg_div a ha)))
        (hK₂.trans (Nat.div_dvd_of_dvd (hg_div b hb)))
    have hpow (p : ℕ) (hpK : p ∈ K.primeFactors) : p ^ K.factorization p ≤ D := by
      have hp := Nat.prime_of_mem_primeFactors hpK
      have hexd : ∃ w ∈ A, ¬p ∣ w/g := by
        by_contra! hc
        have hd : p ∣ A.gcd (fun w => w/g) := Finset.dvd_gcd hc
        rw [show A.gcd (fun w => w/g) = 1 from Finset.gcd_div_id_eq_one ha (hpos a ha).ne'] at hd
        exact hp.not_dvd_one hd
      obtain ⟨w, hw, hnw⟩ := hexd
      let k := (a/g).gcd (w/g)
      have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr (fun h => hnw (h.trans (Nat.gcd_dvd_right ..)))
      have hd : p ^ K.factorization p ∣ (a/g)/k := by
        apply (hcop.pow_left _).dvd_of_dvd_mul_right
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left (a/g) (w/g))]
        exact ((hp.pow_dvd_iff_le_factorization hKpos.ne').2 le_rfl).trans hK₁
      exact (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (hav_pos a ha) (Nat.gcd_dvd_left ..))
        (Nat.gcd_pos_of_pos_left _ (hav_pos a ha))) hd).trans (quotient_le w hw)
    have hKle : K ≤ D ^ S.card := calc
      K = ∏ p ∈ K.primeFactors, p ^ K.factorization p := Nat.prod_primeFactors_pow_factorization hKpos.ne'
      _ ≤ ∏ _ ∈ K.primeFactors, D := Finset.prod_le_prod' hpow
      _ = D ^ K.primeFactors.card := by simp
      _ ≤ D ^ S.card := Nat.pow_le_pow_right hDpos (Finset.card_le_card hKs)
    calc
      a / g = K * ((a/g) / K) := (Nat.mul_div_cancel' hK₁).symm
      _ ≤ D^S.card * D := Nat.mul_le_mul hKle (quotient_le b hb)
      _ = _ := (pow_succ _ _).symm
  · have hall : A = {a} := Finset.ext (fun x => by simpa using ⟨fun hx => by_contra fun hn => ho ⟨x,hx,hn⟩,
        fun h : x = a => h ▸ ha⟩)
    rw [hall]; simp [Nat.div_self (hpos a ha)]
    exact Nat.one_le_pow _ _ hDpos

/-- An anchor inequality controls the number of members near any fixed member in
projective height. Each extra application of the diameter bound costs only
another power of `S.card + 1`. -/
theorem few_near_of_anchor (A S : Finset ℕ) (H a : ℕ)
    (hpos : ∀ x ∈ A, 0 < x)
    (hsm : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x + y).primeFactors ⊆ S)
    (hgcd : A.gcd id = 1) (hH : H ∈ A) (ha : a ∈ A)
    (hanc : ∀ (T : Finset ℕ) (L : ℕ), T ⊆ A → S.card < T.card →
      (∀ t ∈ T, t / T.gcd id ≤ L) →
      ∀ b ∈ A, pairHt b (T.gcd id) ≤ L ^ (S.card + 1)) :
    (A.filter (fun b => (4 * (S.card : ℝ) + 4)^3 *
      Real.log ((max a b / a.gcd b : ℕ) : ℝ) < Real.log H)).card ≤ S.card := by
  classical
  let T := A.filter (fun b => (4 * (S.card : ℝ) + 4)^3 *
      Real.log (pairHt a b) < Real.log H)
  change T.card ≤ S.card
  by_contra! hc
  have hT : T ⊆ A := Finset.filter_subset _ _
  have hTne : T.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hc)
  let heights := T.image (pairHt a)
  have hne : heights.Nonempty := hTne.image _
  let M := heights.max' hne
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (heights.max'_mem hne)
  have huM : pairHt a u = M := he
  have hMpos : 0 < M := huM ▸ pairHt_pos (hpos a ha)
  have hM (b : ℕ) (hb : b ∈ T) : pairHt a b ≤ M :=
    heights.le_max' _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  let L := (M^2)^(S.card+1)
  have hTbound (b : ℕ) (hb : b ∈ T) : b / T.gcd id ≤ L := by
    refine normalized_member_le T S _ (fun x hx => hpos x (hT hx))
      (fun x hx y hy => hsm x (hT hx) y (hT hy)) ?_ _ hb
    intro x hx y hy
    calc
      pairHt x y ≤ pairHt x a * pairHt a y := pairHt_triangle (hpos x (hT hx)) (hpos a ha)
      _ ≤ M^2 := by simpa [pow_two, pairHt_comm x a] using Nat.mul_le_mul (hM x hx) (hM y hy)
  let g := T.gcd id
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (show g ∣ u from Finset.gcd_dvd hu) (hpos u (hT hu))
  have hbnd (b : ℕ) (hb : b ∈ A) : pairHt b g ≤ L^(S.card+1) := hanc _ _ hT hc hTbound _ hb
  have hbigD (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
      pairHt x y ≤ (L ^ (S.card + 1)) ^ 2 := calc
    pairHt x y ≤ pairHt x g * pairHt g y := pairHt_triangle (hpos x hx) hg
    _ ≤ _ := by simpa [pow_two, pairHt_comm g y] using Nat.mul_le_mul (hbnd x hx) (hbnd y hy)
  have hh := normalized_member_le A S _ hpos hsm hbigD _ hH
  rw [hgcd, Nat.div_one] at hh
  dsimp only [L] at hh
  simp only [← pow_mul] at hh
  have hD : 2*(S.card+1)*(S.card+1)*2*(S.card+1) ≤ (4*S.card+4)^3 := by
    ring_nf
    omega
  have hmax : H ≤ M ^ ((4*S.card+4)^3) := hh.trans (Nat.pow_le_pow_right hMpos hD)
  have hlog := Real.log_le_log (show 0 < (H : ℝ) by exact_mod_cast hpos H hH)
    (show (H : ℝ) ≤ (M : ℝ)^((4*S.card+4)^3) by exact_mod_cast hmax)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact (not_lt_of_ge hlog) (huM ▸ (Finset.mem_filter.mp hu).2)

end Erdos126
