import Submission.ArithmeticDefs

/-!
# A two-stage sieve for affine patterns

First fix the step parameter `t`, keeping its large prime factors of small total
reciprocal weight. For this fixed `t`, sieve the base parameter `k`. A prime
common to two distinct pattern entries must divide `t`, so it suffices to
exclude a further finite set of residue classes in this second sieve.
-/

namespace Erdos172.Avg

namespace Sieve

open Filter Finset

/-! ## Finite unions and selection for the logarithmic mean -/

private lemma bd_const (c : ℝ) : Bd (fun _ ↦ c) := ⟨|c|, fun _ ↦ le_rfl⟩

private lemma bd_add {f g : ℕ → ℝ} (hf : Bd f) (hg : Bd g) : Bd (fun x ↦ f x + g x) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  exact ⟨B+C, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

private lemma bd_unit {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Bd f := by
  refine ⟨1, fun x ↦ ?_⟩
  rw [abs_of_nonneg (hf x).1]
  exact (hf x).2

private lemma mean_sum {A : Type} (s : Finset A) (f : A → ℕ → ℝ) (hf : ∀ a, Bd (f a)) :
    Bd (fun x ↦ ∑ a ∈ s, f a x) ∧ μ (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, μ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨bd_const 0, mu_const 0⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact ⟨bd_add (hf a) ih.1, (mu_add (hf a) ih.1).trans (congrArg (μ (f a) + ·) ih.2)⟩

open Classical in
private noncomputable def flag (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0

private lemma flag_unit (P : ℕ → Prop) (x : ℕ) : 0 ≤ flag P x ∧ flag P x ≤ 1 := by
  unfold flag
  split <;> norm_num

private lemma bd_flag (P : ℕ → Prop) : Bd (flag P) := bd_unit (flag_unit P)

private lemma prob_unit (P : ℕ → Prop) : 0 ≤ prob P ∧ prob P ≤ 1 := by
  constructor
  · exact (mu_const 0).symm.le.trans (mu_mono (bd_const 0) (bd_flag P)
      (.of_forall fun x ↦ (flag_unit P x).1))
  · exact (mu_mono (bd_flag P) (bd_const 1)
      (.of_forall fun x ↦ (flag_unit P x).2)).trans (mu_const 1).le

private lemma prob_eq (P : ℕ → Prop) [DecidablePred P] :
    prob P = μ (fun x ↦ if P x then (1:ℝ) else 0) := by
  unfold prob
  refine congrArg μ (funext fun x ↦ ?_)
  by_cases hx : P x <;> simp [hx]

private lemma prob_mono {P Q : ℕ → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  refine mu_mono (bd_flag P) (bd_flag Q) (.of_forall fun x ↦ ?_)
  by_cases hx : P x
  · simp [hx, h x hx]
  · rw [if_neg hx]
    exact (flag_unit Q x).1

private lemma prob_or (P Q : ℕ → Prop) :
    prob (fun x ↦ P x ∨ Q x) ≤ prob P + prob Q := by
  refine le_trans (mu_mono (bd_flag _) (bd_add (bd_flag P) (bd_flag Q)) ?_)
    (mu_add (bd_flag P) (bd_flag Q)).le
  refine .of_forall fun x ↦ ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [flag, hp, hq]

private lemma prob_cover {A : Type} (s : Finset A) (P : A → ℕ → Prop) {Q : ℕ → Prop}
    (h : ∀ x, Q x → ∃ a ∈ s, P a x) : prob Q ≤ ∑ a ∈ s, prob (P a) := by
  obtain ⟨hb, hsum⟩ := mean_sum s (fun a ↦ flag (P a)) (fun a ↦ bd_flag _)
  refine le_trans (mu_mono (bd_flag Q) hb (.of_forall fun x ↦ ?_)) hsum.le
  have hnn : ∀ a ∈ s, 0 ≤ flag (P a) x := fun a _ ↦ (flag_unit (P a) x).1
  by_cases hx : Q x
  · obtain ⟨a, ha, hax⟩ := h x hx
    refine le_trans ?_ (single_le_sum hnn ha)
    simp [flag, hx, hax]
  · rw [if_neg hx]
    exact sum_nonneg hnn

/-- Discarding the bad event and any fixed initial segment costs at most half
of the guaranteed average. -/
private lemma select {A : Type} [Fintype A] [Nonempty A] {α : ℝ} (hα : 0 < α)
    (f : A → ℕ → ℝ) (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1)
    (hmean : α * Fintype.card A ≤ ∑ a, μ (f a)) {bad : ℕ → Prop}
    (hbad : prob bad < α / 2) (N : ℕ) :
    ∃ x, N < x ∧ ¬bad x ∧ α / 2 * Fintype.card A ≤ ∑ a, f a x := by
  let n : ℝ := Fintype.card A
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hb, hsum⟩ := mean_sum univ f (fun a ↦ bd_unit (hf a))
  have hcost : Bd (fun x ↦ n * flag bad x) := by
    refine ⟨n, fun x ↦ ?_⟩
    rw [abs_mul, abs_of_pos hn, abs_of_nonneg (flag_unit bad x).1]
    exact mul_le_of_le_one_right hn.le (flag_unit bad x).2
  by_contra h
  have hle : μ (fun x ↦ ∑ a, f a x) ≤ μ (fun x ↦ α / 2 * n + n * flag bad x) := by
    apply mu_mono hb (bd_add (bd_const _) hcost)
    filter_upwards [eventually_gt_atTop N] with x hx
    by_cases hx' : bad x
    · rw [flag, if_pos hx', mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      calc
        ∑ a, f a x ≤ ∑ _ : A, (1:ℝ) := sum_le_sum fun a _ ↦ (hf a x).2
        _ = n := by simp [n]
    · rw [flag, if_neg hx', mul_zero, add_zero]
      exact le_of_not_ge fun h' ↦ h ⟨x, hx, hx', h'⟩
  rw [hsum, mu_add (bd_const _) hcost, mu_const, mu_mul n (bd_flag bad)] at hle
  change α * n ≤ _ at hmean
  change μ (flag bad) < α / 2 at hbad
  linarith only [hmean.trans hle, mul_lt_mul_of_pos_left hbad hn]

/-! ## Cost of discarding residue classes -/

private lemma prob_residue {p : ℕ} (hp : 0 < p) (y : ℕ) :
    prob (fun k ↦ k % p = y % p) = (p:ℝ)⁻¹ := by
  rw [prob_eq]
  exact eq_inv_of_mul_eq_one_right ((mu_affine (bd_const 1) hp y).symm.trans (mu_const 1))

/-- The solutions are contained in one residue class, possibly vacuously. -/
private lemma prob_dvd {p D : ℕ} (hp : 0 < p) (hc : p.Coprime D) (c : ℕ) :
    prob (fun k ↦ p ∣ D*k+c) ≤ (p:ℝ)⁻¹ := by
  suffices ∃ y : ℕ, ∀ k, p ∣ D*k+c → k % p = y % p by
    obtain ⟨y, hy⟩ := this
    exact (prob_mono hy).trans (prob_residue hp y).le
  by_cases h : ∃ k, p ∣ D*k+c
  · obtain ⟨y, hy⟩ := h
    refine ⟨y, fun k hk ↦ ?_⟩
    exact Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' c (hk.modEq_zero_nat.trans hy.zero_modEq_nat))
  · exact ⟨0, fun k hk ↦ (h ⟨k, hk⟩).elim⟩

private lemma prob_not_coprime {R D : ℕ} (hR : 0 < R) (hRD : R.Coprime D) (c : ℕ) :
    prob (fun k ↦ ¬(D*k+c).Coprime R) ≤ mass R := by
  calc
    _ ≤ ∑ p ∈ R.primeFactors, prob (fun k ↦ p ∣ D*k+c) := by
      refine prob_cover R.primeFactors (fun p k ↦ p ∣ D*k+c) (fun k hk ↦ ?_)
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := (D*k+c).gcd R) hk
      obtain ⟨hq, hr⟩ := Nat.dvd_gcd_iff.mp hd
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hr, hR.ne'⟩, hq⟩
    _ ≤ mass R := by
      unfold mass
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact prob_dvd hp.pos (hRD.of_dvd_left hd) c

/-- A prime of `t` that can cause a collision, not already excluded by the
modulus `D`. -/
private def Shared (D H t n : ℕ) : Prop :=
  ∃ p ∈ t.primeFactors, H < p ∧ ¬p ∣ D ∧ p ∣ n

private lemma prob_shared (D H t c : ℕ) :
    prob (fun k ↦ Shared D H t (D*k+c)) ≤ tail 1 H t := by
  let s := t.primeFactors.filter fun p ↦ H < p ∧ ¬p ∣ D
  calc
    _ ≤ ∑ p ∈ s, prob (fun k ↦ p ∣ D*k+c) := by
      apply prob_cover s (fun p k ↦ p ∣ D*k+c)
      rintro k ⟨p, hp, hH, hD, hd⟩
      exact ⟨p, mem_filter.mpr ⟨hp, hH, hD⟩, hd⟩
    _ ≤ ∑ p ∈ s, (p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, _, hD⟩ := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact prob_dvd hprime.pos (hprime.coprime_iff_not_dvd.mpr hD) c
    _ ≤ tail 1 H t := by
      rw [tail, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      intro p hp
      obtain ⟨hp, hH, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, hH, (Nat.prime_of_mem_primeFactors hp).not_dvd_one⟩

/-- Enlarge the uniform tail cutoff if necessary to include all pattern indices. -/
private lemma cutoff_above {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ H : ℕ, N ≤ H ∧ ∀ D : ℕ, 0 < D → ∀ c : ℕ,
      prob (fun k ↦ ρ ≤ tail D H (D*k+c)) ≤ ρ := by
  obtain ⟨H, hH⟩ := mu_tail hρ
  refine ⟨max H N, le_max_right _ _, fun D hD c ↦ ?_⟩
  calc
    _ ≤ prob (fun k ↦ ρ ≤ tail D H (D*k+c)) := by
      refine prob_mono fun k hk ↦ hk.trans ?_
      unfold tail
      refine sum_le_sum fun p _ ↦ ?_
      by_cases hp : max H N < p ∧ ¬p ∣ D
      · rw [if_pos hp, if_pos ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩]
      · rw [if_neg hp]
        split <;> positivity
    _ ≤ ρ := by rw [prob_eq]; exact hH D hD c

private def Good (D H t R : ℕ) (ρ : ℝ) (n : ℕ) : Prop :=
  tail D H n < ρ ∧ n.Coprime R ∧ ¬Shared D H t n

private lemma prob_not_good {D H t R : ℕ} {ρ : ℝ} (c : ℕ)
    (hR : 0 < R) (hcop : R.Coprime D) (hmass : mass R ≤ ρ)
    (ht : tail 1 H t < ρ) (hcut : prob (fun k ↦ ρ ≤ tail D H (D*k+c)) ≤ ρ) :
    prob (fun k ↦ ¬Good D H t R ρ (D*k+c)) ≤ ρ + (ρ + ρ) := by
  simp only [Good, not_and_or, not_lt, not_not]
  refine (prob_or _ _).trans (add_le_add hcut ?_)
  exact (prob_or _ _).trans (add_le_add ((prob_not_coprime hR hcop c).trans hmass)
    ((prob_shared D H t c).trans ht.le))

/-! ## Arithmetic of the surviving patterns -/

private lemma large_prime {L H n p : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) (hn : n ≡ 1 [MOD L])
    (hp : p.Prime) (hd : p ∣ n) : H < p ∧ ¬p ∣ L := by
  have hL : ¬p ∣ L := fun h ↦ hp.not_dvd_one ((hn.dvd_iff h).mp hd)
  exact ⟨lt_of_not_ge fun h ↦ hL (hsmall p hp h), hL⟩

/-- Every prime of `n` contributes to the tail or divides `M`. -/
private lemma mass_le {L H M n : ℕ} (hM : 0 < M)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) (hn : n ≡ 1 [MOD L]) :
    mass n ≤ tail (L*M) H n + mass M := by
  have hextra : (∑ p ∈ n.primeFactors, if p ∣ M then (p:ℝ)⁻¹ else 0) ≤ mass M := by
    rw [← sum_filter, mass]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hM.ne'⟩
  refine le_trans ?_ (add_le_add le_rfl hextra)
  rw [mass, tail, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hH, hL⟩ := large_prime hsmall hn hp hd
  by_cases hm : p ∣ M <;> simp [hp.dvd_mul, hH, hL, hm]

/-- A common prime would force the indices to be congruent unless it divides
`t`. But the indices are smaller than the prime, and the latter case was sieved out. -/
private lemma coprime_entries {L M H t b i j : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) (hi : i ≤ H) (hj : j ≤ H) (hij : i ≠ j)
    (ht : 0 < t) (htM : t.Coprime M) (hn : b+L*t*i ≡ 1 [MOD L])
    (hgood : ¬Shared (L*M) H t (b+L*t*i)) : (b+L*t*i).Coprime (b+L*t*j) := by
  refine Nat.coprime_of_dvd fun p hp hpi hpj ↦ ?_
  obtain ⟨hH, hL⟩ := large_prime hsmall hn hp hpi
  have hcL := hp.coprime_iff_not_dvd.mpr hL
  have hpt : p ∣ t := by
    by_contra hpt
    have hc := hcL.mul_right (hp.coprime_iff_not_dvd.mpr hpt)
    have heq : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' b (hpi.modEq_zero_nat.trans hpj.zero_modEq_nat))
    exact hij (heq.eq_of_lt_of_lt (hi.trans_lt hH) (hj.trans_lt hH))
  have hD := hp.coprime_iff_not_dvd.mp (hcL.mul_right (htM.of_dvd_left hpt))
  exact hgood ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, ht.ne'⟩, hH, hD, hpi⟩

/-- One budget pays for both selections and for the final mass bound. -/
private lemma budget {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ} (hn : 0 < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ + ρ ≤ η ∧ ρ + ρ < δ/2 ∧ (n:ℝ) * (ρ + (ρ + ρ)) < δ/2/2 := by
  let ρ := min (η/2) (δ/(24*n))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hmul : ρ * (24*n) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · linarith only [show ρ ≤ η/2 from min_le_left _ _]
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    linarith only [hρ, hmul, mul_le_mul_of_nonneg_left hn' hρ.le]
  · linarith only [hmul, hδ]

end Sieve

open Sieve Finset

open Classical in
theorem sieve (A : Type) [Fintype A] [Nonempty A] (e : A → ℕ) (he : Function.Injective e)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℕ,
    ∀ (L M R r h : ℕ), 0 < L → 0 < M → 0 < R → (∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) →
      Nat.ModEq L r 1 → R.Coprime (L*M) → mass M ≤ ρ → mass R ≤ ρ →
      ∀ f : A → ℕ → Prop,
        δ * Fintype.card A ≤ ∑ a : A,
          μ (fun t ↦ prob (fun k ↦ f a (r + L * (M*k + (h+e a)*t)))) →
        ∃ b s : ℕ,
          (∀ a, Clean L η (b+s*e a) ∧ Nat.Coprime (b+s*e a) R) ∧
          (∀ a a', a ≠ a' → Nat.Coprime (b+s*e a) (b+s*e a')) ∧
          (δ/4) * Fintype.card A ≤
            ∑ a : A, if f a (b+s*e a) then (1:ℝ) else 0 := by
  obtain ⟨ρ, hρ, hη', hcostT, hcostK⟩ := budget hδ hη (Fintype.card_pos (α := A))
  obtain ⟨H, hH, hcut⟩ := cutoff_above hρ (univ.sup e)
  have heH (a : A) : e a ≤ H := (le_sup (f := e) (mem_univ a)).trans hH
  refine ⟨ρ, hρ, H, ?_⟩
  intro L M R r h hL hM hR hsmall hr hcop hmM hmR f hmean
  -- Fix `t` without losing more than half the mean over `k`.
  have hbadT : prob (fun t ↦ ¬t.Coprime M ∨ ρ ≤ tail 1 H t) < δ/2 := by
    refine lt_of_le_of_lt ((prob_or _ _).trans (add_le_add ?_ ?_)) hcostT
    · simpa only [one_mul, add_zero] using
        (prob_not_coprime hM (Nat.coprime_one_right M) 0).trans hmM
    · simpa only [one_mul, add_zero] using hcut 1 Nat.one_pos 0
  obtain ⟨t, ht, htgood, hwin⟩ := select hδ
    (fun a t ↦ prob (fun k ↦ f a (r + L * (M*k + (h+e a)*t))))
    (fun _ _ ↦ prob_unit _) hmean hbadT 0
  simp only [not_or, not_not, not_le] at htgood
  obtain ⟨htM, htail⟩ := htgood
  -- Each of the progressions in `k` costs at most `3ρ` to sieve.
  let c (a : A) := r + L * ((h+e a)*t)
  have affine (a : A) (k : ℕ) : r + L * (M*k + (h+e a)*t) = L*M*k + c a := by
    unfold c
    ring
  simp only [affine] at hwin
  have hD := Nat.mul_pos hL hM
  have hbadK : prob (fun k ↦ ∃ a, ¬Good (L*M) H t R ρ (L*M*k + c a)) < δ/2/2 := by
    refine lt_of_le_of_lt ?_ hcostK
    calc
      _ ≤ ∑ a, prob (fun k ↦ ¬Good (L*M) H t R ρ (L*M*k + c a)) := by
        apply prob_cover univ (fun a k ↦ ¬Good (L*M) H t R ρ (L*M*k + c a))
        rintro k ⟨a, ha⟩
        exact ⟨a, mem_univ a, ha⟩
      _ ≤ ∑ _ : A, (ρ + (ρ + ρ)) := sum_le_sum fun a _ ↦
        prob_not_good (c a) hR hcop hmR htail (hcut _ hD (c a))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨k, hk, hkgood, hcount⟩ := select (half_pos hδ)
    (fun a ↦ flag (fun k ↦ f a (L*M*k + c a))) (fun _ ↦ flag_unit _) hwin hbadK 1
  -- Express the surviving values as a single affine pattern.
  let b := r + L * (M*k + h*t)
  have heq (a : A) : L*M*k + c a = b + L*t*e a := by
    dsimp [b, c]
    ring
  have hmod (a : A) : b + L*t*e a ≡ 1 [MOD L] := by
    rw [← heq, ← affine, Nat.ModEq, Nat.add_mul_mod_self_left]
    exact hr
  have good (a : A) : Good (L*M) H t R ρ (b + L*t*e a) := by
    rw [← heq]
    exact not_not.mp (fun hbad ↦ hkgood ⟨a, hbad⟩)
  refine ⟨b, L*t, ?_, ?_, ?_⟩
  · intro a
    refine ⟨⟨?_, hmod a, ?_⟩, (good a).2.1⟩
    · rw [← heq]
      exact hk.trans_le ((Nat.le_mul_of_pos_left k hD).trans (Nat.le_add_right _ _))
    · exact (mass_le hM hsmall (hmod a)).trans ((add_le_add (good a).1.le hmM).trans hη')
  · intro a a' haa
    exact coprime_entries hsmall (heH a) (heH a') (he.ne haa) ht htM (hmod a) (good a).2.2
  · simpa only [flag, heq, show δ/2/2 = δ/4 by ring] using hcount

end Erdos172.Avg
