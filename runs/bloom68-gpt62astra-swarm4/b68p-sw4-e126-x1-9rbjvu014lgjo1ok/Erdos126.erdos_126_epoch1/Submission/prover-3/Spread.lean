import FormalConjecturesUtil

/-!
# Spread and gcd normalization for smooth sum-cliques

For a primitive finite set of naturals, some reduced quotient relative to a prescribed
member `x ≥ 2` is large if all distinct pair sums are supported on few primes.
The key is that for any other vertex `y`, `gcd y x` divides the smooth sum `y + x`.
-/

namespace E126

private theorem exists_mem_not_dvd_of_primitive {A : Finset ℕ} {p : ℕ}
    (hprim : A.gcd id = 1) (hp : p.Prime) : ∃ a ∈ A, ¬ p ∣ a := by
  by_contra! h
  have hd : p ∣ A.gcd id := Finset.dvd_gcd h
  exact hp.not_dvd_one (hprim ▸ hd)

/-- At any positive vertex `x` of a primitive clique, the largest denominator of the
reduced fractions `a / x` is at least the `(S.card + 1)`-st root of `x`. -/
theorem primitive_height_power {A S : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hxpos : 0 < x)
    (hcard : 2 ≤ A.card) (hprim : A.gcd id = 1)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∃ t ∈ A, x ≤ (x / Nat.gcd t x) ^ (S.card + 1) := by
  obtain ⟨t, ht, htmax⟩ := A.exists_max_image (fun a => x / Nat.gcd a x) ⟨x, hx⟩
  let D := x / Nat.gcd t x
  have hquot (a : ℕ) : 0 < x / Nat.gcd a x :=
    Nat.div_pos (Nat.le_of_dvd hxpos (Nat.gcd_dvd_right a x)) (Nat.gcd_pos_of_pos_right a hxpos)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hcard x
  let g := Nat.gcd y x
  have hg : 0 < g := Nat.gcd_pos_of_pos_right y hxpos
  have hgS : g.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x))
      (by omega)).trans (hsmooth y hy x hx hyx)
  -- For each prime of g there is a vertex where none of its power in g is canceled.
  have primePower_le (p : ℕ) (hp : p ∈ g.primeFactors) : p ^ g.factorization p ≤ D := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a, ha, hpa⟩ := exists_mem_not_dvd_of_primitive hprim hprime
    have hcop : p.Coprime (Nat.gcd a x) :=
      hprime.coprime_iff_not_dvd.mpr fun hd => hpa (hd.trans (Nat.gcd_dvd_left a x))
    have hdiv : p ^ g.factorization p ∣ x / Nat.gcd a x := by
      apply (hcop.pow_left _).dvd_of_dvd_mul_right
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right a x)]
      exact (Nat.ordProj_dvd g p).trans (Nat.gcd_dvd_right y x)
    exact (Nat.le_of_dvd (hquot a) hdiv).trans (htmax a ha)
  have hgD : g ≤ D ^ S.card := calc
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := Nat.prod_primeFactors_pow_factorization hg.ne'
    _ ≤ ∏ _p ∈ g.primeFactors, D := Finset.prod_le_prod' primePower_le
    _ = D ^ g.primeFactors.card := by simp
    _ ≤ D ^ S.card := Nat.pow_le_pow_right (hquot t) (Finset.card_le_card hgS)
  refine ⟨t, ht, ?_⟩
  calc
    x = g * (x / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y x)).symm
    _ ≤ D ^ S.card * D := Nat.mul_le_mul hgD (htmax y hy)
    _ = D ^ (S.card + 1) := (pow_succ D S.card).symm

/-- Integer form of the spread bound, with `2*x` on the left. -/
theorem primitive_two_mul_height_power {A S : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hx2 : 2 ≤ x)
    (hcard : 2 ≤ A.card) (hprim : A.gcd id = 1)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∃ t ∈ A, 2 * x ≤ (max t x / Nat.gcd t x) ^ (S.card + 2) := by
  obtain ⟨t, ht, hpow⟩ := primitive_height_power hx (by omega) hcard hprim hsmooth
  let D := x / Nat.gcd t x
  change x ≤ D ^ (S.card + 1) at hpow
  have hD : 2 ≤ D := by
    by_contra! h
    have hsmall : D ^ (S.card + 1) ≤ 1 := calc
      D ^ (S.card + 1) ≤ 1 ^ (S.card + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 1 := one_pow _
    omega
  refine ⟨t, ht, ?_⟩
  calc
    2 * x = x * 2 := mul_comm ..
    _ ≤ D ^ (S.card + 1) * D := Nat.mul_le_mul hpow hD
    _ = D ^ (S.card + 2) := (pow_succ D (S.card + 1)).symm
    _ ≤ (max t x / Nat.gcd t x) ^ (S.card + 2) :=
      Nat.pow_le_pow_left (Nat.div_le_div_right (le_max_right t x)) _

/-- Logarithmic height spread, in particular when `x` is the largest member of `A`.
No primality assumption on the ambient set `S` is needed. -/
theorem primitive_max_height_spread {A S : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hx2 : 2 ≤ x)
    (hcard : 2 ≤ A.card) (hprim : A.gcd id = 1)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∃ t ∈ A, Real.log (2 * x : ℕ) ≤ Real.log (max t x / Nat.gcd t x : ℕ) * (S.card + 2) := by
  obtain ⟨t, ht, h⟩ := primitive_two_mul_height_power hx hx2 hcard hprim hsmooth
  let K := max t x / Nat.gcd t x
  have hxpos : 0 < x := by omega
  refine ⟨t, ht, ?_⟩
  calc
    Real.log (2 * x : ℕ) ≤ Real.log ((K : ℝ) ^ (S.card + 2)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    _ = Real.log K * (S.card + 2) := by rw [Real.log_pow, mul_comm]; norm_cast

/-- Max-vertex version, needing no separate lower bound on the maximum. -/
theorem primitive_max'_height_spread {A S : Finset ℕ} (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hprim : A.gcd id = 1)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    let x := A.max' (Finset.card_pos.mp (by omega))
    ∃ t ∈ A, Real.log (2 * x : ℕ) ≤ Real.log (max t x / Nat.gcd t x : ℕ) * (S.card + 2) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  apply primitive_max_height_spread (A.max'_mem hA) ?_ hcard hprim hsmooth
  have hmin := hpos _ (A.min'_mem hA)
  have hlt := A.min'_lt_max'_of_card hcard
  omega

/-- Divide every vertex by the gcd of the entire set. -/
def gcdNormalize (A : Finset ℕ) : Finset ℕ := A.image fun a => a / A.gcd id

private theorem div_gcd_mul_of_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    a / A.gcd id * A.gcd id = a :=
  Nat.div_mul_cancel (Finset.gcd_dvd (f := id) ha)

/-- Gcd normalization is injective on the set being normalized. -/
@[simp] theorem gcdNormalize_card (A : Finset ℕ) : (gcdNormalize A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  calc
    a = a / A.gcd id * A.gcd id := (div_gcd_mul_of_mem ha).symm
    _ = b / A.gcd id * A.gcd id := congrArg (· * A.gcd id) hab
    _ = b := div_gcd_mul_of_mem hb

/-- Positive vertices stay positive under gcd normalization. -/
theorem gcdNormalize_pos {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    ∀ b ∈ gcdNormalize A, 0 < b := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  have hd : A.gcd id ∣ a := Finset.gcd_dvd (f := id) ha
  exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) hd) (Nat.pos_of_dvd_of_pos hd (hpos a ha))

/-- A nonempty positive set becomes primitive under gcd normalization. -/
theorem gcdNormalize_gcd {A : Finset ℕ} (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) :
    (gcdNormalize A).gcd id = 1 := by
  obtain ⟨a, ha⟩ := hne
  rw [gcdNormalize, Finset.gcd_image]
  exact Finset.gcd_div_id_eq_one ha (hpos a ha).ne'

/-- Each normalized pair sum divides the original one, so no new primes appear. -/
theorem gcdNormalize_smooth {A S : Finset ℕ}
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∀ u ∈ gcdNormalize A, ∀ v ∈ gcdNormalize A, u ≠ v → (u + v).primeFactors ⊆ S := by
  intro u hu v hv huv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  have hab : a ≠ b := fun h => huv (congrArg (· / A.gcd id) h)
  have hdiv : a / A.gcd id + b / A.gcd id ∣ a + b :=
    ⟨A.gcd id, by rw [add_mul, div_gcd_mul_of_mem ha, div_gcd_mul_of_mem hb]⟩
  exact (Nat.primeFactors_mono hdiv (by omega)).trans (hsmooth a ha b hb hab)

/-- All the conclusions of gcd normalization for a positive, nonempty clique. -/
theorem gcdNormalize_spec {A S : Finset ℕ} (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    (gcdNormalize A).card = A.card ∧ (∀ b ∈ gcdNormalize A, 0 < b) ∧
    (gcdNormalize A).gcd id = 1 ∧
    ∀ u ∈ gcdNormalize A, ∀ v ∈ gcdNormalize A, u ≠ v → (u + v).primeFactors ⊆ S :=
  ⟨gcdNormalize_card A, gcdNormalize_pos hpos, gcdNormalize_gcd hne hpos,
    gcdNormalize_smooth hsmooth⟩

/-- Existential interface for reducing arbitrary nonempty positive cliques to primitive ones. -/
theorem exists_primitive_clique {A S : Finset ℕ} (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    ∃ B : Finset ℕ, B.card = A.card ∧ (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u + v).primeFactors ⊆ S :=
  ⟨gcdNormalize A, gcdNormalize_spec hne hpos hsmooth⟩

end E126
