import Submission.Proof.BufferModel

/-! # From ordered prime pairs to the sifted even model

Sorting costs at most a factor of two, precisely the physical normalization
of a semiprime. The sorted pairs inject into integers, including the prime
squares. An atom with nonzero spline already satisfies the floored model
endpoint; it is not necessary to shrink the prime box to enforce it.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

private theorem ordered_le_twice_sorted (S : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) :
    (∑ v ∈ S ×ˢ S, A (v.1*v.2)) ≤ 2 * ∑ v ∈ S ×ˢ S with v.1 ≤ v.2, A (v.1*v.2) := by
  let F := fun p q : ℕ => if p ≤ q then A (p*q) else 0
  have cover (p q : ℕ) : A (p*q) ≤ F p q + F q p := by
    dsimp only [F]; rw [Nat.mul_comm q p]
    split_ifs <;> first | linarith only [hA (p*q)] | omega
  simp only [sum_filter, sum_product]
  change _ ≤ 2 * ∑ p ∈ S, ∑ q ∈ S, F p q
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (F p q + F q p) := sum_le_sum fun p _ => sum_le_sum fun q _ => cover p q
    _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun p q => F q p), two_mul]

private theorem sorted_prime_mul_inj (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun v : ℕ × ℕ => v.1*v.2) (↑((S ×ˢ S).filter fun v => v.1 ≤ v.2) : Set (ℕ × ℕ)) := by
  rintro ⟨p,q⟩ hi ⟨r,s⟩ hj he
  obtain ⟨h₁,hpq⟩ := mem_filter.mp hi
  obtain ⟨h₂,hrs⟩ := mem_filter.mp hj
  obtain ⟨hp,hq⟩ := mem_product.mp h₁
  obtain ⟨hr,hs⟩ := mem_product.mp h₂
  change p*q = r*s at he
  have hd : p ∣ r*s := he ▸ dvd_mul_right ..
  rcases (hS p hp).dvd_mul.mp hd with hd | hd
  · have e := (Nat.prime_dvd_prime_iff_eq (hS p hp) (hS r hr)).mp hd
    subst r; exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hS p hp).pos he)
  · have hps := (Nat.prime_dvd_prime_iff_eq (hS p hp) (hS s hs)).mp hd
    have hqr := Nat.eq_of_mul_eq_mul_left (hS p hp).pos (show p*q = p*r by rw [he,hps,Nat.mul_comm])
    change p ≤ q at hpq; change r ≤ s at hrs
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- A disjoint semiprime lower bound for *any* finite pool of primes above
`z`. No upper restriction on this pool or primality condition on `⌊z⌋₊`. -/
theorem ordered_semiprimes_le_sifted (j : ℕ) {h X z : ℝ} (hh : 0 < h) (hX : 0 < X)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ z < (p:ℝ)) :
    X * (∑ v ∈ S ×ˢ S, spline j h (log v.1 + log v.2 - log X) / ((v.1:ℝ)*v.2)) ≤
      sifted j 1 h X (Nat.primesLE ⌊z⌋₊) := by
  classical
  let g := fun v : ℕ × ℕ => v.1*v.2
  let A := fun n : ℕ => X * (spline j h (log n-log X) / n)
  let T := (S ×ˢ S).filter fun v => v.1 ≤ v.2
  let R := T.filter fun v => A (g v) ≠ 0
  have hA n : 0 ≤ A n := mul_nonneg hX.le (div_nonneg (spline_nonneg j hh _) n.cast_nonneg)
  have hpq {v : ℕ × ℕ} (hv : v ∈ T) := mem_product.mp (mem_filter.mp hv).1
  have hrow (v : ℕ × ℕ) (hv : v ∈ T) : rowWeight j 1 h 0 X (g v) = 2*A (g v) := by
    obtain ⟨hp,hq⟩ := hpq hv
    have hn := Nat.mul_pos (hS _ hp).1.pos (hS _ hq).1.pos
    dsimp only [g,A]; rw [rowWeight, sub_zero, log_div hX.ne' (Nat.cast_ne_zero.mpr hn.ne'), neg_sub,
      lam_mul, lam_prime (hS _ hp).1, lam_prime (hS _ hq).1]; ring
  have hinj : Set.InjOn g R := (sorted_prime_mul_inj S (fun p hp => (hS p hp).1)).mono
    (fun _ hu => (mem_filter.mp hu).1)
  have hsub : R.image g ⊆ Model.sites (Nat.primesLE ⌊z⌋₊) 1 (supportEnd j h X) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨hv,hne⟩ := mem_filter.mp hv
    obtain ⟨hp,hq⟩ := hpq hv
    obtain ⟨hp',hzp⟩ := hS _ hp
    obtain ⟨hq',hzq⟩ := hS _ hq
    have hs : spline j h (log (g v)-log X) ≠ 0 := by intro hz; apply hne; simp [A,hz]
    have hs' := (support_spline j hh (show _ ∈ Function.support (spline j h) from hs)).2
    have hm : g v ∈ Parity.upTo (log X+radius j h) := mem_upTo.mpr
      ⟨Nat.mul_pos hp'.pos hq'.pos, by linarith only [hs']⟩
    rw [upTo_eq hX] at hm
    refine mem_filter.mpr ⟨hm,one_dvd _,fun r hr hd => ?_⟩
    obtain ⟨hrz,hr'⟩ := Nat.mem_primesLE.mp hr
    have hrz' := (Nat.le_floor_iff' hr'.ne_zero).mp hrz
    rcases hr'.dvd_mul.mp hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hr' hp').mp hd] at hrz'; exact hzp.not_ge hrz'
    · rw [(Nat.prime_dvd_prime_iff_eq hr' hq').mp hd] at hrz'; exact hzq.not_ge hrz'
  calc
    _ = ∑ v ∈ S ×ˢ S, A (g v) := by
      rw [mul_sum]; refine sum_congr rfl fun v hv => ?_
      obtain ⟨hp,hq⟩ := mem_product.mp hv
      simp only [g,A,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (hS _ hp).1.ne_zero)
        (Nat.cast_ne_zero.mpr (hS _ hq).1.ne_zero)]
    _ ≤ 2 * ∑ v ∈ T, A (g v) := ordered_le_twice_sorted S A hA
    _ = ∑ v ∈ R, rowWeight j 1 h 0 X (g v) := by
      rw [mul_sum]; conv_rhs => rw [show R = T.filter (fun v => A (g v) ≠ 0) from rfl, sum_filter]
      refine sum_congr rfl fun v hv => ?_
      rw [hrow v hv]; by_cases hn : A (g v) = 0 <;> simp [hn]
    _ = ∑ n ∈ R.image g, rowWeight j 1 h 0 X n := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => rowWeight_nonneg j (by norm_num) hh hX.le 0 n

end
end Erdos970.Research.Brun.Edge.Buffer
