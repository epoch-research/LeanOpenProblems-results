import Submission.Base
import Submission.HighDef
import Submission.Mass

/-!
# A finite harmonic comparison for squarefree sieve indices

A harmonic weight on `n` can be charged to the reciprocal-totient weight on
its radical. This transfers a count of integers with many large prime factors
to the sieve mass without needing pointwise bounds on `n / φ(n)`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.HighW
open Real Finset

/-- The radical, with the same distinct prime factors as the original index. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma factors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

lemma rad_sf (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne ↦ ?_)
    (fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).prime.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne)

private def fiber (x : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (seg x).filter fun n ↦ n.primeFactors = P

private def F (x : ℝ) (P : Finset ℕ) : ℝ := ∑ n ∈ fiber x P, (1:ℝ)/n

/-- Removing one copy of `p` injects the fiber for `insert p P` into the
union of that same fiber and the fiber for `P`. -/
private lemma fiber_step (x : ℝ) {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) :
    ((p:ℝ)-1) * F x (insert p P) ≤ F x P := by
  let S := fiber x (insert p P)
  have hdvd (n : ℕ) (hn : n ∈ S) : p ∣ n := by
    apply Nat.dvd_of_mem_primeFactors
    rw [(mem_filter.mp hn).2]
    exact mem_insert_self p P
  have hinj : Set.InjOn (fun n : ℕ ↦ n / p) S := by
    intro n hn m hm he
    exact (Nat.mul_div_cancel' (hdvd n hn)).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (hdvd m hm)))
  have hsub : S.image (fun n ↦ n / p) ⊆ S ∪ fiber x P := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hn0, hnx⟩ := mem_seg.mp (mem_filter.mp hn).1
    have hpos := Nat.div_pos (Nat.le_of_dvd hn0 (hdvd n hn)) hp.pos
    have hseg : n / p ∈ seg x :=
      mem_seg.mpr ⟨hpos, (Nat.cast_le.mpr (Nat.div_le_self n p)).trans hnx⟩
    have he : insert p (n / p).primeFactors = insert p P := by
      rw [← singleton_union, ← hp.primeFactors, ← Nat.primeFactors_mul hp.ne_zero hpos.ne',
        Nat.mul_div_cancel' (hdvd n hn), (mem_filter.mp hn).2]
    by_cases hpm : p ∈ (n / p).primeFactors
    · rw [insert_eq_of_mem hpm] at he
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨hseg, he⟩))
    · have he' := congrArg (fun U : Finset ℕ ↦ U.erase p) he
      simp only [erase_insert hpm, erase_insert hpP] at he'
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hseg, he'⟩))
  have hdis : Disjoint S (fiber x P) := by
    refine disjoint_left.mpr fun n hn hn' ↦ hpP ?_
    rw [← (mem_filter.mp hn').2, (mem_filter.mp hn).2]
    exact mem_insert_self p P
  rw [sub_mul, one_mul, sub_le_iff_le_add', F, F, ← sum_union hdis, mul_sum]
  calc
    _ = ∑ m ∈ S.image (fun n ↦ n / p), (1:ℝ)/m := by
      rw [sum_image hinj]
      refine sum_congr rfl fun n hn ↦ ?_
      have he : (p:ℝ) * ↑(n / p) = (n:ℝ) := by exact_mod_cast Nat.mul_div_cancel' (hdvd n hn)
      have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [← he]
      field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

private lemma fiber_bound (x : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    F x P ≤ 1 / (↑(∏ p ∈ P, (p-1)) : ℝ) := by
  induction P using Finset.induction_on with
  | empty =>
    have hsub : fiber x ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hn, hn'⟩ := mem_filter.mp hn
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp hn').resolve_left
        (mem_seg.mp hn).1.ne')
    calc
      _ ≤ ∑ n ∈ ({1} : Finset ℕ), (1:ℝ)/n :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = _ := by simp
  | @insert p P hpP ih =>
    have hp := hP p (mem_insert_self p P)
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    rw [prod_insert hpP, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
      mul_comm ((p:ℝ)-1), ← div_div, le_div_iff₀' (sub_pos.mpr hp1)]
    exact (fiber_step x hp hpP).trans (ih hP')

/-- It suffices for `H` to contain the radical of every index in `S`. -/
lemma harmonic_le_mass {x : ℝ} {S H : Finset ℕ} (hS : S ⊆ seg x)
    (hH : ∀ d ∈ H, Squarefree d) (hmap : ∀ n ∈ S, rad n ∈ H) :
    ∑ n ∈ S, (1:ℝ)/n ≤ mass H := by
  rw [← sum_fiberwise_of_maps_to hmap, mass]
  refine sum_le_sum fun d hd ↦ ?_
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree (hH d hd),
    Nat.div_self (Nat.pos_of_ne_zero (hH d hd).ne_zero), one_mul]
  refine le_trans ?_ (fiber_bound x d.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp))
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro n hn
  obtain ⟨hnS, rfl⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hS hnS, (factors_rad n).symm⟩

end E970.HighW
