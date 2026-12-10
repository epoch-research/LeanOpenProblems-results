import FormalConjecturesUtil
import Submission.Proof.ShelfBudget30

/-! Squarefree cofactors avoiding all tags from a shelf of small reciprocal mass. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shell20

open Finset
noncomputable section

/-- Elementary bound on the prime-square sum, strict enough to count squarefree
integers in a dyad using only the cumulative count of multiples. -/
lemma prime_inv_sq (n : ℕ) : ∑ p ∈ n.primesLE, ((p:ℝ)^2)⁻¹ ≤ 12/25 := by
  let C := (30:ℕ).primesLE
  let T := Ioc 30 (max 30 n)
  have hsub : n.primesLE ⊆ C ∪ T := by
    intro p hp
    rcases le_or_gt p 30 with h | h
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primesLE hp⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h,(Nat.le_of_mem_primesLE hp).trans (le_max_right ..)⟩)
  have dis : Disjoint C T := disjoint_left.mpr (fun _ hp ht ↦ (mem_Ioc.mp ht).1.not_ge (Nat.le_of_mem_primesLE hp))
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ ↦ ((p:ℝ)^2)⁻¹) hsub (fun p _ _ ↦ by positivity)
  rw [sum_union dis] at h
  have hT : ∑ p ∈ T, ((p:ℝ)^2)⁻¹ ≤ (30:ℝ)⁻¹ :=
    (sum_Ioc_inv_sq_le_sub (by decide : (30:ℕ)≠0) (le_max_left 30 n)).trans (sub_le_self _ (by positivity))
  have hC : C={2,3,5,7,11,13,17,19,23,29} := by decide
  apply h.trans ((add_le_add le_rfl hT).trans ?_)
  norm_num [hC]

/-- Squarefree integers in `(J,2J]` coprime to all tagged primes. -/
def cofactors (J : ℕ) (tags : Finset ℕ) :=
  (Ioc J (2*J)).filter (fun n ↦ Squarefree n ∧ ∀ p∈tags, ¬p∣n)

/-- At least `J/40` coprime squarefree cofactors, uniformly even for a shelf of
very large cardinality. No prime-counting asymptotic or sieve theorem needed. -/
theorem cofactors_lower (J : ℕ) (tags : Finset ℕ) (hs : ∑ p∈tags, (p:ℝ)⁻¹ ≤ 1/200) :
    (J:ℝ)/40 ≤ (cofactors J tags).card := by
  classical
  let I := Ioc J (2*J)
  let mults (d : ℕ) := (Ioc 0 (2*J)).filter (d ∣ ·)
  have num (d) : ((mults d).card : ℝ) ≤ (2*J:ℝ)*(d:ℝ)⁻¹ := by
    rw [show (mults d).card = (2*J)/d from Nat.Ioc_filter_dvd_card_eq_div ..,← div_eq_mul_inv]
    exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=2*J) (n:=d))
  let P := (2*J).primesLE
  let U := P.biUnion (fun p ↦ mults (p^2))
  let B := tags.biUnion mults
  have hsub : I ⊆ cofactors J tags ∪ (U ∪ B) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    have hn' : n∈Ioc 0 (2*J) := mem_Ioc.mpr ⟨by omega,h₂⟩
    by_cases hc : Squarefree n ∧ ∀ p∈tags, ¬p∣n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hc⟩)
    · apply mem_union_right
      by_cases sq : Squarefree n
      · have ho : ¬∀p∈tags, ¬p∣n := fun h ↦ hc ⟨sq,h⟩
        push Not at ho
        obtain ⟨p,hp,e⟩ := ho
        exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn',e⟩⟩)
      · rw [Nat.squarefree_iff_prime_squarefree] at sq
        push Not at sq
        obtain ⟨p,hp,hp2⟩ := sq
        have hpn := Nat.le_of_dvd (mem_Ioc.mp hn').1 <| dvd_trans (dvd_mul_right p p) hp2
        exact mem_union_left _ (mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨hpn.trans h₂,hp⟩,mem_filter.mpr ⟨hn',by simpa [pow_two] using hp2⟩⟩)
  have cI : I.card = J := by simp [I]; omega
  have boundU : (U.card : ℝ) ≤ 2*J*(12/25) := calc
    _ ≤ ∑ p∈P, ((mults (p^2)).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P) (t:=fun p ↦ mults (p^2)))
    _ ≤ ∑ p∈P, (2*J:ℝ)*((p:ℝ)^2)⁻¹ := sum_le_sum fun i _ ↦ by
      rw [← Nat.cast_pow]; exact num _
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_inv_sq _) (by positivity)
  have boundB : (B.card : ℝ) ≤ 2*J*(1/200) := calc
    _ ≤ ∑ p∈tags, ((mults p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=tags) (t:=mults))
    _ ≤ ∑ p∈tags, (2*J:ℝ)*(p:ℝ)⁻¹ := sum_le_sum fun i _ ↦ num i
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hi : J ≤ (cofactors J tags).card + (U.card+B.card) := calc
    _ = I.card := cI.symm
    _ ≤ _ := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  exact le_of_not_gt (by intro h; linarith [show (J:ℝ) ≤ (cofactors J tags).card + (U.card+B.card:ℝ) by exact_mod_cast hi])

end
end Erdos970.Shell20
