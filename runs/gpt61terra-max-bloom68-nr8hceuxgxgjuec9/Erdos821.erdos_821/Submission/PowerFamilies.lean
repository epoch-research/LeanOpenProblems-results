import Submission.JointTotientSigma

/-!
# Finite prime-subset families with a common totient

The explicit `12^6` certificate is generated and independently checked by
`Research/check_821.py`.  It contains all 122 odd squarefree preimages obtained
from predecessor divisors; doubling gives 244 distinct preimages.  The
asymptotic construction in `Research/Erdos821.md` uses additional published
analytic and zero-sum theorems and is not claimed to be formalized here.
-/

namespace Erdos821Power
open Finset

/-- Number of squarefree inputs in the totient fiber. -/
noncomputable def squarefreeFiberCount (n : ℕ) : ℕ :=
  {m : ℕ | Squarefree m ∧ Nat.totient m = n}.ncard

/-- Restricting to squarefree inputs cannot enlarge the fiber. -/
theorem squarefreeFiberCount_le (n : ℕ) :
    squarefreeFiberCount n ≤ Erdos821.Pigeonhole.fiberCount n := by
  have hs : {m : ℕ | Squarefree m ∧ Nat.totient m = n} ⊆
      {m : ℕ | Nat.totient m = n} := by
    intro m hm
    exact hm.2
  exact Set.ncard_le_ncard hs (Erdos821.Pigeonhole.fiber_finite n)

/-- A family of odd-prime subsets with one shifted product gives twice as
many squarefree totient preimages, since both each squarefree product and its
double are distinct. There is no fixed-cardinality requirement. -/
theorem shifted_subfamilies_squarefree_bound (P : Finset ℕ) (T : Finset (Finset ℕ)) (n : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hsub : ∀ s ∈ T, s ⊆ P)
    (hout : ∀ s ∈ T, s.prod (fun p => p - 1) = n) :
    2 * T.card ≤ squarefreeFiberCount n := by
  classical
  let f : Finset ℕ → ℕ := fun s => s.prod id
  let A : Finset ℕ := T.image f
  let A2 : Finset ℕ := A.image (fun m => 2 * m)
  have hprime : ∀ s ∈ T, ∀ p ∈ s, p.Prime := by
    intro s hs p hps
    exact (hp p (hsub s hs hps)).1
  have hf : Set.InjOn f ↑T := by
    intro s hs t ht hst
    calc
      s = (s.prod id).primeFactors := (Nat.primeFactors_prod (hprime s hs)).symm
      _ = (t.prod id).primeFactors := congrArg Nat.primeFactors hst
      _ = t := Nat.primeFactors_prod (hprime t ht)
  have hc : A.card = T.card := Finset.card_image_of_injOn hf
  have hoddA : ∀ m ∈ A, Odd m := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    dsimp [f]
    apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
    intro p hpS
    have h := hp p (hsub s hs hpS)
    exact h.1.odd_iff.mpr h.2
  have hsquarefreeA : ∀ m ∈ A, Squarefree m := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    exact squarefree_prime_product (hprime s hs)
  have hdisj : Disjoint A A2 := by
    apply Finset.disjoint_left.mpr
    intro m hm hm2
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm2
    have ho := hoddA m hm
    rcases ho with ⟨t, ht⟩
    omega
  have hcard2 : A2.card = A.card := by
    dsimp [A2]
    apply Finset.card_image_of_injective
    intro x y hxy
    change 2 * x = 2 * y at hxy
    omega
  have hsubFiber : (↑(A ∪ A2) : Set ℕ) ⊆
      {m : ℕ | Squarefree m ∧ Nat.totient m = n} := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · refine ⟨hsquarefreeA m hm, ?_⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
      calc
        Nat.totient (f s) = s.prod (fun p => p - 1) :=
          Erdos821.Pigeonhole.totient_prime_product (hprime s hs)
        _ = n := hout s hs
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      refine ⟨?_, ?_⟩
      · exact Nat.squarefree_mul_iff.mpr
          ⟨Nat.coprime_two_left.mpr (hoddA u hu), Nat.prime_two.squarefree, hsquarefreeA u hu⟩
      · rw [Nat.totient_two_mul_of_odd (hoddA u hu)]
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
        calc
          Nat.totient (f s) = s.prod (fun p => p - 1) :=
            Erdos821.Pigeonhole.totient_prime_product (hprime s hs)
          _ = n := hout s hs
  have hfin : {m : ℕ | Squarefree m ∧ Nat.totient m = n}.Finite :=
    (Erdos821.Pigeonhole.fiber_finite n).subset (by intro m hm; exact hm.2)
  have hbound := Set.ncard_le_ncard hsubFiber hfin
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hcard2, hc] at hbound
  change _ ≤ squarefreeFiberCount n at hbound
  omega

/-- Forgetting squarefreeness recovers the ordinary fiber bound. -/
theorem shifted_subfamilies_bound (P : Finset ℕ) (T : Finset (Finset ℕ)) (n : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hsub : ∀ s ∈ T, s ⊆ P)
    (hout : ∀ s ∈ T, s.prod (fun p => p - 1) = n) :
    2 * T.card ≤ Erdos821.Pigeonhole.fiberCount n :=
  (shifted_subfamilies_squarefree_bound P T n hp hsub hout).trans (squarefreeFiberCount_le n)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
/-- The explicit sixth power `12^6` has at least 244 squarefree preimages. -/
theorem sixth_power_squarefree_244 : 244 ≤ squarefreeFiberCount (12 ^ 6) := by
  let P : Finset ℕ :=
    {3, 5, 7, 13, 17, 19, 37, 73, 97, 109, 163, 193, 257, 433, 487, 577, 769, 1153, 1297, 1459, 2593, 2917, 3457, 3889, 10369, 12289, 18433, 331777, 746497, 995329, 1492993}
  let T : Finset (Finset ℕ) :=
    {
    {3, 1492993},
    {5, 746497},
    {163, 18433},
    {769, 3889},
    {1153, 2593},
    {3, 433, 3457},
    {3, 577, 2593},
    {3, 1153, 1297},
    {5, 73, 10369},
    {5, 193, 3889},
    {5, 257, 2917},
    {5, 577, 1297},
    {7, 193, 2593},
    {7, 433, 1153},
    {13, 73, 3457},
    {13, 97, 2593},
    {13, 193, 1297},
    {13, 433, 577},
    {17, 19, 10369},
    {17, 73, 2593},
    {17, 163, 1153},
    {37, 73, 1153},
    {37, 109, 769},
    {37, 193, 433},
    {73, 97, 433},
    {73, 163, 257},
    {97, 163, 193},
    {3, 5, 37, 10369},
    {3, 5, 97, 3889},
    {3, 5, 109, 3457},
    {3, 5, 257, 1459},
    {3, 5, 487, 769},
    {3, 7, 73, 3457},
    {3, 7, 97, 2593},
    {3, 7, 193, 1297},
    {3, 7, 433, 577},
    {3, 13, 37, 3457},
    {3, 13, 97, 1297},
    {3, 13, 109, 1153},
    {3, 13, 163, 769},
    {3, 13, 257, 487},
    {3, 17, 37, 2593},
    {3, 17, 73, 1297},
    {3, 17, 163, 577},
    {3, 17, 193, 487},
    {3, 19, 73, 1153},
    {3, 19, 109, 769},
    {3, 19, 193, 433},
    {3, 37, 73, 577},
    {3, 37, 97, 433},
    {3, 37, 163, 257},
    {3, 73, 109, 193},
    {5, 7, 13, 10369},
    {5, 7, 37, 3457},
    {5, 7, 97, 1297},
    {5, 7, 109, 1153},
    {5, 7, 163, 769},
    {5, 7, 257, 487},
    {5, 13, 17, 3889},
    {5, 13, 19, 3457},
    {5, 13, 109, 577},
    {5, 17, 19, 2593},
    {5, 17, 37, 1297},
    {5, 17, 97, 487},
    {5, 17, 109, 433},
    {5, 19, 37, 1153},
    {5, 19, 73, 577},
    {5, 19, 97, 433},
    {5, 19, 163, 257},
    {5, 37, 109, 193},
    {5, 73, 97, 109},
    {7, 13, 17, 2593},
    {7, 13, 37, 1153},
    {7, 13, 73, 577},
    {7, 13, 97, 433},
    {7, 13, 163, 257},
    {7, 17, 73, 433},
    {7, 17, 163, 193},
    {7, 19, 37, 769},
    {7, 19, 109, 257},
    {7, 37, 73, 193},
    {13, 17, 37, 433},
    {13, 17, 97, 163},
    {13, 19, 73, 193},
    {13, 37, 73, 97},
    {17, 19, 97, 109},
    {3, 5, 7, 17, 3889},
    {3, 5, 7, 19, 3457},
    {3, 5, 7, 109, 577},
    {3, 5, 13, 73, 433},
    {3, 5, 13, 163, 193},
    {3, 5, 17, 19, 1297},
    {3, 5, 19, 37, 577},
    {3, 5, 19, 109, 193},
    {3, 5, 37, 97, 109},
    {3, 7, 13, 17, 1297},
    {3, 7, 13, 19, 1153},
    {3, 7, 13, 37, 577},
    {3, 7, 13, 109, 193},
    {3, 7, 17, 37, 433},
    {3, 7, 17, 97, 163},
    {3, 7, 19, 73, 193},
    {3, 7, 37, 73, 97},
    {3, 13, 17, 19, 433},
    {3, 13, 17, 73, 109},
    {3, 13, 19, 37, 193},
    {3, 13, 19, 73, 97},
    {5, 7, 13, 19, 577},
    {5, 7, 13, 97, 109},
    {5, 7, 17, 19, 433},
    {5, 7, 17, 73, 109},
    {5, 7, 19, 37, 193},
    {5, 7, 19, 73, 97},
    {5, 13, 17, 37, 109},
    {5, 13, 19, 37, 97},
    {5, 17, 19, 37, 73},
    {7, 13, 17, 37, 73},
    {3, 5, 7, 17, 37, 109},
    {3, 5, 7, 19, 37, 97},
    {3, 5, 13, 17, 19, 109},
    {3, 7, 13, 17, 19, 73},
    {5, 7, 13, 17, 19, 37}}
  have hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have htcard : T.card = 122 := by decide
  have hsub : ∀ s ∈ T, s ⊆ P := by decide
  have hout : ∀ s ∈ T, s.prod (fun p => p - 1) = 12 ^ 6 := by decide
  have h := shifted_subfamilies_squarefree_bound P T (12 ^ 6) hp hsub hout
  rw [htcard] at h
  norm_num at h ⊢
  exact h

/-- The same 244 inputs are counted in the unrestricted totient fiber. -/
theorem sixth_power_244 : 244 ≤ Erdos821.Pigeonhole.fiberCount (12 ^ 6) :=
  sixth_power_squarefree_244.trans (squarefreeFiberCount_le (12 ^ 6))

/-- A complete `2 × 2 × 2` prime box gives four independent matching
products and their doubles.  The three coordinate pairs are `(2,36)`,
`(5,11)` and `(31,43)`; the eight labels are all distinct odd primes. -/
theorem cube_squarefree_5278680 : 8 ≤ squarefreeFiberCount 5278680 := by
  let P : Finset ℕ := {311, 431, 683, 947, 5581, 7741, 12277, 17029}
  let T : Finset (Finset ℕ) :=
    {{311, 17029}, {431, 12277}, {683, 7741}, {947, 5581}}
  have hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have htcard : T.card = 4 := by decide
  have hsub : ∀ s ∈ T, s ⊆ P := by decide
  have hout : ∀ s ∈ T, s.prod (fun p => p - 1) = 5278680 := by decide
  have h := shifted_subfamilies_squarefree_bound P T 5278680 hp hsub hout
  rw [htcard] at h
  norm_num at h ⊢
  exact h

theorem cube_5278680 : 8 ≤ Erdos821.Pigeonhole.fiberCount 5278680 :=
  cube_squarefree_5278680.trans (squarefreeFiberCount_le 5278680)

#print axioms Erdos821Power.sixth_power_squarefree_244
#print axioms Erdos821Power.sixth_power_244
#print axioms Erdos821Power.cube_squarefree_5278680
#print axioms Erdos821Power.cube_5278680
#print axioms Erdos821Power.shifted_subfamilies_squarefree_bound
#print axioms Erdos821Power.shifted_subfamilies_bound
end Erdos821Power
