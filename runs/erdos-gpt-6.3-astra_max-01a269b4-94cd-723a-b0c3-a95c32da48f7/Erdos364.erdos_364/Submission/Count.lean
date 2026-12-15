import Submission.Cube

open Nat

namespace Erdos364

/-- The set of odd prime divisors. -/
def oddSupport (k : ℕ) := k.primeFactors.erase 2

namespace Binary

lemma valid_oddSupport (k : ℕ) : Valid (oddSupport k) := by
  intro p hp
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
  have h := (Nat.mem_primeFactors.mp hp).1
  exact ⟨h,h.odd_of_ne_two hn⟩

lemma expo_dvd_of_subset {k : ℕ} {s : Finset ℕ} (hs : s ⊆ oddSupport k) : expo s ∣ k :=
  (expo_dvd (hs.trans (Finset.erase_subset ..))).trans (Nat.prod_primeFactors_dvd k)

/-- Count obligations indexed by nonempty subsets and signs. Each prime in `u`
    can meet at most two, and all other primes can meet at most one. -/
theorem count (a : ℕ) (ha : a % 4 = 2) (u : Finset ℕ) (hu : Valid u) :
    ∃ T : Finset ℕ,
      (∀ q ∈ T, q ∉ u ∧ ∃ s ⊆ u, ∃ b, Witness a s b q) ∧
      (2 ^ u.card - 1) * 2 ≤ T.card + u.card * 2 := by
  let D := (u.powerset.erase ∅) ×ˢ (Finset.univ : Finset Bool)
  have aux {x : Finset ℕ × Bool} (hx : x ∈ D) : x.1 ⊆ u ∧ x.1.Nonempty := by
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp (Finset.mem_product.mp hx).1
    exact ⟨Finset.mem_powerset.mp hs, Finset.nonempty_iff_ne_empty.mpr hne⟩
  have hex (x : Finset ℕ × Bool) : ∃ q, x ∈ D → Witness a x.1 x.2 q := by
    by_cases hx : x ∈ D
    · obtain ⟨q,hq⟩ := witness_exists ha (hu.sub (aux hx).1) (aux hx).2 x.2
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨1, fun h ↦ (hx h).elim⟩
  choose f hf using hex
  let T := D.image f \ u
  let g := fun x ↦ (f x, decide (f x ∈ x.1))
  have hi : Set.InjOn g (D : Set (Finset ℕ × Bool)) := by
    intro x hx y hy he
    obtain ⟨heq,hiff⟩ := Prod.mk.inj he
    rw [← heq] at hiff
    have hy' : Witness a y.1 y.2 (f x) := heq.symm ▸ hf y hy
    exact Prod.ext_iff.mpr ((hf x hx).uniq hu (by omega) (aux hx).1 (aux hy).1 hy'
      (by simpa using Bool.eq_iff_iff.mp hiff))
  have hm : Set.MapsTo g D ((T ×ˢ {false} ∪ u ×ˢ Finset.univ : Finset (ℕ × Bool)) : Set _) := by
    intro x hx
    apply Finset.mem_union.mpr
    by_cases h : f x ∈ u
    · exact Or.inr (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    have hn : f x ∉ x.1 := fun he ↦ h ((aux hx).1 he)
    exact Or.inl (Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,h⟩, by simp [g, hn]⟩)
  refine ⟨T, ?_, ?_⟩
  · intro q hq
    obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨hn, x.1, (aux hx).1, x.2, hf x hx⟩
  · have hc := (Finset.card_le_card_of_injOn g hm hi).trans (Finset.card_union_le _ _)
    have he : ∅ ∈ u.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    simpa [D, Finset.card_erase_of_mem he] using hc

end Binary

/-- An exponential lower bound in terms of the number of odd prime divisors of
    `k`, conditional on `a ^ k` being a center. -/
theorem Center.many_cubes {a k : ℕ} (h : Center (a ^ k)) (ha : a % 4 = 2) :
    ∃ T : Finset ℕ,
      (∀ q ∈ T, CubePrime a q ∧ q % 4 = 3 ∧ ¬q ∣ k ∧ q ∣ (a ^ k) ^ 2 - 1) ∧
      (2 ^ (oddSupport k).card - 1) * 2 ≤ T.card + (oddSupport k).card * 2 := by
  have hv := Binary.valid_oddSupport k
  obtain ⟨T,hT,hc⟩ := Binary.count a ha _ hv
  refine ⟨T,?_,hc⟩
  intro q hq
  obtain ⟨hn,s,hs,b,w⟩ := hT q hq
  have hdk : ¬ q ∣ k := fun hd ↦ hn (Finset.mem_erase.mpr
    ⟨by have := w.mod4; omega, mem_primeFactors.mpr ⟨w.prime,hd,h.base.2.2.ne'⟩⟩)
  have he := Binary.expo_dvd_of_subset hs
  refine ⟨w.cube (hv.sub hs) h he hdk, w.mod4, hdk, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact dvd_trans w.occurs (Nat.pow_sub_one_dvd_pow_sub_one _ he)

end Erdos364
