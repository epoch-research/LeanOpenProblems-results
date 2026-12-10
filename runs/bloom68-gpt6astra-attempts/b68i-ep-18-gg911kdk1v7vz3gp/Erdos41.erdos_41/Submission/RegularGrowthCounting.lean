import Submission.Preliminaries

/-!
# Finite signed-triple counting for the regular-growth argument

Only the kernel-checked full B3 and signed-sum lemmas from `Preliminaries`
are used here.  Ordered positive pairs cost a factor of two.
-/

open Set
open scoped BigOperators

namespace Erdos41Tools.RegularGrowth

/-- The finite set of points of `A` in `(L,U]`. -/
noncomputable def points (A : Set ℕ) (L U : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc L U).filter (fun a => a ∈ A)

@[simp] lemma mem_points (A : Set ℕ) (L U a : ℕ) :
    a ∈ points A L U ↔ a ∈ A ∧ L < a ∧ a ≤ U := by
  classical
  simp [points, and_comm]

lemma points_card (A : Set ℕ) (L U : ℕ) :
    (points A L U).card = (A ∩ Ioc L U).ncard := by
  have h : (points A L U : Set ℕ) = A ∩ Ioc L U := by
    ext a
    simp
  rw [← h]
  simp

/-- Unordered pair equality together with its orientation determines the
ordered pair.  Diagonal pairs are allowed. -/
lemma oriented_pair_eq {a b a' b' : ℕ}
    (hpair : ({a, b} : Multiset ℕ) = {a', b'})
    (hor : decide (a ≤ b) = decide (a' ≤ b')) : a = a' ∧ b = b' := by
  have hsum : a + b = a' + b' := by
    simpa using congrArg Multiset.sum hpair
  have hmem : a = a' ∨ a = b' := by
    have hm : a ∈ ({a', b'} : Multiset ℕ) := hpair ▸ (by simp)
    simpa using hm
  simp only [decide_eq_decide] at hor
  omega

/-- Count ordered signed triples from disjoint shells.  The signed value,
together with one orientation bit, is injective into `Fin H × Bool`. -/
lemma signed_triple_count_bound {ι : Type} [Fintype ι]
    (A : Set ℕ) (hA : NtupleCondition A 3) (H : ℕ)
    (S : ι → Finset ℕ) (W : ℕ → ℕ → Finset ℕ)
    (hS : ∀ i a, a ∈ S i → a ∈ A)
    (hdisj : ∀ i k a, a ∈ S i → a ∈ S k → i = k)
    (hW : ∀ i a, a ∈ S i → ∀ b, b ∈ S i → ∀ d, d ∈ W a b →
      d ∈ A ∧ a < d ∧ b < d ∧ d ≤ a + b ∧ a + b - H < d) :
    (∑ i, ∑ a : S i, ∑ b : S i, (W a.val b.val).card) ≤ 2 * H := by
  classical
  let X := Σ i : ι, Σ a : S i, Σ b : S i, W a.val b.val
  let f : X → Fin H × Bool := fun x =>
    (⟨x.2.1.val + x.2.2.1.val - x.2.2.2.val, by
      have h := hW x.1 x.2.1.val x.2.1.property
        x.2.2.1.val x.2.2.1.property x.2.2.2.val x.2.2.2.property
      omega⟩,
      decide (x.2.1.val ≤ x.2.2.1.val))
  have hf : Function.Injective f := by
    rintro ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩⟩
      ⟨k, ⟨a', ha'⟩, ⟨b', hb'⟩, ⟨d', hd'⟩⟩ heq
    have h := hW i a ha b hb d hd
    have h' := hW k a' ha' b' hb' d' hd'
    have hv := congrArg (fun x : Fin H × Bool => x.1.val) heq
    have hor := congrArg (fun x : Fin H × Bool => x.2) heq
    change a + b - d = a' + b' - d' at hv
    change decide (a ≤ b) = decide (a' ≤ b') at hor
    have hsum : a + b + d' = a' + b' + d := by omega
    obtain ⟨hp, hdEq⟩ := signed_sum_unique hA
      (hS i a ha) (hS i b hb) h.1 (hS k a' ha') (hS k b' hb') h'.1
      (by omega) (by omega) hsum
    obtain ⟨haEq, hbEq⟩ := oriented_pair_eq hp hor
    subst a'
    subst b'
    subst d'
    have hik := hdisj i k a ha ha'
    subst k
    rfl
  have hcard := Fintype.card_le_of_injective f hf
  simpa [X, Fintype.card_sigma, Nat.mul_comm] using hcard

/-- Exact real-valued version of the finite counting bound. -/
lemma signed_triple_count_bound_real {ι : Type} [Fintype ι]
    (A : Set ℕ) (hA : NtupleCondition A 3) (H : ℕ)
    (S : ι → Finset ℕ) (W : ℕ → ℕ → Finset ℕ)
    (hS : ∀ i a, a ∈ S i → a ∈ A)
    (hdisj : ∀ i k a, a ∈ S i → a ∈ S k → i = k)
    (hW : ∀ i a, a ∈ S i → ∀ b, b ∈ S i → ∀ d, d ∈ W a b →
      d ∈ A ∧ a < d ∧ b < d ∧ d ≤ a + b ∧ a + b - H < d) :
    (∑ i, ∑ a : S i, ∑ b : S i, ((W a.val b.val).card : ℝ)) ≤ 2 * (H : ℝ) := by
  exact_mod_cast signed_triple_count_bound A hA H S W hS hdisj hW

/-- Summing a window lower bound over all ordered pairs has no floor or
rounding loss. -/
lemma sum_window_lower (S : Finset ℕ) (W : ℕ → ℕ → Finset ℕ) {t D : ℝ}
    (hW : ∀ a ∈ S, ∀ b ∈ S, t ≤ D * ((W a b).card : ℝ)) :
    t * (S.card : ℝ) ^ 2 ≤
      D * (∑ a : S, ∑ b : S, ((W a.val b.val).card : ℝ)) := by
  classical
  have h : (∑ a : S, ∑ b : S, t) ≤
      ∑ a : S, ∑ b : S, D * ((W a.val b.val).card : ℝ) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact hW a.val a.property b.val b.property
  simpa [Finset.mul_sum, pow_two, mul_comm, mul_left_comm, mul_assoc] using h

/-- Combine a shell count and the sum of its window counts. -/
lemma shell_mass_lower {c j N m T : ℝ}
    (hc : 0 ≤ c) (hj : 0 < j) (hN : 0 ≤ N)
    (hShell : c * j * N ≤ 2 * m)
    (hWindows : c * N * m ^ 2 ≤ 54 * j ^ 2 * T) :
    c ^ 3 * N ^ 3 ≤ 216 * T := by
  have hsq : (c * j * N) ^ 2 ≤ (2 * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hShell 2
  have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ c * N by positivity)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hj)).mp
  nlinarith only [hmul, hWindows]

end Erdos41Tools.RegularGrowth
