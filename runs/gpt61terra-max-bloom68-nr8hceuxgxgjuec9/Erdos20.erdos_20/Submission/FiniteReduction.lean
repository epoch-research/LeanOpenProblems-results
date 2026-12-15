import Submission.Spec

/-!
# Finite-ground reduction for Erdős 20

For positive rank and threshold, the threshold predicate from `Erdos20.f`
is equivalent to its restriction to finite ground types.  This also gives
an exact exponential reformulation, conditional on threshold existence; that
condition is discharged in `Submission.FiniteSunflower`.

The Erdős 20 exponential statement remains unproved.  Neither of the two
unfinished conjecture declarations in `Submission.Spec` is used here.
-/

namespace Erdos20Analysis

open Set

/-- The very predicate whose natural-number infimum is `Erdos20.f`. -/
def Threshold (n k m : ℕ) : Prop :=
  ∀ {α : Type} (F : Set (Set α)),
    ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S

/-- The same predicate restricted to finite ground types. -/
def FiniteThreshold (n k m : ℕ) : Prop :=
  ∀ (α : Type) [Finite α] (F : Set (Set α)),
    ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S

theorem f_def (n k : ℕ) : Erdos20.f n k = sInf {m | Threshold n k m} := rfl

theorem threshold_mono {n k a b : ℕ} (h : Threshold n k a) (hab : a ≤ b) :
    Threshold n k b := by
  intro α F hF
  exact h F ⟨hF.1, hab.trans hF.2⟩

theorem threshold_implies_finite {n k m : ℕ} (h : Threshold n k m) :
    FiniteThreshold n k m := by
  intro α _ F hF
  exact h F hF

/-- For positive rank and positive threshold, arbitrary ground types reduce to
    the finite union of the (necessarily finite) family. -/
theorem finite_threshold_iff {n k m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Threshold n k m ↔ FiniteThreshold n k m := by
  constructor
  · exact threshold_implies_finite
  · intro ht α F hF
    have hFfinite : F.Finite := Set.finite_of_ncard_pos (hm.trans_le hF.2)
    have hmembers : ∀ A ∈ F, A.Finite := by
      intro A hA
      apply Set.finite_of_ncard_pos
      rw [hF.1 A hA]
      exact hn
    let U : Set α := ⋃₀ F
    have hU : U.Finite := hFfinite.sUnion hmembers
    let : Finite U := hU.to_subtype
    let up : Set α → Set U := fun A => Subtype.val ⁻¹' A
    let down : Set U → Set α := fun A => Subtype.val '' A
    have hdown_up : ∀ A ∈ F, down (up A) = A := by
      intro A hA
      apply Set.image_preimage_eq_of_subset
      rw [Subtype.range_coe]
      exact Set.subset_sUnion_of_mem hA
    have hup_inj : Set.InjOn up F := by
      intro A hA B hB hAB
      calc
        A = down (up A) := (hdown_up A hA).symm
        _ = down (up B) := congrArg down hAB
        _ = B := hdown_up B hB
    have hdown_inj : Function.Injective down :=
      Function.Injective.image_injective Subtype.val_injective
    let G : Set (Set U) := up '' F
    have hGcard : G.ncard = F.ncard := hup_inj.ncard_image
    have hGunif : ∀ A ∈ G, A.ncard = n := by
      intro A hA
      rcases hA with ⟨B, hB, rfl⟩
      calc
        (up B).ncard = B.ncard := by
          apply Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
          rw [Subtype.range_coe]
          exact Set.subset_sUnion_of_mem hB
        _ = n := hF.1 B hB
    obtain ⟨T, hTG, hTcard, hTsun⟩ := ht U G ⟨hGunif, hGcard.symm ▸ hF.2⟩
    let S : Set (Set α) := down '' T
    have hSF : S ⊆ F := by
      rintro A ⟨B, hBT, rfl⟩
      obtain ⟨C, hCF, hBC⟩ := hTG hBT
      rw [← hBC, hdown_up C hCF]
      exact hCF
    have hScard : S.ncard = k := by
      rw [show S = down '' T from rfl, Set.ncard_image_of_injective _ hdown_inj, hTcard]
    have hSsun : IsSunflower S := by
      obtain ⟨K, hK⟩ := hTsun
      refine ⟨down K, ?_⟩
      intro A hA B hB hne
      obtain ⟨A', hA', rfl⟩ := hA
      obtain ⟨B', hB', rfl⟩ := hB
      have hne' : A' ≠ B' := fun h => hne (congrArg down h)
      change down A' ∩ down B' = down K
      rw [← Set.image_inter Subtype.val_injective]
      exact congrArg down (hK hA' hB' hne')
    exact ⟨S, hSF, hScard, hSsun⟩

/-- With nonempty threshold sets (known from the finite sunflower lemma for
    n > 0), the target is exactly an exponential finite-family bound. -/
theorem exponential_equivalence
    (hne : ∀ n k, 0 < n → {m | Threshold n k m}.Nonempty) :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → Erdos20.f n k < (c k) ^ n) ↔
    (∃ b : ℕ → ℕ, (∀ k, 0 < b k) ∧
      ∀ n k, 0 < n → FiniteThreshold n k ((b k) ^ n)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · intro k
      have := hc 1 k (by decide)
      simpa using (Nat.zero_le _).trans_lt this
    · intro n k hn
      have hf : Threshold n k (Erdos20.f n k) := by
        rw [f_def]
        exact Nat.sInf_mem (hne n k hn)
      exact threshold_implies_finite (threshold_mono hf (Nat.le_of_lt (hc n k hn)))
  · rintro ⟨b, hbpos, hb⟩
    refine ⟨fun k => b k + 1, ?_⟩
    intro n k hn
    have hm : 0 < (b k) ^ n := pow_pos (hbpos k) _
    have ht : Threshold n k ((b k) ^ n) := (finite_threshold_iff hn hm).2 (hb n k hn)
    have hf : Erdos20.f n k ≤ (b k) ^ n := by
      rw [f_def]
      exact Nat.sInf_le ht
    exact hf.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.ne_of_gt hn))

end Erdos20Analysis
