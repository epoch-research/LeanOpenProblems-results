import Submission.Maynard.PolignacMultiples

/-!
# Dimension-independent strong Polignac counting

The finite pigeonhole and ordered-cover arguments are separated from their
numerical dimension.  Any qualitative fixed-tuple consecutive-prime theorem
in dimension `k` yields a strong Polignac difference from each admissible
`k`-tuple and a primorial-coprime finite count for every positive scaling
modulus.  The tuple theorem is an explicit hypothesis in this generic module.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.GeneralPolignac

open Maynard.StrongPolignac Maynard.PolignacTuples Maynard.PolignacMultiples
open Maynard.MovingGaps Maynard.GreedyDifferenceCover Maynard.NaturalDifferenceDensity
open Maynard.CoprimeBlockCount GPY.SelbergBridge GPY.SingularSubsets

/-- The qualitative fixed-tuple consecutive-prime property in dimension `k`. -/
def StrongTupleProperty (k : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = k → Admissible S →
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime

/-- Finite pigeonhole converts a qualitative consecutive-prime tuple theorem
into a repeatedly occurring consecutive gap among its pairwise differences. -/
theorem polignac_difference_of_tuple (S : Finset ℕ)
    (htuple : ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ IsPolignac (b - a) := by
  classical
  have hfreq : ∃ᶠ m : ℕ in atTop,
      ∃ ab ∈ S ×ˢ S, ab.1 < ab.2 ∧ primeGap m = ab.2 - ab.1 := by
    apply Filter.frequently_atTop.mpr
    intro M
    obtain ⟨n, hn, a, ha, b, hb, hab, hp, hq, hvoid⟩ :=
      htuple (Nat.nth Nat.Prime M)
    let m := Nat.count Nat.Prime (n + a)
    have hnth : Nat.nth Nat.Prime m = n + a := Nat.nth_count hp
    have hMm : M ≤ m := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1
      rw [hnth]
      exact hn.trans (Nat.le_add_right n _)
    have hpq : n + a < n + b := by omega
    have hgap := consecutive_gap_at_count hp hq hpq hvoid
    have heq : (n + b) - (n + a) = b - a := by omega
    refine ⟨m, hMm, (a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab, ?_⟩
    simpa only [m, heq] using hgap
  obtain ⟨ab, hab, hfreqab⟩ := (Filter.frequently_exists_finset (S ×ˢ S)).1 hfreq
  have habS := Finset.mem_product.mp hab
  obtain ⟨m₀, hm₀, hmprops⟩ := Filter.frequently_atTop.mp hfreqab 0
  have hlt : ab.1 < ab.2 := hmprops.1
  refine ⟨ab.1, habS.1, ab.2, habS.2, hlt, ?_⟩
  constructor
  · exact Nat.sub_pos_of_lt hlt
  · intro M
    obtain ⟨m, hm, hlt', hgap⟩ := Filter.frequently_atTop.mp hfreqab M
    exact ⟨m, hm, hgap⟩

theorem admissible_tuple_has_polignac_difference {k : ℕ} (hstar : StrongTupleProperty k)
    (S : Finset ℕ) (hcard : S.card = k) (hadm : Admissible S) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ IsPolignac (b - a) :=
  polignac_difference_of_tuple S (hstar S hcard hadm)

/-- Scaling any primorial-coprime admissible `k`-tuple preserves admissibility
and gives a recurring consecutive gap divisible by the scaling modulus. -/
theorem scaled_coprime_tuple_has_polignac {k : ℕ} (hstar : StrongTupleProperty k)
    (q : ℕ) (hq : 0 < q) (T : Finset ℕ) (hcard : T.card = k)
    (hcop : ∀ a ∈ T, (primorial k).Coprime a) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ IsPolignac (q * (y - x)) := by
  classical
  let f : ℕ → ℕ := fun x => q * x
  let S := T.image f
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Nat.mul_left_cancel hq hxy
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective T hinj]
    exact hcard
  have hTadm : Admissible T := primorial_coprime_admissible k T hcard hcop
  have hSadm : Admissible S := admissible_scale q T hTadm
  obtain ⟨x, hx, y, hy, hxy, hp⟩ :=
    admissible_tuple_has_polignac_difference hstar S hScard hSadm
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  have hxy₀ : x₀ < y₀ := (Nat.mul_lt_mul_left hq).mp hxy
  change IsPolignac (q * y₀ - q * x₀) at hp
  rw [← Nat.mul_sub_left_distrib] at hp
  exact ⟨x₀, hx₀, y₀, hy₀, hxy₀, hp⟩

/-- The exact finite primorial-coprime count, valid for any dimension whose
qualitative fixed-tuple consecutive-prime theorem is supplied. -/
theorem qScaled_count_finite {k : ℕ} (hk : 2 ≤ k) (hstar : StrongTupleProperty k)
    (q X : ℕ) (hq : 0 < q) :
    (X / primorial k) * (primorial k).totient ≤
      (k - 1) * (countUpTo (qScaledSet q) X + 1) := by
  classical
  let W := primorial k
  let A := (Finset.Icc 0 X).filter (fun a => W.Coprime a)
  have hA : ∀ x ∈ A, x ≤ X := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hpair : ∀ U : Finset ℕ, U ⊆ A → U.card = k →
      ∃ x ∈ U, ∃ y ∈ U, x < y ∧ y - x ∈ qScaledSet q := by
    intro U hUA hcard
    apply scaled_coprime_tuple_has_polignac hstar q hq U hcard
    intro a ha
    exact (Finset.mem_filter.mp (hUA ha)).2
  have hcover := eligible_card_le_difference_count (qScaledSet q) A X k hk hA hpair
  have hblocks := card_coprime_up_to_lower W X
  exact hblocks.trans hcover

#print axioms polignac_difference_of_tuple
#print axioms admissible_tuple_has_polignac_difference
#print axioms scaled_coprime_tuple_has_polignac
#print axioms qScaled_count_finite

end Maynard.GeneralPolignac
