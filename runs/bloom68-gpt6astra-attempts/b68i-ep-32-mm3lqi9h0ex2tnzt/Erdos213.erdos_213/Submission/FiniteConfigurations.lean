import FormalConjecturesUtil

/-!
# Finite configurations for Erdős 213

These helpers define the admissibility conditions and relate their finite cardinalities.
They do not assert either the existence or the nonexistence of arbitrarily large
admissible configurations.
-/

open EuclideanGeometry

namespace Erdos213.Config

/-- No three collinear points, no four cospherical points, and integer pairwise distances.
Finiteness and cardinality are deliberately separate from this hereditary predicate. -/
def Admissible (S : Set ℝ²) : Prop :=
  NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))

/-- An admissible finite configuration of exactly `n` points. -/
def Exists (n : ℕ) : Prop :=
  ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ Admissible S

/-- Admissibility is inherited by arbitrary subsets. -/
theorem admissible_subset {S T : Set ℝ²} (hS : Admissible S) (hTS : T ⊆ S) :
    Admissible T := by
  refine ⟨Set.Triplewise.mono hTS hS.1, ?_, hS.2.2.mono hTS⟩
  rintro Q ⟨hQT, hQ⟩
  exact hS.2.1 Q ⟨hQT.trans hTS, hQ⟩

/-- Any smaller cardinality can be obtained by taking a subset. -/
theorem exists_of_le {m n : ℕ} (hn : Exists n) (hmn : m ≤ n) : Exists m := by
  obtain ⟨S, hSfin, hScard, hS⟩ := hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (hScard.symm ▸ hmn)
  exact ⟨T, hSfin.subset hTS, hTcard, admissible_subset hS hTS⟩

/-- Existence at every cardinality at least four is equivalent to unbounded cardinalities. -/
theorem all_ge_four_iff_unbounded :
    (∀ n : ℕ, 4 ≤ n → Exists n) ↔ (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ Exists n) := by
  constructor
  · intro h B
    exact ⟨max B 4, le_max_left _ _, h _ (le_max_right _ _)⟩
  · intro h n _
    obtain ⟨k, hnk, hk⟩ := h n
    exact exists_of_le hk hnk

/-- Negating existence at every size at least four is equivalent to a uniform finite bound. -/
theorem not_all_ge_four_iff_bounded :
    (¬ ∀ n : ℕ, 4 ≤ n → Exists n) ↔ (∃ B : ℕ, ∀ n : ℕ, Exists n → n ≤ B) := by
  classical
  rw [all_ge_four_iff_unbounded]
  constructor
  · intro h
    push Not at h
    obtain ⟨B, hB⟩ := h
    refine ⟨B, fun n hn => ?_⟩
    by_contra hle
    exact hB n (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hn
  · rintro ⟨B, hB⟩ h
    obtain ⟨n, hn, hex⟩ := h (B + 1)
    have := hB n hex
    omega

/-- A finite set with rational distances can be dilated by a positive natural-number
factor to give a finite set of the same size with integer distances. This independent
lemma works in any real normed vector space, without general-position assumptions. -/
theorem exists_pos_nat_scale_integer_distances {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} (hS : S.Finite)
    (hd : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ N : ℕ, 0 < N ∧
      let T := (fun p : V => (N : ℝ) • p) '' S
      T.Finite ∧ T.ncard = S.ncard ∧
        T.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  classical
  let := hS.fintype
  have hrat : ∀ p q : S, ∃ r : ℚ, (r : ℝ) = dist (p : V) (q : V) := by
    intro p q
    by_cases hpq : (p : V) = (q : V)
    · exact ⟨0, by simp [hpq]⟩
    · exact hd p.property q.property hpq
  choose r hr using hrat
  let N : ℕ := ∏ i : S × S, (r i.1 i.2).den
  have hN : 0 < N := Finset.prod_pos fun i _ => Rat.den_pos _
  refine ⟨N, hN, hS.image _, Set.ncard_image_of_injective _
    (smul_right_injective V (by exact_mod_cast hN.ne')), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
  have hdiv : (r ⟨p, hp⟩ ⟨q, hq⟩).den ∣ N :=
    Finset.dvd_prod_of_mem (fun i : S × S => (r i.1 i.2).den)
      (Finset.mem_univ (⟨p, hp⟩, ⟨q, hq⟩))
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨(k : ℤ) * (r ⟨p, hp⟩ ⟨q, hq⟩).num, ?_⟩
  rw [dist_smul₀, Real.norm_natCast, ← hr ⟨p, hp⟩ ⟨q, hq⟩, hk,
    Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  have hden : ((r ⟨p, hp⟩ ⟨q, hq⟩).den : ℝ) ≠ 0 := by
    exact_mod_cast (r ⟨p, hp⟩ ⟨q, hq⟩).den_nz
  field_simp

end Erdos213.Config
