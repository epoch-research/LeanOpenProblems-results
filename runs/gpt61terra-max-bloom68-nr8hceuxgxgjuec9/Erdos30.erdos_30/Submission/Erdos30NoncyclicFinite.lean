import FormalConjecturesUtil

/-!
# A finite, genuinely non-cyclic Sidon ruler

This file does not import the conjecture file.  It certifies the exact CRT
unit criterion for the Singer orbit family and one finite non-cyclic fibre
rearrangement.  Neither result asserts an asymptotic gap.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos30NoncyclicFinite

/-- One ordinary integer encoding of the rearranged 17 marks, translated to `[1,237]`. -/
def marks : Finset ℕ :=
  {1, 9, 11, 23, 42, 57, 60, 107, 120, 146, 184, 201, 207, 208, 212, 228, 237}

/-- The 17 source residues, belonging to a cyclic Singer ruler of order 16. -/
def source : Finset ℕ :=
  {39, 78, 91, 97, 101, 115, 131, 156, 182, 185, 187, 194, 202, 229, 230, 251, 262}

/-- Multiply by the unit 29 modulo 273, split `3a+i`, independently
rotate/reflect the three fibres, cut at 182, and translate by 1. -/
def rearrange (d : ℕ) : ℕ :=
  let n := (29 * d) % 273
  let i := n % 3
  let a := n / 3
  let shift := if i = 0 then 2 else if i = 1 then 84 else 72
  let b := if i = 1 then (91 - a) % 91 else a
  (91 * i + (b + shift) % 91 + 273 - 182) % 273 + 1

theorem multiplier_is_unit : Nat.Coprime 29 273 := by decide

theorem rearrange_image : source.image rearrange = marks := by decide

/- The following elementary CRT identities apply to the infinite Singer-orbit
family.  They certify *unitness only*, not a long gap. -/

/-- The factor `s²-s+1`, written without truncated subtraction. -/
def B (s : ℕ) : ℕ := s * (s - 1) + 1
/-- The complementary factor `(s²+s+1)(s⁴-s²+1)`. -/
def H (s : ℕ) : ℕ := (s^2 + s + 1) * (s^2 * (s-1) * (s+1) + 1)

theorem bh_identity (s : ℕ) :
    H s + B s * (2*s+3) = B s * (s^4+2*s^3+s^2) + 4 := by
  cases s with
  | zero => norm_num [H, B]
  | succ s =>
      simp only [H, B, Nat.succ_sub_one]
      ring

theorem b_odd (s : ℕ) : Odd (B s) := by
  rcases Nat.even_mul_pred_self s with ⟨k, hk⟩
  use k
  dsimp [B]
  omega

theorem bh_coprime (s : ℕ) : (B s).Coprime (H s) := by
  have htwo : (B s).Coprime 2 := Nat.coprime_two_right.mpr (b_odd s)
  have hfour : (B s).Coprime 4 := by
    simpa using htwo.pow_right 2
  apply (Nat.coprime_add_mul_left_right (B s) (H s) (2*s+3)).mp
  rw [bh_identity, Nat.coprime_mul_left_add_right]
  exact hfour

theorem singer_factor (s : ℕ) :
    (s^4)^2 + s^4 + 1 = B s * H s := by
  cases s with
  | zero => norm_num [H, B]
  | succ s =>
      simp only [H, B, Nat.succ_sub_one]
      ring

theorem h_mod_b (s : ℕ) : H s % B s = 4 % B s := by
  have h := congrArg (fun n : ℕ => n % B s) (bh_identity s)
  simpa [Nat.add_mod, Nat.mul_mod] using h

theorem unit_lift_iff (s t : ℕ) :
    (B s + H s*t).Coprime ((s^4)^2+s^4+1) ↔ t.Coprime (B s) := by
  rw [singer_factor, Nat.coprime_mul_iff_right, Nat.coprime_self_add_left,
      Nat.coprime_add_mul_left_left, Nat.coprime_mul_iff_left]
  constructor
  · intro hunit
    exact hunit.1.2
  · intro ht
    exact ⟨⟨(bh_coprime s).symm, ht⟩, bh_coprime s⟩


/-- Nondecreasing unordered pairs of marks. -/
def sortedPairs : Finset (ℕ × ℕ) :=
  (marks ×ˢ marks).filter (fun p => p.1 ≤ p.2)

private theorem sortedPairs_card : sortedPairs.card = 153 := by decide
private theorem pairSums_card : (sortedPairs.image (fun p => p.1 + p.2)).card = 153 := by decide

private theorem sum_injective : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) sortedPairs := by
  apply Finset.injOn_of_card_image_eq
  rw [pairSums_card, sortedPairs_card]

private theorem sorted_pair_mem {a b : ℕ} (ha : a ∈ marks) (hb : b ∈ marks) :
    (min a b, max a b) ∈ sortedPairs := by
  rcases le_total a b with hab | hba
  · simpa [sortedPairs, min_eq_left hab, max_eq_right hab, hab] using And.intro ha hb
  · simpa [sortedPairs, min_eq_right hba, max_eq_left hba, hba] using And.intro hb ha

theorem marks_sidon : IsSidon (marks : Set ℕ) := by
  intro a ha b hb c hc d hd hsum
  have hsort : (min a c, max a c) = (min b d, max b d) := by
    apply sum_injective (sorted_pair_mem ha hc) (sorted_pair_mem hb hd)
    dsimp
    simpa only [min_add_max] using hsum
  have hmin := congrArg Prod.fst hsort
  have hmax := congrArg Prod.snd hsort
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · simp only [min_eq_left hac, max_eq_right hac,
      min_eq_left hbd, max_eq_right hbd] at hmin hmax
    exact Or.inl ⟨hmin, hmax⟩
  · simp only [min_eq_left hac, max_eq_right hac,
      min_eq_right hdb, max_eq_left hdb] at hmin hmax
    exact Or.inr ⟨hmin, hmax⟩
  · simp only [min_eq_right hca, max_eq_left hca,
      min_eq_left hbd, max_eq_right hbd] at hmin hmax
    exact Or.inr ⟨hmax, hmin⟩
  · simp only [min_eq_right hca, max_eq_left hca,
      min_eq_right hdb, max_eq_left hdb] at hmin hmax
    exact Or.inl ⟨hmax, hmin⟩

theorem marks_card : marks.card = 17 := by decide

theorem marks_subset : marks ⊆ Finset.Icc 1 237 := by decide

/-- This is the same maximum-Sidon-cardinality expression used in the specification. -/
theorem finite_lower_bound : 17 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 237) := by
  classical
  have h : marks.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 237) := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr marks_subset, marks_sidon⟩
  simpa only [marks_card] using h

/-- The strictly positive excess is a *finite* result and has no asymptotic content. -/
theorem finite_positive_excess :
    (8 / 5 : ℝ) <
      (Finset.maxSidonSubsetCard (Finset.Icc 1 237) : ℝ) - Real.sqrt 237 := by
  have hc : (17 : ℝ) ≤ (Finset.maxSidonSubsetCard (Finset.Icc 1 237) : ℝ) := by
    exact_mod_cast finite_lower_bound
  have hs : Real.sqrt (237 : ℝ) < 77 / 5 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    norm_num
  linarith

/-- Reduction of the integer marks modulo the old cycle. -/
def residues : Finset (ZMod 273) := marks.image (fun a : ℕ => (a : ZMod 273))

/-- The rearrangement is genuinely non-cyclic: two cyclic differences coincide. -/
theorem not_cyclic_sidon : ¬ IsSidon (residues : Set (ZMod 273)) := by
  intro h
  have h57 : (57 : ZMod 273) ∈ residues := by decide
  have h11 : (11 : ZMod 273) ∈ residues := by decide
  have h228 : (228 : ZMod 273) ∈ residues := by decide
  have h1 : (1 : ZMod 273) ∈ residues := by decide
  have heq : (57 : ZMod 273) + 228 = 11 + 1 := by decide
  have hn1 : (57 : ZMod 273) ≠ 11 := by decide
  have hn2 : (57 : ZMod 273) ≠ 1 := by decide
  rcases h 57 h57 11 h11 228 h228 1 h1 heq with hh | hh
  · exact hn1 hh.1
  · exact hn2 hh.1

end Erdos30NoncyclicFinite
