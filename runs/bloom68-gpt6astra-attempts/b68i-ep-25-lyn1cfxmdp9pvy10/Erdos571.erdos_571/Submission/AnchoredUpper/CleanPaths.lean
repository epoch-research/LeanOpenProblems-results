import Submission.AnchoredUpper.Parameters
import Submission.RoleColorAveraging

/-! # Cleaning long paths and choosing their two anchors -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- Every short contiguous piece is good; the long path itself need not be good. -/
def Clean (f : ℕ → ℕ) (k : ℕ) {L : ℕ} (p : Path G L) : Prop :=
  ∀ a m, m ≤ k → ∀ h : a + m ≤ L, Good f (p.subpath a m h)

/-- A minimal nongood piece is heavy. -/
theorem clean_of_no_heavy (f : ℕ → ℕ) (k : ℕ) {L : ℕ} (p : Path G L)
    (h : ∀ l, l ≤ k → ∀ a (ha : a + l ≤ L), ¬ Heavy f (p.subpath a l ha)) :
    Clean f k p := by
  have main : ∀ m, m ≤ k → ∀ a (ha : a + m ≤ L), Good f (p.subpath a m ha) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm a ha
      by_contra hn
      apply h m hm a ha
      refine ⟨?_, hn⟩
      intro b r hr hrm hbr
      simpa only [Path.subpath_subpath] using ih r hrm (by omega) (a + b) (by omega)
  exact fun a m hm ha => main m hm a ha

theorem unclean_has_heavy (f : ℕ → ℕ) (k : ℕ) {L : ℕ} (p : Path G L)
    (hp : ¬ Clean f k p) :
    ∃ l : Fin (k + 1), ∃ (a : ℕ) (ha : a + l.val ≤ L), Heavy f (p.subpath a l.val ha) := by
  by_contra h
  apply hp
  apply clean_of_no_heavy
  intro l hl a ha hh
  exact h ⟨⟨l, by omega⟩, a, ha, hh⟩

/-- A useful monotonicity fact for subfamily cardinalities. -/
theorem card_subtype_mono {α : Type*} [Finite α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun x : {x // P x} => (⟨x.1, h x.1 x.2⟩ : {x // Q x}))
    (fun _ _ he => Subtype.ext (congrArg (fun x : {x // Q x} => x.val) he))

variable [Fintype V] [DecidableRel G.Adj]

/-- The extension/union bound after converting all degree powers to `δ`. -/
theorem bad_extension_bound (f : ℕ → ℕ) (k D δ : ℕ) (K η : ℝ)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hD : ∀ v, G.degree v ≤ D)
    (hreg : (D : ℝ) ≤ K * (δ : ℝ))
    (hheavy : ∀ l, 2 ≤ l → l ≤ k →
      (Nat.card {p : Path G l // Heavy f p} : ℝ) ≤
        η * (Fintype.card V : ℝ) * (δ : ℝ) ^ l) (l : Fin (k + 1)) :
    (Nat.card {p : Path G (k + 2) // ∃ (a : ℕ) (ha : a + l.val ≤ k + 2),
      Heavy f (p.subpath a l.val ha)} : ℝ) ≤
      (k + 3 : ℕ) * η * K ^ (k + 2) * (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2) := by
  by_cases hl : 2 ≤ l.val
  · have hcount := Path.card_has_subpath_property_le D hD (Heavy f : Path G l.val → Prop)
      (by omega : l.val ≤ k + 2)
    have hcountR : (Nat.card {p : Path G (k + 2) // ∃ (a : ℕ) (ha : a + l.val ≤ k + 2),
        Heavy f (p.subpath a l.val ha)} : ℝ) ≤
        ((k + 2 - l.val + 1 : ℕ) : ℝ) *
          (Nat.card {p : Path G l.val // Heavy f p} : ℝ) * (D : ℝ) ^ (k + 2 - l.val) := by
      exact_mod_cast hcount
    have hpow : (D : ℝ) ^ (k + 2 - l.val) ≤ K ^ (k + 2) * (δ : ℝ) ^ (k + 2 - l.val) := by
      calc
        _ ≤ (K * (δ : ℝ)) ^ (k + 2 - l.val) :=
          pow_le_pow_left₀ (Nat.cast_nonneg D) hreg _
        _ = K ^ (k + 2 - l.val) * (δ : ℝ) ^ (k + 2 - l.val) := mul_pow _ _ _
        _ ≤ K ^ (k + 2) * (δ : ℝ) ^ (k + 2 - l.val) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (Nat.sub_le _ _)) (by positivity)
    calc
      _ ≤ ((k + 2 - l.val + 1 : ℕ) : ℝ) *
          (Nat.card {p : Path G l.val // Heavy f p} : ℝ) * (D : ℝ) ^ (k + 2 - l.val) := hcountR
      _ ≤ (k + 3 : ℕ) * (η * (Fintype.card V : ℝ) * (δ : ℝ) ^ l.val) *
          (K ^ (k + 2) * (δ : ℝ) ^ (k + 2 - l.val)) :=
        mul_le_mul (mul_le_mul (by exact_mod_cast (show k + 2 - l.val + 1 ≤ k + 3 by omega))
          (hheavy l.val hl (by omega)) (by positivity) (by positivity)) hpow
          (by positivity) (by positivity)
      _ = (k + 3 : ℕ) * η * K ^ (k + 2) * (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2) := by
        have he : (δ : ℝ) ^ l.val * (δ : ℝ) ^ (k + 2 - l.val) = (δ : ℝ) ^ (k + 2) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : l.val ≤ k + 2)]
        calc
          _ = (k + 3 : ℕ) * η * K ^ (k + 2) * (Fintype.card V : ℝ) *
              ((δ : ℝ) ^ l.val * (δ : ℝ) ^ (k + 2 - l.val)) := by ring
          _ = _ := by rw [he]
  · have : IsEmpty {p : Path G (k + 2) // ∃ (a : ℕ) (ha : a + l.val ≤ k + 2),
        Heavy f (p.subpath a l.val ha)} := by
      refine ⟨?_⟩
      rintro ⟨p, a, ha, hh⟩
      exact hl hh.length_ge_two
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity

/-- A constant fraction of long paths has all length-at-most-`k` pieces good. -/
theorem many_clean_paths (f : ℕ → ℕ) (k D δ : ℕ) (K η : ℝ)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hδ : ∀ v, δ ≤ G.degree v)
    (hD : ∀ v, G.degree v ≤ D) (hreg : (D : ℝ) ≤ K * (δ : ℝ))
    (hδlarge : 2 * (k + 2) ≤ δ)
    (hsmall : (2 : ℝ) ^ (k + 3) * (k + 1 : ℕ) * (k + 3 : ℕ) * η * K ^ (k + 2) ≤ 1)
    (hheavy : ∀ l, 2 ≤ l → l ≤ k →
      (Nat.card {p : Path G l // Heavy f p} : ℝ) ≤
        η * (Fintype.card V : ℝ) * (δ : ℝ) ^ l) :
    (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2) ≤
      (2 : ℝ) ^ (k + 3) * (Nat.card {p : Path G (k + 2) // Clean f k p} : ℝ) := by
  classical
  let B : Path G (k + 2) → Fin (k + 1) → Prop := fun p l =>
    ∃ (a : ℕ) (ha : a + l.val ≤ k + 2), Heavy f (p.subpath a l.val ha)
  have hbad : (Nat.card {p : Path G (k + 2) // ¬ Clean f k p} : ℝ) ≤
      (k + 1 : ℕ) * ((k + 3 : ℕ) * η * K ^ (k + 2) *
        (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2)) := by
    calc
      _ ≤ (Nat.card {p : Path G (k + 2) // ∃ l, B p l} : ℝ) :=
        Nat.cast_le.mpr (card_subtype_mono (fun p hp => unclean_has_heavy f k p hp))
      _ ≤ ∑ l : Fin (k + 1), (Nat.card {p : Path G (k + 2) // B p l} : ℝ) := by
        exact_mod_cast sequence_card_exists_le_sum B
      _ ≤ ∑ _l : Fin (k + 1), ((k + 3 : ℕ) * η * K ^ (k + 2) *
          (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2)) :=
        Finset.sum_le_sum (fun l _ => bad_extension_bound f k D δ K η hK hη hD hreg hheavy l)
      _ = _ := by simp
  have htotal : (Nat.card (Path G (k + 2)) : ℝ) =
      (Nat.card {p : Path G (k + 2) // Clean f k p} : ℝ) +
      (Nat.card {p : Path G (k + 2) // ¬ Clean f k p} : ℝ) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Nat.cast_sub (Fintype.card_subtype_le (Clean f k))]
    ring
  have hlower : (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2) ≤
      (2 : ℝ) ^ (k + 2) * (Nat.card (Path G (k + 2)) : ℝ) := by
    exact_mod_cast Path.card_mul_two_pow_ge δ hδ (k + 2) hδlarge
  have hnoise := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2) by positivity)
  have hbad' := mul_le_mul_of_nonneg_left hbad (show 0 ≤ (2 : ℝ) ^ (k + 3) by positivity)
  rw [htotal] at hlower
  have htwo : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := pow_succ _ _
  rw [htwo] at hnoise hbad' ⊢
  nlinarith

/-- The explicit smallness choice, before choosing the recursive thresholds. -/
noncomputable def scarcityEpsilon (k : ℕ) (K : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ (k + 3) * (k + 1 : ℕ) * (k + 3 : ℕ) * K ^ (k + 2))

theorem scarcityEpsilon_spec (k : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    0 < scarcityEpsilon k K ∧ scarcityEpsilon k K ≤ 1 ∧
      (2 : ℝ) ^ (k + 3) * (k + 1 : ℕ) * (k + 3 : ℕ) *
        scarcityEpsilon k K * K ^ (k + 2) ≤ 1 := by
  have hden : 1 ≤ (2 : ℝ) ^ (k + 3) * (k + 1 : ℕ) * (k + 3 : ℕ) * K ^ (k + 2) := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast (show 1 ≤ k + 1 by omega))
      · exact_mod_cast (show 1 ≤ k + 3 by omega)
    · exact one_le_pow₀ hK
  have hp := lt_of_lt_of_le zero_lt_one hden
  refine ⟨one_div_pos.mpr hp, (div_le_one₀ hp).mpr hden, ?_⟩
  dsimp [scarcityEpsilon]
  have hn := ne_of_gt hp
  field_simp
  nlinarith

end AnchoredUpper
end Erdos571Proof
