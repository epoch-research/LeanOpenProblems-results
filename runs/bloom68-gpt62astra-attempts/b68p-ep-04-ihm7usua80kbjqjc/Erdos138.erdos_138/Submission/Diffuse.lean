import Submission.Libraries

/-! # Counting keys and premask bits on light rows -/

namespace E138
open Finset

private theorem ct_eq_filter_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    ct P = (univ.filter P).card :=
  congrArg Finset.card (filter_congr_decidable univ P _)

/-- A multiplicity bound is only needed on the keys actually selected by `P`. -/
theorem ct_le_mul_card_image_filter {U : Type*} [DecidableEq U] {k n : ℕ}
    (P : Fin k → Prop) [DecidablePred P] (f : Fin k → U)
    (hf : ∀ x ∈ (univ.filter P).image f, ct (fun t => f t = x) ≤ n) :
    ct P ≤ n * ((univ.filter P).image f).card := by
  rw [ct_eq_filter_card P]
  apply card_le_mul_card_image
  intro x hx
  refine le_trans ?_ (hf x hx)
  rw [ct_eq_filter_card]
  exact card_le_card (filter_subset_filter _ (filter_subset ..))

private theorem ct_le_add_of_cover {k : ℕ} {P Q D : Fin k → Prop}
    (h : ∀ t, P t → Q t ∨ D t) : ct P ≤ ct Q + ct D := by
  classical
  unfold ct
  calc
    _ ≤ ((univ.filter Q) ∪ (univ.filter D)).card := by
      apply card_le_card
      intro t ht
      rcases h t (mem_filter.mp ht).2 with hq | hd
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hd⟩)
    _ ≤ _ := card_union_le ..

variable {Z : Type*} {k R : ℕ}

/-- Modular keys on light rows of default color `j` whose modulus does not divide `H`. -/
noncomputable def lightKeys (L E : ℕ) (ell : Z → ℕ) (c : Z → Bool)
    (w : Fin k → Z) (q : Fin k → Fin (R + 1)) (H : ℕ) (j : Bool) : Finset (Z × Fin (E + 1)) := by
  classical
  exact (univ.filter fun t => freq w (w t) < L ∧ (¬ ell (w t) ∣ H) ∧ c (w t) = j).image
    (modKey E ell w q)

/-- Use the row default unless the table flips it at the corresponding modular key. -/
def pre (E : ℕ) (ell : Z → ℕ) (c : Z → Bool) (g : Z → Fin (E + 1) → Bool)
    (x : Z × Fin (R + 1)) : Bool :=
  Bool.xor (c x.1) (g x.1 (residue E (ell x.1) x.2.val))

theorem lightKeys_card_le (L E : ℕ) (ell : Z → ℕ) (c : Z → Bool)
    (w : Fin k → Z) (q : Fin k → Fin (R + 1)) (H : ℕ) (j : Bool) :
    (lightKeys L E ell c w q H j).card ≤ k := by
  classical
  unfold lightKeys
  exact card_image_le.trans ((card_filter_le ..).trans (by simp))

section Light
variable {L E H T : ℕ} {ell : Z → ℕ} {c : Z → Bool}
    {w : Fin k → Z} {q : Fin k → Fin (R + 1)} {j : Bool}

theorem mem_lightKeys {x : Z × Fin (E + 1)} :
    x ∈ lightKeys L E ell c w q H j ↔ ∃ t, freq w (w t) < L ∧ (¬ ell (w t) ∣ H) ∧
      c (w t) = j ∧ modKey E ell w q t = x := by
  classical
  simp only [lightKeys, mem_image, mem_filter, mem_univ, true_and, and_assoc]

/-- Discard the positions on bad moduli, then use the modular multiplicity bound
on each remaining key. -/
theorem le_mul_lightKeys_card (hQ : QuadRows w q H)
    (hell : ∀ z, (ell z).Prime ∧ k < ell z ∧ ell z ≤ E) (hLT : L ≤ T)
    (hcolor : k ≤ 32 * ct (fun t => freq w (w t) < L ∧ c (w t) = j))
    (hdiv : 64 * ct (fun t => freq w (w t) < T ∧ ell (w t) ∣ H) ≤ k) :
    k ≤ 256 * (lightKeys L E ell c w q H j).card := by
  classical
  let good (t : Fin k) := freq w (w t) < L ∧ (¬ ell (w t) ∣ H) ∧ c (w t) = j
  have hcover : ct (fun t => freq w (w t) < L ∧ c (w t) = j) ≤
      ct good + ct (fun t => freq w (w t) < T ∧ ell (w t) ∣ H) := by
    apply ct_le_add_of_cover
    intro t ht
    by_cases hd : ell (w t) ∣ H
    · exact Or.inr ⟨ht.1.trans_le hLT, hd⟩
    · exact Or.inl ⟨ht.1, hd, ht.2⟩
  have hmult : ct good ≤ 2 * (lightKeys L E ell c w q H j).card := by
    unfold lightKeys
    apply ct_le_mul_card_image_filter
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨hp, hk, hE⟩ := hell (w t)
    exact ct_modKey_le_two hQ ell _ hp hk hE (mem_filter.mp ht).2.2.1
  omega

/-- Each unflipped light key has a witnessing time at which the premask keeps `j`. -/
theorem pre_count_of_lightKeys {g : Z → Fin (E + 1) → Bool}
    (hkeys : k ≤ 256 * (lightKeys L E ell c w q H j).card)
    (hkeep : (lightKeys L E ell c w q H j).card ≤
      2 * ((lightKeys L E ell c w q H j).filter fun p => g p.1 p.2 = false).card) :
    k ≤ 512 * ct (fun t => pre E ell c g (fullKey w q t) = j) := by
  classical
  have hct : ((lightKeys L E ell c w q H j).filter fun p => g p.1 p.2 = false).card ≤
      ct (fun t => pre E ell c g (fullKey w q t) = j) := by
    rw [lightKeys, filter_image, ct_eq_filter_card]
    refine card_image_le.trans (card_le_card ?_)
    intro t ht
    obtain ⟨ht, hg⟩ := mem_filter.mp ht
    have hc : c (w t) = j := (mem_filter.mp ht).2.2.2
    change g (w t) (residue E (ell (w t)) (q t).val) = false at hg
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [pre, fullKey, hg, Bool.xor_false] using hc⟩
  omega

end Light

/-- The distinct exact keys carrying the old color `j` in this test. -/
noncomputable def oldKeys (w : Fin k → Z) (q : Fin k → Fin (R + 1))
    (old : Z × Fin (R + 1) → Bool) (j : Bool) : Finset (Z × Fin (R + 1)) := by
  classical
  exact (univ.filter fun t => old (fullKey w q t) = j).image (fullKey w q)

variable {w : Fin k → Z} {q : Fin k → Fin (R + 1)} {old : Z × Fin (R + 1) → Bool} {j : Bool}

/-- A selected exact key comes from an actual time of the prescribed color. -/
theorem mem_oldKeys {x : Z × Fin (R + 1)} : x ∈ oldKeys w q old j ↔
    ∃ t, old (fullKey w q t) = j ∧ fullKey w q t = x := by
  classical
  simp only [oldKeys, mem_image, mem_filter, mem_univ, true_and]

/-- Passing from old-colored times to distinct exact keys costs at most a factor of two. -/
theorem le_mul_oldKeys_card {H m : ℕ} (hQ : QuadRows w q H) (hH : 0 < H)
    (hcount : k ≤ 512 * m * ct (fun t => old (fullKey w q t) = j)) :
    k ≤ 1024 * m * (oldKeys w q old j).card := by
  classical
  have hmult : ct (fun t => old (fullKey w q t) = j) ≤ 2 * (oldKeys w q old j).card := by
    unfold oldKeys
    exact ct_le_mul_card_image_filter _ (fullKey w q) fun x _ => ct_fullKey_le_two hQ hH x
  calc
    k ≤ 512 * m * ct (fun t => old (fullKey w q t) = j) := hcount
    _ ≤ 512 * m * (2 * (oldKeys w q old j).card) := Nat.mul_le_mul_left _ hmult
    _ = _ := by ring

end E138
