import Submission.TagProb

/-!
# Sparse table estimates on slots

A slot `i` reads the random table at `key i`. Only keys, not slots, are
independent. We count keys in the image of the selected slots. For a lower
bound on matches we retain the desired bit of *one* slot at each key: flags
need not be constant on a fiber.
-/

namespace Erdos138.TagProb

variable {ι A : Type*} [DecidableEq A]

/-- A fiber bound on `s` also holds on any selected witness set `t ⊆ s`. -/
theorem slot_fiber_bound_mono {s t : Finset ι} {key : ι → A} {d : ℕ}
    (ht : t ⊆ s)
    (hkey : ∀ a ∈ s.image key, (s.filter (fun i => key i = a)).card ≤ d) :
    ∀ a ∈ t.image key, (t.filter (fun i => key i = a)).card ≤ d := by
  intro a ha
  exact (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans
    (hkey a (Finset.image_subset_image ht ha))

/-- Up to a multiplicity factor, counting slots satisfying a predicate on
keys is bounded by counting *distinct* keys satisfying the predicate. -/
theorem card_filtered_slots_le_mul_keys (s : Finset ι) (key : ι → A) (d : ℕ)
    (hkey : ∀ a ∈ s.image key, (s.filter (fun i => key i = a)).card ≤ d)
    (p : A → Prop) [DecidablePred p] :
    (s.filter (fun i => p (key i))).card ≤ d * ((s.image key).filter p).card := by
  rw [Finset.filter_image]
  exact Finset.card_le_mul_card_image _ d
    (slot_fiber_bound_mono (Finset.filter_subset _ s) hkey)

/-- Select one flag at each key in the image. Any bit assignment that matches
this flag at a key matches a slot there. The selected flags work simultaneously
for all bit assignments; no default slot or inhabited slot type is needed. -/
theorem exists_key_flags_le_slot_matches (s : Finset ι) (key : ι → A) (flag : ι → Bool) :
    ∃ desired : A → Bool, ∀ bits : A → Bool,
      ((s.image key).filter (fun a => bits a = desired a)).card ≤
        (s.filter (fun i => bits (key i) = flag i)).card := by
  classical
  let rep (a : A) (ha : a ∈ s.image key) : ι := Classical.choose (Finset.mem_image.mp ha)
  have hrep (a : A) (ha : a ∈ s.image key) : rep a ha ∈ s ∧ key (rep a ha) = a :=
    Classical.choose_spec (Finset.mem_image.mp ha)
  let desired (a : A) : Bool := if ha : a ∈ s.image key then flag (rep a ha) else false
  refine ⟨desired, fun bits => ?_⟩
  apply le_trans (Finset.card_le_card (t := (s.filter (fun i => bits (key i) = flag i)).image key) ?_)
    Finset.card_image_le
  intro a ha
  obtain ⟨hai, hb⟩ := Finset.mem_filter.mp ha
  obtain ⟨his, hki⟩ := hrep a hai
  refine Finset.mem_image.mpr ⟨rep a hai, Finset.mem_filter.mpr ⟨his, ?_⟩, hki⟩
  rw [hki]
  simpa only [desired, dif_pos hai] using hb

variable [Fintype A] {R : ℕ}

/-- Upper tail with a general positive multiplicity bound and the sharper
numerator that counts only the distinct keys. -/
theorem pr_many_flipped_slots_image (hR : 2 ≤ R) (s : Finset ι) (key : ι → A)
    (d : ℕ) (hd : 0 < d)
    (hkey : ∀ a ∈ s.image key, (s.filter (fun i => key i = a)).card ≤ d) (u : ℝ) :
    Pr R (fun σ => u ≤ ((s.filter (fun i => (σ (key i)).val = 0)).card : ℝ)) ≤
      (2 : ℝ) ^ (s.image key).card / (R : ℝ) ^ (u / (d : ℝ)) := by
  apply le_trans (pr_mono ?_) (pr_many_flips hR (s.image key) (u / (d : ℝ)))
  intro σ hu
  have h := card_filtered_slots_le_mul_keys s key d hkey (fun a => (σ a).val = 0)
  have hc : ((s.filter (fun i => (σ (key i)).val = 0)).card : ℝ) ≤
      (d : ℝ) * (((s.image key).filter (fun a => (σ a).val = 0)).card : ℝ) := by
    exact_mod_cast h
  apply (div_le_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).2
  simpa only [mul_comm] using hu.trans hc

/-- Many flipped slots in a set of slots with at most two occurrences per key. -/
theorem pr_many_flipped_slots (hR : 2 ≤ R) (s : Finset ι) (key : ι → A)
    (hkey : ∀ a ∈ s.image key, (s.filter (fun i => key i = a)).card ≤ 2) (u : ℝ) :
    Pr R (fun σ => u ≤ ((s.filter (fun i => (σ (key i)).val = 0)).card : ℝ)) ≤
      (2 : ℝ) ^ s.card / (R : ℝ) ^ (u / 2) := by
  have h := pr_many_flipped_slots_image hR s key 2 (by decide) hkey u
  push_cast at h
  exact h.trans (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) Finset.card_image_le) (by positivity))

/-- Lower tail counting arbitrary slot-specific matches, with threshold given
by the number of *distinct* keys. No bound on fiber size is needed here. -/
theorem pr_few_matching_slots_image (hR : 2 ≤ R) (s : Finset ι) (key : ι → A)
    (flag : ι → Bool) :
    Pr R (fun σ => ((s.filter (fun i => decide ((σ (key i)).val = 0) = flag i)).card : ℝ) <
      ((s.image key).card : ℝ) / (4 * (R : ℝ))) ≤
      Real.exp (-((s.image key).card : ℝ) / (4 * (R : ℝ))) := by
  obtain ⟨desired, h⟩ := exists_key_flags_le_slot_matches s key flag
  apply le_trans (pr_mono ?_) (pr_few_matches hR (s.image key) desired)
  intro σ hσ
  exact lt_of_le_of_lt (by exact_mod_cast h (fun a => decide ((σ a).val = 0))) hσ

/-- Too few matches in a two-to-one family of slots. In particular `flag` may
specify opposite desired bits on the two slots reading a single table entry. -/
theorem pr_few_matching_slots (hR : 2 ≤ R) (s : Finset ι) (key : ι → A)
    (hkey : ∀ a ∈ s.image key, (s.filter (fun i => key i = a)).card ≤ 2)
    (flag : ι → Bool) :
    Pr R (fun σ => ((s.filter (fun i => decide ((σ (key i)).val = 0) = flag i)).card : ℝ) <
      (s.card : ℝ) / (8 * (R : ℝ))) ≤ Real.exp (-(s.card : ℝ) / (8 * (R : ℝ))) := by
  have hcard : (s.card : ℝ) ≤ 2 * ((s.image key).card : ℝ) := by
    exact_mod_cast Finset.card_le_mul_card_image s 2 hkey
  have hpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hsize : (s.card : ℝ) / (8 * (R : ℝ)) ≤ ((s.image key).card : ℝ) / (4 * (R : ℝ)) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  refine (pr_mono (fun _ hσ => lt_of_lt_of_le hσ hsize)).trans
    ((pr_few_matching_slots_image hR s key flag).trans ?_)
  exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hsize)

/-- A selected two-to-one family of witness slots suffices. Other slots
in `s` may have arbitrary multiplicities and flags. -/
theorem pr_few_matching_slots_of_subset (hR : 2 ≤ R) {t s : Finset ι} (ht : t ⊆ s)
    (key : ι → A) (hkey : ∀ a ∈ t.image key, (t.filter (fun i => key i = a)).card ≤ 2)
    (flag : ι → Bool) :
    Pr R (fun σ => ((s.filter (fun i => decide ((σ (key i)).val = 0) = flag i)).card : ℝ) <
      (t.card : ℝ) / (8 * (R : ℝ))) ≤ Real.exp (-(t.card : ℝ) / (8 * (R : ℝ))) := by
  refine (pr_mono ?_).trans (pr_few_matching_slots hR t key hkey flag)
  intro σ hσ
  have h := Finset.card_le_card
    (Finset.filter_subset_filter (fun i => decide ((σ (key i)).val = 0) = flag i) ht)
  exact lt_of_le_of_lt (by exact_mod_cast h) hσ

/-- Sparse flips are unlikely to erase `u` previously protected slots.
Apply this to just the witness set of the previously protected bit. -/
theorem pr_few_unflipped_slots (hR : 2 ≤ R) (s : Finset ι) (key : ι → A)
    (hkey : ∀ a ∈ s.image key, (s.filter (fun i => key i = a)).card ≤ 2) (u : ℝ) :
    Pr R (fun σ => ((s.filter (fun i => (σ (key i)).val ≠ 0)).card : ℝ) ≤ (s.card : ℝ) - u) ≤
      (2 : ℝ) ^ s.card / (R : ℝ) ^ (u / 2) := by
  refine (pr_mono ?_).trans (pr_many_flipped_slots hR s key hkey u)
  intro σ hσ
  have h : ((s.filter (fun i => (σ (key i)).val = 0)).card : ℝ) +
      ((s.filter (fun i => (σ (key i)).val ≠ 0)).card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (fun i => (σ (key i)).val = 0)
  dsimp at hσ ⊢
  linarith

end Erdos138.TagProb
