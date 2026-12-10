import FormalConjecturesUtil

/-! Finite row-mass estimates for a progression partitioned by its hash values. -/

open Finset
namespace Erdos138.RowRegime
variable {I A : Type*} [DecidableEq A]

/-- Positions of a finite sample with the specified row. -/
def fiber (s : Finset I) (g : I → A) (z : A) : Finset I := s.filter (g · = z)

/-- The number of positions of a sample in each row. -/
abbrev len (s : Finset I) (g : I → A) (z : A) : ℕ := (fiber s g z).card

/-- Sum of row lengths over any set of rows. -/
theorem sum_len (s : Finset I) (g : I → A) (T : Finset A) :
    ∑ z ∈ T, len s g z = (s.filter (g · ∈ T)).card :=
  Finset.sum_card_fiberwise_eq_card_filter s T g

/-- Real version, as the capped weights need not be integral. -/
theorem sum_len_real (s : Finset I) (g : I → A) (T : Finset A) :
    ∑ z ∈ T, (len s g z : ℝ) = ((s.filter (g · ∈ T)).card : ℝ) := by
  exact_mod_cast sum_len s g T

theorem sum_len_real_of_covers (s : Finset I) (g : I → A) (R : Finset A)
    (hR : ∀ t ∈ s, g t ∈ R) : ∑ z ∈ R, (len s g z : ℝ) = s.card := by
  rw [sum_len_real, Finset.filter_true_of_mem hR]

/-- A lower bound on a primary color's capped row weight survives deletion of exceptional rows.
The surviving witnesses can be *all* positions of that color in the nonexceptional rows,
not only artificially sampled positions. -/
theorem primary_witness (s : Finset I) (g : I → A) (R bad : Finset A)
    {cap h : ℝ} (hcap : 0 ≤ cap)
    (hR : h ≤ ∑ z ∈ R, min (len s g z : ℝ) cap) :
    h - (bad.card : ℝ) * cap ≤ ((s.filter (g · ∈ R \ bad)).card : ℝ) := by
  have ht := Finset.sum_sdiff (s₁ := R ∩ bad) (s₂ := R) (f := fun z => min (len s g z : ℝ) cap) Finset.inter_subset_left
  have heq : R \ (R ∩ bad) = R \ bad := by ext; simp_all
  rw [heq] at ht
  have hleft : (∑ z ∈ R \ bad, min (len s g z : ℝ) cap) ≤ _ := Finset.sum_le_sum (fun z _ => min_le_left (len s g z : ℝ) cap)
  rw [sum_len_real] at hleft
  have hd : ∑ z ∈ R ∩ bad, min (len s g z : ℝ) cap ≤ (bad.card : ℝ) * cap := calc
    _ ≤ (R ∩ bad).card • cap := Finset.sum_le_card_nsmul _ _ _ (fun _ _ => min_le_right _ _)
    _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right) : ((R ∩ bad).card : ℝ) ≤ bad.card) hcap
  linarith

/-- In the complementary case of small total capped mass, most of the actual sample
is in rows of length at least the cap; exceptional rows cost only their actual mass. -/
theorem medium_mass (s : Finset I) (g : I → A) (R bad : Finset A)
    {cap bound : ℝ} (hcap : 0 ≤ cap) (hbound : 0 ≤ bound)
    (hR : ∀ t ∈ s, g t ∈ R)
    (hbad : ∀ z ∈ R ∩ bad, (len s g z : ℝ) ≤ bound) :
    (s.card : ℝ) - (∑ z ∈ R, min (len s g z : ℝ) cap) - bad.card * bound ≤
      ∑ z ∈ ((R.filter fun z => cap ≤ (len s g z : ℝ)) \ bad), (len s g z : ℝ) := by
  classical
  let T := R.filter fun z => cap ≤ (len s g z : ℝ)
  let L := R.filter fun z => ¬cap ≤ (len s g z : ℝ)
  have htotal := Finset.sum_filter_add_sum_filter_not R (fun z => cap ≤ (len s g z : ℝ)) (fun z => (len s g z : ℝ))
  rw [sum_len_real_of_covers s g R hR] at htotal
  change (∑ z ∈ T, _) + (∑ z ∈ L, _) = (s.card : ℝ) at htotal
  have hl : ∑ z ∈ L, (len s g z : ℝ) ≤ ∑ z ∈ R, min (len s g z : ℝ) cap := calc
    _ = ∑ z ∈ L, min (len s g z : ℝ) cap := Finset.sum_congr rfl (fun z hz => (min_eq_left (not_le.mp (Finset.mem_filter.mp hz).2).le).symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => le_min (Nat.cast_nonneg _) hcap)
  have hs := Finset.sum_sdiff (s₁ := T ∩ bad) (s₂ := T) (f := fun z => (len s g z : ℝ)) Finset.inter_subset_left
  have heq : T \ (T ∩ bad) = T \ bad := by ext; simp_all
  rw [heq] at hs
  have hb : ∑ z ∈ T ∩ bad, (len s g z : ℝ) ≤ (bad.card : ℝ) * bound := calc
    _ ≤ (T ∩ bad).card • bound := Finset.sum_le_card_nsmul _ _ _ (fun z hz => hbad z (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp hz).2⟩))
    _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right) : ((T ∩ bad).card : ℝ) ≤ bad.card) hbound
  change _ ≤ ∑ z ∈ T \ bad, (len s g z : ℝ)
  linarith

/-- Aggregate per-row witness counts for an arbitrary (possibly post-XOR) bit. -/
theorem aggregate (s : Finset I) (g : I → A) (T : Finset A) (W : Finset I)
    {η mass : ℝ} (hη : 0 ≤ η)
    (hw : ∀ z ∈ T, η * (len s g z : ℝ) ≤ (len W g z : ℝ))
    (hm : mass ≤ ∑ z ∈ T, (len s g z : ℝ)) :
    η * mass ≤ ((W.filter (g · ∈ T)).card : ℝ) := by
  calc
    η * mass ≤ η * (∑ z ∈ T, (len s g z : ℝ)) := mul_le_mul_of_nonneg_left hm hη
    _ = _ := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum hw
    _ = _ := sum_len_real W g T

/-- Textbook three-case form with convenient slack. `cap`,`bound` are `k/R₁,k/R₀`
up to the callers' rounding conventions, and `bad` is the set of degenerate row labels.
Small inequalities on their cardinal products are the only parameter prerequisites. -/
theorem classify (s : Finset I) (g : I → A) (R bad : Finset A)
    {cap bound : ℝ} (hc : 0 ≤ cap) (hb : 0 ≤ bound) (hR : ∀ t ∈ s, g t ∈ R)
    (hbad : (bad.card : ℝ) * bound ≤ (s.card : ℝ)/4) :
    (s.card : ℝ)/4 ≤ (∑ z ∈ R, min (len s g z : ℝ) cap) ∨
    (∃ z ∈ R, bound ≤ (len s g z : ℝ)) ∨
    (s.card : ℝ)/2 ≤ ∑ z ∈ ((R.filter fun z => cap ≤ (len s g z : ℝ)) \ bad), (len s g z : ℝ) := by
  classical
  by_cases h : (s.card : ℝ)/4 ≤ ∑ z ∈ R, min (len s g z : ℝ) cap
  · exact Or.inl h
  by_cases hj : ∃ z ∈ R, bound ≤ (len s g z : ℝ)
  · exact Or.inr (Or.inl hj)
  refine Or.inr (Or.inr ?_)
  have hm := medium_mass s g R bad hc hb hR (fun z hz => le_of_not_ge (fun hu => hj ⟨z, (Finset.mem_inter.mp hz).1, hu⟩))
  linarith

end Erdos138.RowRegime
