import Submission.RouteBase

/-! Finite incidence estimates with integer density denominators. -/
namespace T571.HeavyAux
open Finset
open scoped Classical
variable {α β : Type}

noncomputable def col (s : Finset α) (R : α → β → Prop) (y : β) := s.filter (R · y)
noncomputable def row (t : Finset β) (R : α → β → Prop) (x : α) := t.filter (R x)
noncomputable def mass (s : Finset α) (t : Finset β) (R : α → β → Prop) :=
  ∑ y ∈ t, (col s R y).card

theorem mass_rows (s : Finset α) (t : Finset β) (R : α → β → Prop) :
    mass s t R = ∑ x ∈ s, (row t R x).card :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm

/-- Pigeonhole, for a map with bounded multiplicities. -/
theorem count_cap {s : Finset α} {t : Finset β} (f : α → β) (h : ∀ a ∈ s, f a ∈ t)
    {F : ℕ} (hf : ∀ b ∈ t, (s.filter (fun a ↦ f a = b)).card ≤ F) : s.card ≤ t.card * F := by
  rw [card_eq_sum_card_fiberwise (f := f) h]
  exact t.sum_le_card_nsmul _ _ hf

/-- Delete entries of weight less than half the specified average. The surviving
set still occupies at least a `1/(2*q)` fraction of its ambient size. -/
theorem retain (s : Finset α) (w : α → ℕ) {mx my q : ℕ} (hx : 0 < mx)
    (hy : s.card ≤ my) (hw : ∀ x ∈ s, w x ≤ mx) (ht : mx*my ≤ q * ∑ x ∈ s, w x) :
    my ≤ (2*q) * (s.filter (fun x ↦ mx ≤ (2*q)*w x)).card := by
  classical
  let u := s.filter (fun x ↦ mx ≤ (2*q)*w x)
  have hus : u ⊆ s := filter_subset ..
  have h₁ : ∑ x ∈ s \ u, (2*q)*w x ≤ my*mx := by
    apply (sum_le_card_nsmul _ _ mx (fun x hx ↦ ?_)).trans (Nat.mul_le_mul_right mx
      ((card_le_card (sdiff_subset : s \ u ⊆ s)).trans hy))
    have h := mem_sdiff.mp hx
    have h' : ¬mx ≤ (2*q)*w x := fun e ↦ h.2 (mem_filter.mpr ⟨h.1,e⟩)
    omega
  have h₂ : ∑ x ∈ u, (2*q)*w x ≤ u.card*((2*q)*mx) :=
    u.sum_le_card_nsmul _ _ (fun x hx ↦ Nat.mul_le_mul_left _ (hw x (hus hx)))
  have h₃ := Finset.sum_sdiff (f := fun x ↦ (2*q)*w x) hus
  apply Nat.le_of_mul_le_mul_left (c := mx) _ hx
  change mx*my ≤ mx*((2*q)*u.card)
  have hsum : (2*q)*(∑ x ∈ s, w x) ≤ mx*my + mx*((2*q)*u.card) := by
    rw [Finset.mul_sum, ← h₃]; simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.add_le_add h₁ h₂
  rw [mul_assoc] at hsum
  omega

/-- Some row sees many columns if each column sees a positive fraction of the rows. -/
theorem best_row (s : Finset α) (t : Finset β) (R : α → β → Prop) {q : ℕ}
    (hs : s.Nonempty) (hc : ∀ y ∈ t, s.card ≤ q*(col s R y).card) :
    ∃ x ∈ s, t.card ≤ q*(row t R x).card := by
  obtain ⟨x,hx,hm⟩ := s.exists_max_image (fun x ↦ (row t R x).card) hs
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left (c := s.card) ?_ hs.card_pos⟩
  calc
    s.card*t.card = t.card*s.card := Nat.mul_comm ..
    _ ≤ ∑ y ∈ t, q*(col s R y).card := t.card_nsmul_le_sum _ _ hc
    _ = q*mass s t R := (mul_sum ..).symm
    _ ≤ q*(s.card*(row t R x).card) := Nat.mul_le_mul_left _ (by
      rw [mass_rows]; exact s.sum_le_card_nsmul _ _ hm)
    _ = _ := by ring

/-- A dense rectangular incidence matrix contains a nonempty submatrix
with large row *and* column sums; the underlying types may coincide. -/
theorem core (s : Finset α) (t : Finset β) (R : α → β → Prop) (L : ℕ)
    (h : L*(s.card+t.card) < mass s t R) :
    ∃ a ⊆ s, ∃ b ⊆ t, a.Nonempty ∧ b.Nonempty ∧
      (∀ x ∈ a, L < (row b R x).card) ∧ (∀ y ∈ b, L < (col a R y).card) := by
  classical
  by_cases ha : ∀ x ∈ s, L < (row t R x).card
  · by_cases hb : ∀ y ∈ t, L < (col s R y).card
    · refine ⟨s,Subset.rfl,t,Subset.rfl,?_,?_,ha,hb⟩
      · rcases s.eq_empty_or_nonempty with rfl | hs
        · simp [mass_rows] at h
        · exact hs
      · rcases t.eq_empty_or_nonempty with rfl | ht
        · simp [mass] at h
        · exact ht
    · push Not at hb
      obtain ⟨y,hy,hle⟩ := hb
      have he := t.sum_erase_add (fun y ↦ (col s R y).card) hy
      change mass s (t.erase y) R + _ = mass s t R at he
      have hc := card_erase_add_one hy
      have hc' : L*(s.card+t.card) = L*(s.card+(t.erase y).card)+L := by rw [← hc]; ring
      obtain ⟨a,has,b,hbt,H⟩ := core s (t.erase y) R L (by omega)
      exact ⟨a,has,b,hbt.trans (erase_subset ..),H⟩
  · push Not at ha
    obtain ⟨x,hx,hle⟩ := ha
    have he := s.sum_erase_add (fun x ↦ (row t R x).card) hx
    rw [← mass_rows, ← mass_rows] at he
    have hc := card_erase_add_one hx
    have hc' : L*(s.card+t.card) = L*((s.erase x).card+t.card)+L := by rw [← hc]; ring
    obtain ⟨a,has,b,hbt,H⟩ := core (s.erase x) t R L (by omega)
    exact ⟨a,has.trans (erase_subset ..),b,hbt,H⟩
termination_by s.card + t.card
decreasing_by all_goals omega

end T571.HeavyAux
