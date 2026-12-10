import Submission.LowerJoin
/-!
# The finite cups--caps upper recurrence

Partition a regular family by endpoints of long cups. A cap in the endpoint
part can be extended on its left, unless the witnessing cup extends on its
right. Pascal's identity then gives the sharp binomial cups--caps bound.
-/
open EuclideanGeometry
namespace Erdos107.Upper
open Lower
variable {α : Type*} [DecidableEq α] {p : α → ℝ²}

lemma orient_trans {a b c d : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h₁ : 0 < orient a b c) (h₂ : 0 < orient b c d) :
    0 < orient a b d ∧ 0 < orient a c d := by
  have he₁ : (c 0 - b 0) * orient a b d =
      (d 0 - b 0) * orient a b c + (b 0 - a 0) * orient b c d := by
    unfold orient; ring
  have he₂ : (c 0 - b 0) * orient a c d =
      (d 0 - c 0) * orient a b c + (c 0 - a 0) * orient b c d := by
    unfold orient; ring
  constructor
  · have hh : 0 < (c 0 - b 0) * orient a b d := by
      rw [he₁]
      exact add_pos (mul_pos (sub_pos.mpr (hbc.trans hcd)) h₁)
        (mul_pos (sub_pos.mpr hab) h₂)
    exact (mul_pos_iff.mp hh).resolve_right (fun h ↦ (not_lt_of_ge (sub_nonneg.mpr hbc.le)) h.1) |>.2
  · have hh : 0 < (c 0 - b 0) * orient a c d := by
      rw [he₂]
      exact add_pos (mul_pos (sub_pos.mpr hcd) h₁)
        (mul_pos (sub_pos.mpr (hab.trans hbc)) h₂)
    exact (mul_pos_iff.mp hh).resolve_right (fun h ↦ (not_lt_of_ge (sub_nonneg.mpr hbc.le)) h.1) |>.2

lemma orient_trans_neg {a b c d : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h₁ : orient a b c < 0) (h₂ : orient b c d < 0) :
    orient a b d < 0 ∧ orient a c d < 0 := by
  have he₁ : (c 0 - b 0) * orient a b d =
      (d 0 - b 0) * orient a b c + (b 0 - a 0) * orient b c d := by
    unfold orient; ring
  have he₂ : (c 0 - b 0) * orient a c d =
      (d 0 - c 0) * orient a b c + (c 0 - a 0) * orient b c d := by
    unfold orient; ring
  constructor
  · have hh : (c 0 - b 0) * orient a b d < 0 := by
      rw [he₁]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (hbc.trans hcd)) h₁)
        (mul_neg_of_pos_of_neg (sub_pos.mpr hab) h₂)
    exact (mul_neg_iff.mp hh).resolve_right (fun h ↦ (not_lt_of_ge (sub_nonneg.mpr hbc.le)) h.1) |>.2
  · have hh : (c 0 - b 0) * orient a c d < 0 := by
      rw [he₂]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hcd) h₁)
        (mul_neg_of_pos_of_neg (sub_pos.mpr (hab.trans hbc)) h₂)
    exact (mul_neg_iff.mp hh).resolve_right (fun h ↦ (not_lt_of_ge (sub_nonneg.mpr hbc.le)) h.1) |>.2

lemma cup_insert_or {s : Finset α} {a c : α} (hp : Regular p)
    (hs : Cup p s) (ha : a ∈ s) (hmax : ∀ b ∈ s, p b 0 ≤ p a 0)
    (hac : p a 0 < p c 0) :
    Cup p (insert c s) ∨ ∃ b ∈ s, p b 0 < p a 0 ∧ orient (p b) (p a) (p c) < 0 := by
  classical
  by_cases hn : ∃ b ∈ s, p b 0 < p a 0 ∧ orient (p b) (p a) (p c) < 0
  · exact Or.inr hn
  left
  have hpos (b : α) (hb : b ∈ s) (hba : p b 0 < p a 0) :
      0 < orient (p b) (p a) (p c) := by
    rcases lt_or_gt_of_ne (hp.gp b a c hba hac) with hh | hh
    · exact False.elim (hn ⟨b, hb, hba, hh⟩)
    · exact hh
  intro x hx y hy z hz hxy hyz
  have hxs : x ∈ s := by
    rcases Finset.mem_insert.mp hx with rfl | hh
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (not_lt_of_ge (hmax y hy |>.trans hac.le) hxy)
    · exact hh
  have hys : y ∈ s := by
    rcases Finset.mem_insert.mp hy with rfl | hh
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact False.elim (lt_irrefl _ hyz)
      · exact False.elim (not_lt_of_ge (hmax z hz |>.trans hac.le) hyz)
    · exact hh
  rcases Finset.mem_insert.mp hz with rfl | hzs
  · by_cases hya : y = a
    · subst y; exact hpos x hxs hxy
    have hya' : p y 0 < p a 0 := lt_of_le_of_ne (hmax y hys) (hp.inj.ne hya)
    exact (orient_trans hxy hya' hac (hs x hxs y hys a ha hxy hya')
      (hpos y hys hya')).1
  · exact hs x hxs y hys z hzs hxy hyz

lemma cap_insert_left {s : Finset α} {a b z : α} (hp : Regular p)
    (hs : Cap p s) (ha : a ∈ s) (hb : b ∈ s) (hab : p a 0 < p b 0)
    (hmin : ∀ c ∈ s, p a 0 ≤ p c 0)
    (hnext : ∀ c ∈ s, c ≠ a → p b 0 ≤ p c 0)
    (hza : p z 0 < p a 0) (hzab : orient (p z) (p a) (p b) < 0) :
    Cap p (insert z s) := by
  classical
  have hstart (c : α) (hc : c ∈ s) (hac : p a 0 < p c 0) :
      orient (p z) (p a) (p c) < 0 := by
    by_cases hcb : c = b
    · simpa only [hcb] using hzab
    have hca : c ≠ a := fun he ↦ hac.ne (by rw [he])
    have hbc : p b 0 < p c 0 := lt_of_le_of_ne (hnext c hc hca) (hp.inj.ne (Ne.symm hcb))
    exact (orient_trans_neg hza hab hbc hzab (hs a ha b hb c hc hab hbc)).1
  intro x hx y hy w hw hxy hyw
  have hys : y ∈ s := by
    rcases Finset.mem_insert.mp hy with rfl | hh
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (not_lt_of_ge (hza.le.trans (hmin x hx)) hxy)
    · exact hh
  have hws : w ∈ s := by
    rcases Finset.mem_insert.mp hw with rfl | hh
    · exact False.elim (not_lt_of_ge (hza.le.trans (hmin y hys)) hyw)
    · exact hh
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · by_cases hya : y = a
    · subst y; exact hstart w hws hyw
    have hay : p a 0 < p y 0 := lt_of_le_of_ne (hmin y hys) (hp.inj.ne (Ne.symm hya))
    exact (orient_trans_neg hza hay hyw (hstart y hys hay)
      (hs a ha y hys w hws hay hyw)).2
  · exact hs x hxs y hys w hws hxy hyw

lemma cup_pair (a b : α) : Cup p {a, b} := by
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> linarith

lemma cap_pair (a b : α) : Cap p {a, b} := by
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> linarith

/-- The sharp binomial cardinal bound for a regular cup/cap-avoiding family. -/
theorem cupcap_bound (a b : ℕ) (hp : Regular p) (s : Finset α)
    (hu : ∀ t ⊆ s, Cup p t → t.card ≤ a + 1)
    (hc : ∀ t ⊆ s, Cap p t → t.card ≤ b + 1) :
    s.card ≤ (a + b).choose a := by
  classical
  induction a generalizing b s with
  | zero =>
      simp only [Nat.zero_add, Nat.choose_zero_right]
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra hxy
      have hh := hu {x, y} (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩) (cup_pair x y)
      simp [hxy] at hh
  | succ a ih =>
      induction b generalizing s with
      | zero =>
          simp only [Nat.add_zero, Nat.choose_self]
          apply Finset.card_le_one.mpr
          intro x hx y hy
          by_contra hxy
          have hh := hc {x, y} (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩) (cap_pair x y)
          simp [hxy] at hh
      | succ b ihb =>
          let A := s.filter (fun x ↦ ∃ v ⊆ s, Cup p v ∧ a + 1 < v.card ∧
            x ∈ v ∧ ∀ y ∈ v, p y 0 ≤ p x 0)
          have hAs : A ⊆ s := Finset.filter_subset _ _
          have hBcup : ∀ t ⊆ s \ A, Cup p t → t.card ≤ a + 1 := by
            intro t ht hcup
            by_contra hn
            have htpos : t.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x, hx, hmax⟩ := t.exists_max_image (fun x ↦ p x 0) htpos
            have hts : t ⊆ s := ht.trans Finset.sdiff_subset
            have hxA : x ∈ A := Finset.mem_filter.mpr
              ⟨hts hx, t, hts, hcup, by omega, hx, hmax⟩
            exact (Finset.mem_sdiff.mp (ht hx)).2 hxA
          have hAcap : ∀ t ⊆ A, Cap p t → t.card ≤ b + 1 := by
            intro t ht hcap
            by_contra hn
            have htpos : t.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x, hx, hmin⟩ := t.exists_min_image (fun x ↦ p x 0) htpos
            have hepos : (t.erase x).Nonempty := by
              apply Finset.card_pos.mp
              rw [Finset.card_erase_of_mem hx]
              omega
            obtain ⟨y, hy, hnext⟩ := (t.erase x).exists_min_image (fun x ↦ p x 0) hepos
            have hyt : y ∈ t := (Finset.mem_erase.mp hy).2
            have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
            have hxy : p x 0 < p y 0 := lt_of_le_of_ne (hmin y hyt) (hp.inj.ne (Ne.symm hyx))
            obtain ⟨v, hvs, hv, hvcard, hxv, hvmax⟩ := (Finset.mem_filter.mp (ht hx)).2
            have hyv : y ∉ v := fun hh ↦ (not_lt_of_ge (hvmax y hh)) hxy
            have hts : t ⊆ s := ht.trans hAs
            rcases cup_insert_or hp hv hxv hvmax hxy with hcup | ⟨z, hz, hzx, hdet⟩
            · have hh := hu (insert y v) (Finset.insert_subset_iff.mpr ⟨hts hyt, hvs⟩) hcup
              rw [Finset.card_insert_of_notMem hyv] at hh
              omega
            · have hzt : z ∉ t := fun hh ↦ (not_lt_of_ge (hmin z hh)) hzx
              have hcap' : Cap p (insert z t) :=
                cap_insert_left hp hcap hx hyt hxy hmin
                  (fun c hct hcx ↦ hnext c (Finset.mem_erase.mpr ⟨hcx, hct⟩)) hzx hdet
              have hh := hc (insert z t) (Finset.insert_subset_iff.mpr ⟨hvs hz, hts⟩) hcap'
              rw [Finset.card_insert_of_notMem hzt] at hh
              omega
          have hB := ih (b + 1) (s \ A) hBcup
            (fun t ht hcap ↦ hc t (ht.trans Finset.sdiff_subset) hcap)
          have hA := ihb A (fun t ht hcup ↦ hu t (ht.trans hAs) hcup) hAcap
          have hcard := Finset.card_sdiff_add_card_eq_card hAs
          have hchoose : (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) =
              (a + 1 + (b + 1)).choose (a + 1) := by
            rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ']
            congr 2; omega
          omega

/-- Every sufficiently large regular family has a prescribed cup or cap. -/
theorem cups_caps (a b : ℕ) (hp : Regular p) (s : Finset α)
    (hs : (a + b).choose a + 1 ≤ s.card) :
    (∃ t ⊆ s, t.card = a + 2 ∧ Cup p t) ∨
      (∃ t ⊆ s, t.card = b + 2 ∧ Cap p t) := by
  classical
  by_contra hn
  push Not at hn
  have hu : ∀ t ⊆ s, Cup p t → t.card ≤ a + 1 := by
    intro t ht hcup
    by_contra hh
    obtain ⟨v, hvt, hvc⟩ := Finset.exists_subset_card_eq (by omega : a + 2 ≤ t.card)
    exact hn.1 v (hvt.trans ht) hvc
      (fun x hx y hy z hz hxy hyz ↦ hcup x (hvt hx) y (hvt hy) z (hvt hz) hxy hyz)
  have hc : ∀ t ⊆ s, Cap p t → t.card ≤ b + 1 := by
    intro t ht hcap
    by_contra hh
    obtain ⟨v, hvt, hvc⟩ := Finset.exists_subset_card_eq (by omega : b + 2 ≤ t.card)
    exact hn.2 v (hvt.trans ht) hvc
      (fun x hx y hy z hz hxy hyz ↦ hcap x (hvt hx) y (hvt hy) z (hvt hz) hxy hyz)
  have := cupcap_bound a b hp s hu hc
  omega

end Erdos107.Upper
