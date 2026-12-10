import Mathlib

/-! # An eight-part, 143360-label deterministic palette

There are eight roles and all supports are transversals. A label has seven independently
adjustable tournament bits, a ballot for three other roles, and one of four copy indices.
An extension is made the unique winner of all comparisons, with any prescribed ballot.
It remains the winner when any unwanted incumbent is removed.
-/

namespace Erdos97.ChampionPalette

open Finset Function
noncomputable section

abbrev Role := Fin 8
private def others (r : Role) := (univ : Finset Role).erase r
abbrev Label := Σ r : Role, ↥((others r).powerset) × ↥((others r).powersetCard 3) × Fin 4

def role (v : Label) : Role := v.1
private def bits (v : Label) : Finset Role := v.2.1.val
private def vote (v : Label) : Finset Role := v.2.2.1.val

/-- Cardinality of the actual label type, not an asymptotic bound. -/
theorem label_count : Fintype.card Label = 143360 := by
  unfold Label
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _ : Role, (17920 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [Fintype.card_prod, Fintype.card_prod]
      repeat rw [Fintype.card_coe]
      rw [card_powersetCard, card_powerset, others, card_erase_of_mem (mem_univ _), card_univ]
      norm_num [Role, Nat.choose]
    _ = _ := by simp [Role]

/-- Larger vote order wins when the bits differ; smaller wins when they agree. -/
private def beats (a b : Label) : Prop :=
  role a ≠ role b ∧ ((role a < role b) ↔ ((role b ∈ bits a) ↔ (role a ∈ bits b)))

private lemma asymm_beats (a b : Label) : beats a b → ¬ beats b a := by
  intro ⟨hn,hh⟩ ⟨_,hh'⟩
  rcases lt_or_gt_of_ne hn with h | h
  · exact (not_lt_of_gt h) (hh'.mpr ((hh.mp h).symm))
  · exact (not_lt_of_gt h) (hh.mpr ((hh'.mp h).symm))

private def Champion (V : Finset Label) (w : Label) : Prop := w ∈ V ∧ ∀ v ∈ V, v ≠ w → beats w v
private lemma champion_unique {V : Finset Label} {v w : Label} (hv : Champion V v) (hw : Champion V w) :
    v = w := by
  by_contra h
  exact asymm_beats _ _ (hv.2 w hw.1 (Ne.symm h)) (hw.2 v hv.1 h)

private def marked (V : Finset Label) (w : Label) := insert w (V.filter fun v => role v ∈ vote w)
private def Good (V : Finset Label) (w : Label) : Prop := Champion V w ∧ (marked V w).card = 4
private def fallback (V : Finset Label) : Finset Label :=
  if h : 4 ≤ V.card then (exists_subset_card_eq h).choose else V

/-- A single designated subset on all supports, including those not used. -/
def palette (V : Finset Label) : Finset Label := by
  classical exact if h : ∃ w, Good V w then marked V h.choose else fallback V

theorem palette_subset (V : Finset Label) : palette V ⊆ V := by
  classical
  unfold palette
  split_ifs with h
  · exact insert_subset ((h.choose_spec.1).1) (filter_subset _ _)
  · unfold fallback; split_ifs with hc
    · exact (exists_subset_card_eq hc).choose_spec.1
    · rfl

theorem palette_card {V : Finset Label} (hc : 4 ≤ V.card) : (palette V).card = 4 := by
  classical
  unfold palette
  split_ifs with h
  · exact h.choose_spec.2
  · simpa only [fallback, dif_pos hc] using (exists_subset_card_eq hc).choose_spec.2

private lemma palette_of_good {V : Finset Label} {v : Label} (hv : Good V v) : palette V = marked V v := by
  classical
  have h : ∃ w, Good V w := ⟨v,hv⟩
  rw [palette, dif_pos h, champion_unique h.choose_spec.1 hv.1]

/-- At most one representative in each of the eight roles. -/
def Transversal (V : Finset Label) : Prop := Set.InjOn role V

private lemma in_roles {V Q : Finset Label} (hV : Transversal V) (hQ : Q ⊆ V) {v : Label} (hv : v ∈ V) :
    role v ∈ Q.image role ↔ v ∈ Q := by
  constructor
  · intro h
    obtain ⟨w,hw,h⟩ := mem_image.mp h
    exact hV (hQ hw) hv h ▸ hw
  · exact mem_image_of_mem _

theorem transversal_insert {e : Label} {V : Finset Label} (hV : Transversal V) (he : role e ∉ V.image role) :
    Transversal (insert e V) := by
  classical
  intro v hv w hw h
  by_cases hv' : v = e
  · by_cases hw' : w = e
    · exact hv'.trans hw'.symm
    · exact (he (mem_image.mpr ⟨w, (mem_insert.mp hw).resolve_left hw', h.symm.trans (congrArg role hv')⟩)).elim
  · by_cases hw' : w = e
    · exact (he (mem_image.mpr ⟨v, (mem_insert.mp hv).resolve_left hv', h.trans (congrArg role hw')⟩)).elim
    · exact hV ((mem_insert.mp hv).resolve_left hv') ((mem_insert.mp hw).resolve_left hw') h

/-- All three-element ballots over a transversal may be realized by four distinct
extensions. On *every* intermediate support containing the ballot and the new label,
including deletion of any of the other incumbents, the same four-set is designated. -/
theorem four_extensions (V Q : Finset Label) (htr : Transversal V) (hV : V.card ≤ 7)
    (hQV : Q ⊆ V) (hQ : Q.card = 3) :
    ∃ labels : Fin 4 ↪ Label, ∀ i, let e := labels i
      role e ∉ V.image role ∧ e ∉ V ∧ Transversal (insert e V) ∧
      ∀ T ⊆ V, Q ⊆ T → palette (insert e T) = insert e Q := by
  classical
  have small : (V.image role).card < (univ : Finset Role).card := by
    have := card_image_le (s := V) (f := role)
    simp [Role]; omega
  obtain ⟨r,hr⟩ := sdiff_nonempty_of_card_lt_card small
  have hnew : r ∉ V.image role := (mem_sdiff.mp hr).2
  have hro (v : Label) (hv : v ∈ V) : r ≠ role v := fun h => hnew (mem_image.mpr ⟨v,hv,h.symm⟩)
  have hsub : V.image role ⊆ others r := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hnew (h ▸ hx), mem_univ _⟩
  let S := V.filter fun v => (r < role v ↔ r ∈ bits v)
  let B := S.image role
  have hb : B ∈ (others r).powerset := mem_powerset.mpr ((image_subset_image (filter_subset _ _)).trans hsub)
  have hq : Q.image role ∈ (others r).powersetCard 3 := mem_powersetCard.mpr
    ⟨(image_subset_image hQV).trans hsub, (card_image_of_injOn (htr.mono hQV)).trans hQ⟩
  let add (i : Fin 4) : Label := ⟨r, ⟨B,hb⟩, ⟨Q.image role,hq⟩, i⟩
  let f : Fin 4 ↪ Label := ⟨add,fun _ _ h => congrArg (fun v : Label => v.2.2.2) h⟩
  refine ⟨f, ?_⟩
  intro i
  let e := f i
  have he : e ∉ V := fun h => hnew (mem_image_of_mem role h)
  refine ⟨hnew,he,transversal_insert htr hnew,?_⟩
  intro T hTV hQT
  have hbeat (v : Label) (hv : v ∈ V) : beats e v := by
    have hvb : role v ∈ B ↔ (r < role v ↔ r ∈ bits v) := by
      rw [show B = S.image role from rfl, in_roles htr (filter_subset _ _) hv]
      simp [hv]
    exact ⟨hro v hv, by change (r < role v) ↔ ((role v ∈ B) ↔ (r ∈ bits v)); rw [hvb]; tauto⟩
  have hw : Champion (insert e T) e := ⟨mem_insert_self _ _, fun v hv hn =>
    hbeat v (hTV ((mem_insert.mp hv).resolve_left hn))⟩
  have hmark : marked (insert e T) e = insert e Q := by
    ext v
    change (v ∈ insert e (filter (fun x => role x ∈ Q.image role) (insert e T))) ↔ _
    simp only [mem_insert, mem_filter]
    by_cases hh : v = e
    · simp [hh]
    · simp only [hh, false_or]
      constructor
      · rintro ⟨hv,hvote⟩; exact (in_roles htr hQV (hTV hv)).mp hvote
      · exact fun hv => ⟨hQT hv, mem_image_of_mem role hv⟩
  have hc : (marked (insert e T) e).card = 4 := by
    rw [hmark, card_insert_of_notMem (fun h => he (hQV h)), hQ]
  exact (palette_of_good ⟨hw,hc⟩).trans hmark

end
end Erdos97.ChampionPalette
