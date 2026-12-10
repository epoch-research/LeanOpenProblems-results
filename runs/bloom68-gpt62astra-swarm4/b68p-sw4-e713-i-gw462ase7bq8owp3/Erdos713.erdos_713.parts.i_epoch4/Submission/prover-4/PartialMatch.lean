import Submission.GapGroup

/-!
# Partial matchings for approximate left translations

An edge `(x, y)` in a matching at `(g, r)` certifies that `g * x` is within
`r` of `y`. Composition joins edges at a common middle vertex, so its size
is at least the size of the intersection of the two middle projections.
-/

namespace E713.Scale

variable {U : Type*} [Group U]

/-- A partial one-to-one matching on `A` that approximates left multiplication by `g`. -/
structure PartialMatch (m : BiDist U) (A : Finset U) (g : U) (r : ℝ) where
  edges : Finset (↥A × ↥A)
  fst_inj : Set.InjOn Prod.fst (edges : Set (↥A × ↥A))
  snd_inj : Set.InjOn Prod.snd (edges : Set (↥A × ↥A))
  bound : ∀ p ∈ edges, m.d (g * p.1.val) p.2.val ≤ r

namespace PartialMatch

variable {m : BiDist U} {A : Finset U} {g k : U} {r s : ℝ}
variable (P : PartialMatch m A g r) (Q : PartialMatch m A k s)

open Classical in
/-- Reverse all the edges, obtaining a matching for the inverse translation. -/
noncomputable def symm : PartialMatch m A g⁻¹ r where
  edges := P.edges.image Prod.swap
  fst_inj := by
    intro x hx y hy h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg Prod.swap (P.snd_inj hp hq h)
  snd_inj := by
    intro x hx y hy h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg Prod.swap (P.fst_inj hp hq h)
  bound := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    calc
      m.d (g⁻¹ * p.2.val) p.1.val = m.d (g * (g⁻¹ * p.2.val)) (g * p.1.val) :=
        (m.mul_left g _ _).symm
      _ = m.d p.2.val (g * p.1.val) := by simp
      _ = m.d (g * p.1.val) p.2.val := m.symm _ _
      _ ≤ r := P.bound p hp

@[simp] theorem symm_card : P.symm.edges.card = P.edges.card := by
  classical
  exact Finset.card_image_of_injective _ Prod.swap_injective

open Classical in
/-- A joining pair consists of a `Q` edge followed by a `P` edge. -/
private noncomputable def joins :=
  (Q.edges ×ˢ P.edges).filter fun t ↦ t.1.2 = t.2.1

private theorem mem_joins {t : (↥A × ↥A) × (↥A × ↥A)} :
    t ∈ P.joins Q ↔ t.1 ∈ Q.edges ∧ t.2 ∈ P.edges ∧ t.1.2 = t.2.1 := by
  simp only [joins, Finset.mem_filter, Finset.mem_product, and_assoc]

private def ends (t : (↥A × ↥A) × (↥A × ↥A)) : ↥A × ↥A := (t.1.1, t.2.2)

private theorem joins_fst_inj : Set.InjOn (fun t ↦ (ends (A := A) t).1) (P.joins Q : Set _) := by
  intro t ht u hu h
  obtain ⟨htq, htp, htj⟩ := (P.mem_joins Q).1 ht
  obtain ⟨huq, hup, huj⟩ := (P.mem_joins Q).1 hu
  have hq := Q.fst_inj htq huq h
  exact Prod.ext hq (P.fst_inj htp hup (htj.symm.trans ((congrArg Prod.snd hq).trans huj)))

private theorem joins_snd_inj : Set.InjOn (fun t ↦ (ends (A := A) t).2) (P.joins Q : Set _) := by
  intro t ht u hu h
  obtain ⟨htq, htp, htj⟩ := (P.mem_joins Q).1 ht
  obtain ⟨huq, hup, huj⟩ := (P.mem_joins Q).1 hu
  have hp := P.snd_inj htp hup h
  exact Prod.ext (Q.snd_inj htq huq (htj.trans ((congrArg Prod.fst hp).trans huj.symm))) hp

open Classical in
/-- Compose from right to left: first follow `Q`, then `P`. The errors add. -/
noncomputable def comp : PartialMatch m A (g * k) (r + s) where
  edges := (P.joins Q).image ends
  fst_inj := by
    intro x hx y hy h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg ends (P.joins_fst_inj Q ht hu h)
  snd_inj := by
    intro x hx y hy h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg ends (P.joins_snd_inj Q ht hu h)
  bound := by
    intro x hx
    obtain ⟨⟨q, p⟩, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq, hp, hj⟩ := (P.mem_joins Q).1 ht
    change q.2 = p.1 at hj
    calc
      m.d ((g * k) * q.1.val) p.2.val = m.d (g * (k * q.1.val)) p.2.val := by rw [mul_assoc]
      _ ≤ m.d (g * (k * q.1.val)) (g * q.2.val) + m.d (g * q.2.val) p.2.val := m.triangle _ _ _
      _ = m.d (k * q.1.val) q.2.val + m.d (g * p.1.val) p.2.val := by rw [m.mul_left, hj]
      _ ≤ s + r := add_le_add (Q.bound q hq) (P.bound p hp)
      _ = r + s := add_comm _ _

omit [Group U] in
/-- Inclusion-exclusion inside the finite endpoint type. -/
private theorem card_add_le_inter [DecidableEq ↥A] (S T : Finset ↥A) :
    S.card + T.card ≤ (S ∩ T).card + A.card := by
  have hu : (S ∪ T).card ≤ A.card := by simpa only [Fintype.card_coe] using (S ∪ T).card_le_univ
  have he := Finset.card_union_add_card_inter S T
  omega

/-- The composite loses at most as many edges as there are missing middle vertices. -/
theorem comp_card : P.edges.card + Q.edges.card ≤ (P.comp Q).edges.card + A.card := by
  classical
  let S := P.edges.image Prod.fst
  let T := Q.edges.image Prod.snd
  have hS : S.card = P.edges.card := Finset.card_image_of_injOn P.fst_inj
  have hT : T.card = Q.edges.card := Finset.card_image_of_injOn Q.snd_inj
  have hmid : S ∩ T ⊆ (P.joins Q).image (fun t ↦ t.1.2) := by
    intro x hx
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨(q, p), (P.mem_joins Q).2 ⟨hq, hp, hqx.trans hpx.symm⟩, hqx⟩
  have hi : (S ∩ T).card ≤ (P.joins Q).card :=
    (Finset.card_le_card hmid).trans Finset.card_image_le
  have hc : (P.comp Q).edges.card = (P.joins Q).card :=
    Finset.card_image_of_injOn fun _ ht _ hu h ↦ P.joins_fst_inj Q ht hu (congrArg Prod.fst h)
  have h := card_add_le_inter S T
  omega

/-- Two matchings of total size greater than `A.card` share a first endpoint. -/
theorem shared (h : A.card < P.edges.card + Q.edges.card) :
    ∃ p ∈ P.edges, ∃ q ∈ Q.edges, p.1 = q.1 := by
  classical
  let S := P.edges.image Prod.fst
  let T := Q.edges.image Prod.fst
  have hS : S.card = P.edges.card := Finset.card_image_of_injOn P.fst_inj
  have hT : T.card = Q.edges.card := Finset.card_image_of_injOn Q.fst_inj
  have hi := card_add_le_inter S T
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (S ∩ T).card by omega)
  obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hx
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hs
  obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp ht
  exact ⟨p, hp, q, hq, hpx.trans hqx.symm⟩

/-- Deleting at most `H` vertices spoils at most `2 * H` matching edges. -/
theorem cross_good {B : Finset U} {H : ℕ} (hBA : B ⊆ A) (hH : A.card - B.card ≤ H)
    (hP : 2 * H < P.edges.card) : ∃ p ∈ P.edges, p.1.val ∈ B ∧ p.2.val ∈ B := by
  classical
  have bad_card (f : ↥A × ↥A → ↥A) (hf : Set.InjOn f (P.edges : Set _)) :
      (P.edges.filter fun p ↦ (f p).val ∉ B).card ≤ H := by
    calc
      _ ≤ (A \ B).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ (f p).val) ?_ ?_
        · intro p hp
          exact Finset.mem_sdiff.mpr ⟨(f p).property, (Finset.mem_filter.mp hp).2⟩
        · intro p hp q hq hpq
          exact hf (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 (Subtype.ext hpq)
      _ = A.card - B.card := Finset.card_sdiff_of_subset hBA
      _ ≤ H := hH
  let L := P.edges.filter fun p ↦ p.1.val ∉ B
  let R := P.edges.filter fun p ↦ p.2.val ∉ B
  by_contra hn
  have cover : P.edges ⊆ L ∪ R := by
    intro p hp
    by_cases h : p.1.val ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, fun h' ↦ hn ⟨p, hp, h, h'⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le L R)
  have hL : L.card ≤ H := bad_card Prod.fst P.fst_inj
  have hR : R.card ≤ H := bad_card Prod.snd P.snd_inj
  omega

end PartialMatch

end E713.Scale
