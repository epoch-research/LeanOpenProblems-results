import Submission.Proof.Work.PolarClaims5

/-! # Counting ordinary incidences at split budget one

Each red row can have its own small-degree certificate or list of at most two maximal
nulls. Small blue populations are billed in that row; the remaining bill uses a single
packing estimate on a finite union of names, with repeated names counted only once.
-/

namespace Erdos1083.SplitBaseCount

open PolarClaims5 Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {d e f R L : ℕ} {X Y : Finset (Space V)}

open Classical in
/-- A row list's blue-small names cost at most their number times the richness threshold. -/
private theorem small_union_le (J : Finset (Space V)) (hJ : J.card ≤ 2) :
    ((J.filter fun M => ¬Rich Y (d - f) R L M).biUnion (inside Y)).card ≤
      2 * (L * R ^ (d - f - 1)) := by
  let T := J.filter fun M => ¬Rich Y (d - f) R L M
  calc
    _ ≤ T.card * (L * R ^ (d - f - 1)) :=
      card_biUnion_le_card_mul T (inside Y) _ fun _ hM => le_of_not_gt (mem_filter.mp hM).2
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hJ)

open Classical in
/-- Split base-case bound. `hrow` is a disjunction **for each row**. `hpack` is the
unfolded one-color `RichPacking` hypothesis with constant four. The lower bounds on `R`
and `L` match the geometric interface; the count needs neither these bounds nor red packing. -/
theorem ordinary_card_le_of_row_cover (hde : d - e = 1) (hf : f < d)
    (_hR : 1 ≤ R) (_hL : 2 ≤ L) (hX : X.card ≤ R)
    (hrow : ∀ U ∈ X, (Y.filter (Perp B U)).card ≤ 2 * R ^ (d - f - 1) ∨
      ∃ J : Finset (Space V), J.card ≤ 2 ∧ (∀ M ∈ J, MaxNull B d M ∧ U ≤ M) ∧
        ∀ S ∈ Y, Perp B U S → ∃ M ∈ J, S ≤ M)
    (hpack : ∀ J : Finset (Space V), (∀ M ∈ J, MaxNull B d M ∧ Rich Y (d - f) R L M) →
      (∑ M ∈ J, (inside Y M).card) ≤ 4 * R ^ (d - f)) :
    (ordinary B d e f R L X Y).card ≤ (2 + 6 * L) * R ^ (d - f) := by
  let q := R ^ (d - f - 1)
  let billable (M : Space V) := MaxNull B d M ∧ Rich Y (d - f) R L M ∧ ¬Rich X (d - e) R L M
  -- A row produces cheap blue endpoints and billable names covering its other ordinary flags.
  have parts (u : X) : ∃ A J : Finset (Space V), A.card ≤ (2 + 2 * L) * q ∧
      (∀ M ∈ J, billable M) ∧ ∀ S, (u.val, S) ∈ ordinary B d e f R L X Y →
        S ∈ A ∨ ∃ M ∈ J, u.val ≤ M ∧ S ≤ M := by
    rcases hrow u.val u.property with low | ⟨J, hsize, hmax, hcov⟩
    · refine ⟨Y.filter (Perp B u.val), ∅, low.trans (Nat.mul_le_mul_right q (by omega)),
        by simp, ?_⟩
      intro S hz
      obtain ⟨_, hS, hp, _⟩ := mem_flags.mp hz
      exact Or.inl (mem_filter.mpr ⟨hS, hp⟩)
    · let T := J.filter fun M => ¬Rich Y (d - f) R L M
      refine ⟨T.biUnion (inside Y), J.filter billable, ?_, fun _ h => (mem_filter.mp h).2, ?_⟩
      · calc
          _ ≤ 2 * (L * q) := small_union_le J hsize
          _ = (2 * L) * q := (mul_assoc ..).symm
          _ ≤ _ := Nat.mul_le_mul_right q (by omega)
      · intro S hz
        obtain ⟨_, hS, hp, hne⟩ := mem_flags.mp hz
        obtain ⟨M, hm, hs⟩ := hcov S hS hp
        obtain ⟨hM, hu⟩ := hmax M hm
        by_cases hb : Rich Y (d - f) R L M
        · have hr : ¬Rich X (d - e) R L M := fun h => hne ⟨M, hM, hu, hs, h, hb⟩
          exact Or.inr ⟨M, mem_filter.mpr ⟨hm, hM, hb, hr⟩, hu, hs⟩
        · exact Or.inl (mem_biUnion.mpr
            ⟨M, mem_filter.mpr ⟨hm, hb⟩, mem_inside.mpr ⟨hS, hs⟩⟩)
  choose A J hA hJ cover using parts
  let row (u : X) := {u.val} ×ˢ A u
  let K := X.attach.biUnion J
  let rect (M : Space V) := inside X M ×ˢ inside Y M
  have hK (M : Space V) (hm : M ∈ K) : billable M := by
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hm
    exact hJ u M hu
  have covered : ordinary B d e f R L X Y ⊆ X.attach.biUnion row ∪ K.biUnion rect := by
    rintro ⟨U, S⟩ hz
    obtain ⟨hU, hS, _⟩ := mem_flags.mp hz
    let u : X := ⟨U, hU⟩
    rcases cover u S hz with ha | ⟨M, hm, hu, hs⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨u, mem_attach ..,
        mem_product.mpr ⟨mem_singleton_self _, ha⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨M, mem_biUnion.mpr ⟨u, mem_attach .., hm⟩,
        mem_product.mpr ⟨mem_inside.mpr ⟨hU, hu⟩, mem_inside.mpr ⟨hS, hs⟩⟩⟩)
  have row_bill : (X.attach.biUnion row).card ≤ (2 + 2 * L) * R ^ (d - f) := by
    have hq : q * R = R ^ (d - f) := by
      change R ^ (d - f - 1) * R = _
      rw [← pow_succ, show d - f - 1 + 1 = d - f by omega]
    calc
      _ ≤ X.attach.card * ((2 + 2 * L) * q) :=
        card_biUnion_le_card_mul _ _ _ fun u _ => by simpa [row] using hA u
      _ ≤ R * ((2 + 2 * L) * q) := Nat.mul_le_mul_right _ (card_attach.le.trans hX)
      _ = _ := by rw [← hq]; ac_rfl
  -- Each billable rectangle has at most L red members. Pay for its blue members once in K.
  have rect_bill : (K.biUnion rect).card ≤ L * (4 * R ^ (d - f)) := by
    have red (M : Space V) (hm : M ∈ K) : (inside X M).card ≤ L := by
      have h : (inside X M).card ≤ L * R ^ (d - e - 1) := le_of_not_gt (hK M hm).2.2
      simpa only [hde, Nat.sub_self, pow_zero, mul_one] using h
    calc
      _ ≤ ∑ M ∈ K, (rect M).card := card_biUnion_le
      _ ≤ ∑ M ∈ K, L * (inside Y M).card := sum_le_sum fun M hm => by
        simpa only [rect, card_product] using Nat.mul_le_mul_right (inside Y M).card (red M hm)
      _ = L * ∑ M ∈ K, (inside Y M).card := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (hpack K fun M hm => ⟨(hK M hm).1, (hK M hm).2.1⟩)
  calc
    _ ≤ _ := card_le_card covered
    _ ≤ _ := card_union_le ..
    _ ≤ (2 + 2 * L) * R ^ (d - f) + L * (4 * R ^ (d - f)) := Nat.add_le_add row_bill rect_bill
    _ = _ := by ring

private theorem swap_mem (hB : B.IsSymm) {U S : Space V} (hz : (U, S) ∈ ordinary B d e f R L X Y) :
    (S, U) ∈ ordinary B d f e R L Y X := by
  obtain ⟨hU, hS, hp, hne⟩ := mem_flags.mp hz
  refine mem_flags.mpr ⟨hS, hU, (perp_iff ..).mpr ?_, ?_⟩
  · intro s hs u hu
    exact hB.eq_iff.mp ((perp_iff ..).mp hp u hu s hs)
  · rintro ⟨M, hM, hs, hu, hb, hr⟩
    exact hne ⟨M, hM, hu, hs, hr, hb⟩

/-- For a symmetric form, exchanging the colors and their orders preserves the ordinary count. -/
theorem ordinary_card_swap (hB : B.IsSymm) :
    (ordinary B d e f R L X Y).card = (ordinary B d f e R L Y X).card :=
  card_equiv (Equiv.prodComm _ _) fun ⟨_, _⟩ => ⟨swap_mem hB, swap_mem hB⟩

end Erdos1083.SplitBaseCount
