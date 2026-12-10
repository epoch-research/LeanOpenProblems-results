import Submission.Shifts

/-!
# Shifted, saturated two-layer families

We shift both layers at once. This preserves their cardinalities, the upper-shadow
condition, and exclusion of a matching in their union. Maximizing the total size and
then minimizing the sum of vertex labels gives a pair which is both shifted and
saturated for insertion into its upper layer.
-/

namespace Erdos1020.MaxPair
open Finset Shifts
open scoped FinsetFamily

section Shift
variable {α : Type*} [DecidableEq α]

private lemma shift_mono (i j : α) {F G : Finset (Finset α)} (h : F ⊆ G) :
    𝓒 {i} {j} F ⊆ 𝓒 {i} {j} G := by
  intro e he
  rcases UV.mem_compression.mp he with ⟨he, hc⟩ | ⟨_, f, hf, rfl⟩
  · exact UV.mem_compression.mpr (Or.inl ⟨h he, h hc⟩)
  · exact UV.compress_mem_compression (h hf)

/-- On different ranks, shifting a union is the union of the shifts. -/
theorem shift_union_of_sized {a b : ℕ} {A R : Finset (Finset α)} (i j : α)
    (ha : (A : Set (Finset α)).Sized a) (hb : (R : Set (Finset α)).Sized b) (hab : a ≠ b) :
    𝓒 {i} {j} (A ∪ R) = 𝓒 {i} {j} A ∪ 𝓒 {i} {j} R := by
  have disj {X Y : Finset (Finset α)} (hx : (X : Set (Finset α)).Sized a)
      (hy : (Y : Set (Finset α)).Sized b) : Disjoint X Y :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ hab ((hx h₁).symm.trans (hy h₂))
  have hd : Disjoint (𝓒 {i} {j} A) (𝓒 {i} {j} R) :=
    disj (ha.uvCompression (by simp)) (hb.uvCompression (by simp))
  symm
  apply eq_of_subset_of_card_le (union_subset (shift_mono i j subset_union_left)
    (shift_mono i j subset_union_right))
  simp [card_union_of_disjoint hd, card_union_of_disjoint (disj ha hb)]

variable [Fintype α]

private lemma compress_compl (i j : α) (e : Finset α) :
    UV.compress {j} {i} eᶜ = (UV.compress {i} {j} e)ᶜ := by
  by_cases hi : i ∈ e <;> by_cases hj : j ∈ e <;> simp [UV.compress, hi, hj]
  ext x
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all

private lemma compls_shift (i j : α) (F : Finset (Finset α)) :
    (𝓒 {i} {j} F)ᶜˢ = 𝓒 {j} {i} Fᶜˢ := by
  ext e
  rw [mem_compls, UV.mem_compression, UV.mem_compression, exists_compls_iff]
  simp only [mem_compls, compress_compl, compl_involutive.eq_iff]

/-- The upper shadow of a shifted family is contained in the shift of its upper shadow. -/
theorem upShadow_shift_subset (i j : α) (A : Finset (Finset α)) :
    ∂⁺ (𝓒 {i} {j} A) ⊆ 𝓒 {i} {j} (∂⁺ A) := by
  rw [← compls_subset_compls, ← shadow_compls, compls_shift, compls_shift, ← shadow_compls]
  apply UV.shadow_compression_subset_compression_shadow
  simp [UV.IsCompressed]

end Shift

/-- The candidate pairs, including a separate size lower bound on each layer. -/
private structure Admissible {m : ℕ} (r k a b : ℕ) (L U : Finset (Finset (Fin m))) : Prop where
  lo : (L : Set (Finset (Fin m))).Sized (r - 1)
  hi : (U : Set (Finset (Fin m))).Sized r
  shadow : ∂⁺ L ⊆ U
  noMatch : ¬ HasMatching (L ∪ U) k
  cardLo : a ≤ L.card
  cardHi : b ≤ U.card

private theorem Admissible.shift {m r k a b : ℕ} {L U : Finset (Finset (Fin m))}
    (h : Admissible r k a b L U) (hr : 1 ≤ r) (i j : Fin m) :
    Admissible r k a b (𝓒 {i} {j} L) (𝓒 {i} {j} U) where
  lo := h.lo.uvCompression (by simp)
  hi := h.hi.uvCompression (by simp)
  shadow := (upShadow_shift_subset i j L).trans (shift_mono i j h.shadow)
  noMatch := by
    rw [← shift_union_of_sized i j h.lo h.hi (by omega)]
    exact fun hm ↦ h.noMatch (hasMatching_of_shift hm)
  cardLo := by simpa using h.cardLo
  cardHi := by simpa using h.cardHi

private def weight {m : ℕ} (F : Finset (Finset (Fin m))) : ℕ :=
  ∑ e ∈ F, ∑ x ∈ e, x.val

/-- Only the edges that move contribute to the change in weight; each replaces `j` by `i`. -/
private lemma weight_shift_lt {m : ℕ} {i j : Fin m} (hij : i < j) {F : Finset (Finset (Fin m))}
    (hne : 𝓒 {i} {j} F ≠ F) : weight (𝓒 {i} {j} F) < weight F := by
  classical
  let c : Finset (Fin m) → Finset (Fin m) := UV.compress {i} {j}
  have hsplit : F.filter (c · ∈ F) ∪ F.filter (c · ∉ F) = F := filter_union_filter_not_eq _ _
  have hmoved : (F.filter (c · ∉ F)).Nonempty := by
    contrapose! hne
    rw [UV.compression, filter_image, show F.filter (c · ∉ F) = ∅ from hne, image_empty,
      union_empty]
    simpa [hne] using hsplit
  rw [UV.compression, weight, weight, sum_union UV.compress_disjoint, filter_image,
    sum_image UV.compress_injOn]
  conv_rhs => rw [← sum_filter_add_sum_filter_not F (c · ∈ F)]
  rw [add_lt_add_iff_left]
  refine sum_lt_sum_of_nonempty hmoved fun e he ↦ ?_
  obtain ⟨he, hc⟩ := mem_filter.mp he
  have hmove : UV.compress {i} {j} e ≠ e := fun h ↦ hc (by rwa [h])
  rw [UV.compress, ite_ne_right_iff] at hmove
  obtain ⟨⟨h₁, h₂⟩, _⟩ := hmove
  have hi : i ∉ e := by simpa using h₁
  have hj : j ∈ e := by simpa using h₂
  rw [UV.compress_of_disjoint_of_le h₁ h₂, sup_eq_union, union_singleton, sdiff_singleton_eq_erase,
    erase_insert_of_ne hij.ne, sum_insert (by simp [hi] : i ∉ e.erase j), ← add_sum_erase e Fin.val hj]
  exact Nat.add_lt_add_right (show i.val < j.val from hij) _

private lemma weight_shift_rigidity {m : ℕ} {i j : Fin m} (hij : i < j) (F : Finset (Finset (Fin m))) :
    weight (𝓒 {i} {j} F) ≤ weight F ∧
      (weight F ≤ weight (𝓒 {i} {j} F) → UV.IsCompressed {i} {j} F) := by
  by_cases h : 𝓒 {i} {j} F = F
  · exact ⟨by rw [h], fun _ ↦ h⟩
  · have hlt := weight_shift_lt hij h
    exact ⟨hlt.le, fun hle ↦ (hlt.not_ge hle).elim⟩

/-- Any matching-free pair of consecutive layers closed under one-point extensions from
below can be replaced by a pair at least as large in each layer. Both layers are left
shifted, and adding any new edge of rank `r` to the upper layer creates a `k`-matching. -/
theorem exists_shifted_saturated {m r k : ℕ} (hr : 1 ≤ r) (A R : Finset (Finset (Fin m)))
    (hA : (A : Set (Finset (Fin m))).Sized (r - 1)) (hR : (R : Set (Finset (Fin m))).Sized r)
    (hup : ∂⁺ A ⊆ R) (hno : ¬ HasMatching (A ∪ R) k) :
    ∃ A' R' : Finset (Finset (Fin m)), (A' : Set (Finset (Fin m))).Sized (r - 1) ∧
      (R' : Set (Finset (Fin m))).Sized r ∧ ∂⁺ A' ⊆ R' ∧ ¬ HasMatching (A' ∪ R') k ∧
      A.card ≤ A'.card ∧ R.card ≤ R'.card ∧ LeftShifted A' ∧ LeftShifted R' ∧
      ∀ e : Finset (Fin m), e.card = r → e ∉ R' → HasMatching (A' ∪ insert e R') k := by
  classical
  let Pair := Finset (Finset (Fin m)) × Finset (Finset (Fin m))
  let candidates : Finset Pair := univ.filter (fun p ↦ Admissible r k A.card R.card p.1 p.2)
  have memCand (p : Pair) : p ∈ candidates ↔ Admissible r k A.card R.card p.1 p.2 := mem_filter_univ p
  let size (p : Pair) := p.1.card + p.2.card
  let cost (p : Pair) := weight p.1 + weight p.2
  have h₀ : (A, R) ∈ candidates := (memCand _).mpr ⟨hA, hR, hup, hno, le_rfl, le_rfl⟩
  obtain ⟨p, hp, hmax⟩ := candidates.exists_max_image size ⟨_, h₀⟩
  let maxima := candidates.filter (fun q ↦ size q = size p)
  have hp' : p ∈ maxima := mem_filter.mpr ⟨hp, rfl⟩
  obtain ⟨⟨L, U⟩, hLU, hmin⟩ := maxima.exists_min_image cost ⟨_, hp'⟩
  obtain ⟨hcand, hsize⟩ := mem_filter.mp hLU
  have hg := (memCand _).mp hcand
  have fixed (i j : Fin m) (hij : i < j) : UV.IsCompressed {i} {j} L ∧ UV.IsCompressed {i} {j} U := by
    let q : Pair := (𝓒 {i} {j} L, 𝓒 {i} {j} U)
    have hq : q ∈ maxima := mem_filter.mpr ⟨(memCand q).mpr (hg.shift hr i j), by
      simpa [q, size] using hsize⟩
    have hcost := hmin q hq
    change weight L + weight U ≤ weight (𝓒 {i} {j} L) + weight (𝓒 {i} {j} U) at hcost
    obtain ⟨hl, hl'⟩ := weight_shift_rigidity hij L
    obtain ⟨hu, hu'⟩ := weight_shift_rigidity hij U
    exact ⟨hl' (by omega), hu' (by omega)⟩
  refine ⟨L, U, hg.lo, hg.hi, hg.shadow, hg.noMatch, hg.cardLo, hg.cardHi,
    fun i j h ↦ (fixed i j h).1, fun i j h ↦ (fixed i j h).2, ?_⟩
  intro e he heU
  by_contra hmiss
  have hq : (L, insert e U) ∈ candidates := by
    refine (memCand _).mpr ⟨hg.lo, ?_, hg.shadow.trans (subset_insert _ _), hmiss, hg.cardLo,
      hg.cardHi.trans (card_le_card (subset_insert _ _))⟩
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact he
    · exact hg.hi hf
  have hle := hmax _ hq
  rw [← hsize] at hle
  change L.card + (insert e U).card ≤ L.card + U.card at hle
  rw [card_insert_of_notMem heU] at hle
  omega

end Erdos1020.MaxPair
