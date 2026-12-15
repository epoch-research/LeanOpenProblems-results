import Submission.Shift
import Submission.Interpolation

/-!
# Reduction to adjacent levels

On `r*k - 1` points, compare the count at level `r-1` to the deficit at level `r`.
This suffices uniformly in the number of additional vertices: on a shifted family,
all nonempty outside traces can be bounded using the same proportion of a star.
-/

namespace Erdos1020

open Finset

/-- The number of `j`-sets meeting a fixed `s`-set. -/
def starSize (m s j : ℕ) : ℕ := m.choose j - (m - s).choose j

/-- The adjacent-level inequality needed at a given edge size and matching number. -/
def Adjacent (r k : ℕ) : Prop :=
  ∀ {n : ℕ} (S : Finset (Fin n)) (_ : S.card = r * k - 1)
    (F B : Finset (Finset (Fin n))), F ⊆ S.powersetCard r → B ⊆ S.powersetCard (r - 1) →
    (∀ b ∈ B, ∀ e ∈ S.powersetCard r, b ⊆ e → e ∈ F) →
    (¬ ∃ (i₀ : Fin k) (g : Fin k → Finset (Fin n)), g i₀ ∈ B ∧
      (∀ i, i ≠ i₀ → g i ∈ F) ∧ Pairwise (fun i j ↦ Disjoint (g i) (g j))) →
    B.card * (S.card - (k - 1)).choose r ≤
      (S.powersetCard r \ F).card * starSize S.card (k - 1) (r - 1)

variable {n r k : ℕ}

private lemma starSize_pos {m s j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hs : 1 ≤ s) :
    0 < starSize m s j := by
  unfold starSize
  apply Nat.sub_pos_of_lt
  cases m with
  | zero => omega
  | succ m =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.choose_succ_succ]
      exact (Nat.choose_le_choose _ (show m + 1 - s ≤ m by omega)).trans_lt
        (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))

/-- The ratio bound also controls the lower level by itself, via the shadow of the
missing upper level. -/
private lemma bound_link {S : Finset (Fin n)} {s : ℕ} (hr : 1 ≤ r) (hsize : r ≤ S.card - s)
    {F B : Finset (Finset (Fin n))} (hB : B ⊆ S.powersetCard (r - 1))
    (hext : ∀ b ∈ B, ∀ e ∈ S.powersetCard r, b ⊆ e → e ∈ F)
    (hratio : B.card * (S.card - s).choose r ≤
      (S.powersetCard r \ F).card * starSize S.card s (r - 1)) :
    B.card ≤ starSize S.card s (r - 1) := by
  let D := S.powersetCard r \ F
  by_cases hd : D.card ≤ (S.card - s).choose r
  · apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hsize)
    exact hratio.trans (by rw [Nat.mul_comm (starSize _ _ _)]; exact Nat.mul_le_mul_right _ hd)
  have hD : Set.Sized r (D : Set (Finset (Fin n))) := fun e he ↦
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hle : S.card - s ≤ n := (Nat.sub_le _ _).trans (by simpa using card_le_univ S)
  have hkk := kruskal_katona_lovasz_form hr hsize hle hD (le_of_not_ge hd)
  have hsub : shadow^[1] D ⊆ S.powersetCard (r - 1) \ B := by
    intro b hb
    obtain ⟨e, he, hbe, hed⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hb
    obtain ⟨her, hn⟩ := mem_sdiff.mp he
    obtain ⟨hes, hc⟩ := mem_powersetCard.mp her
    rw [card_sdiff_of_subset hbe] at hed
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hbe.trans hes, by omega⟩,
      fun h ↦ hn (hext b h e her hbe)⟩
  have hcard := card_sdiff_add_card_eq_card hB
  rw [card_powersetCard] at hcard
  have := hkk.trans (card_le_card hsub)
  unfold starSize
  omega

private def Shifted (G : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ G, ∀ x ∈ e, ∀ y : Fin n, y < x → y ∉ e → insert y (e.erase x) ∈ G

private lemma Shifted.replace_all {G : Finset (Finset (Fin n))} (h : Shifted G)
    {e v : Finset (Fin n)} (he : e ∈ G) (hc : v.card = e.card)
    (hlt : ∀ x ∈ e \ v, ∀ y ∈ v \ e, y < x) : v ∈ G := by
  by_cases hsub : e ⊆ v
  · rwa [← eq_of_subset_of_card_le hsub hc.le]
  obtain ⟨x, hx, hxv⟩ := not_subset.mp hsub
  obtain ⟨y, hy, hye⟩ := not_subset.mp
    (show ¬ v ⊆ e from fun h' ↦ hsub (eq_of_subset_of_card_le h' hc.ge).ge)
  have hg := h e he x hx y (hlt x (mem_sdiff.mpr ⟨hx, hxv⟩) y (mem_sdiff.mpr ⟨hy, hye⟩)) hye
  have hlt' : ∀ a ∈ insert y (e.erase x) \ v, ∀ b ∈ v \ insert y (e.erase x), b < a := by
    simp only [mem_sdiff, mem_insert, mem_erase] at hlt ⊢
    grind
  have hc' : v.card = (insert y (e.erase x)).card := by
    rw [card_insert_of_notMem (by simp [hye]), card_erase_of_mem hx, hc]
    have := card_pos.mpr ⟨x, hx⟩
    omega
  exact h.replace_all hg hc' hlt'
termination_by (e \ v).card
decreasing_by
  apply card_lt_card
  refine ⟨?_, fun h' ↦ ?_⟩
  · simp only [subset_iff, mem_sdiff, mem_insert, mem_erase]
    grind
  · have ht := h' (mem_sdiff.mpr ⟨hx, hxv⟩)
    simp only [mem_sdiff, mem_insert, mem_erase] at ht
    grind

private def fiber (G : Finset (Finset (Fin n))) (S t : Finset (Fin n)) :=
  G.filter (fun e ↦ e \ S = t)

private lemma fiber_empty (G : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    fiber G S ∅ = G.filter (· ⊆ S) := by simp [fiber, sdiff_eq_empty_iff_subset]

private lemma fiber_card_sum (G : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    (G.filter (· ⊆ S)).card +
      ∑ t ∈ ((univ \ S).powerset.erase ∅), (fiber G S t).card = G.card := by
  rw [← fiber_empty, Nat.add_comm, sum_erase_add _ _ (by simp)]
  exact (card_eq_sum_card_fiberwise (f := (· \ S)) (s := G)
    (t := (univ \ S).powerset) (fun x _ ↦ mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) le_rfl))).symm

private lemma intersect_inj {G : Finset (Finset (Fin n))} {S t : Finset (Fin n)} :
    Set.InjOn (· ∩ S) (fiber G S t : Set (Finset (Fin n))) := by
  intro a ha b hb he
  have he' := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  change a ∩ S = b ∩ S at he
  ext x
  have h1 : x ∈ a ∩ S ↔ x ∈ b ∩ S := by rw [he]
  have h2 : x ∈ a \ S ↔ x ∈ b \ S := by rw [he']
  simp only [mem_inter, mem_sdiff] at h1 h2
  grind

private lemma fiber_extension {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, e.card = r)
    (h : Shifted G) {z : Fin n} {t e : Finset (Fin n)} (he : e ∈ fiber G (Iio z) t)
    (b : Finset (Fin n)) (hb : b ∈ (Iio z).powersetCard (r-1)) (hs : e ∩ Iio z ⊆ b)
    (hr : 1 ≤ r) : insert z b ∈ G := by
  obtain ⟨hbe, hbc⟩ := mem_powersetCard.mp hb
  have hg := (mem_filter.mp he).1
  refine h.replace_all hg ?_ ?_
  · have hz : z ∉ b := fun h' ↦ lt_irrefl _ (mem_Iio.mp (hbe h'))
    rw [card_insert_of_notMem hz, hbc, hG _ hg]; omega
  · intro x hx y hy
    obtain ⟨hx, hnx⟩ := mem_sdiff.mp hx
    have hzx : z < x := by
      rcases lt_trichotomy z x with h' | h' | h'
      · exact h'
      · exact (hnx (mem_insert.mpr (Or.inl h'.symm))).elim
      · exact (hnx (mem_insert.mpr (Or.inr (hs (mem_inter.mpr ⟨hx, mem_Iio.mpr h'⟩))))).elim
    rcases mem_insert.mp (mem_sdiff.mp hy).1 with rfl | hy
    · exact hzx
    · exact (mem_Iio.mp (hbe hy)).trans hzx

private def hit (T C : Finset (Fin n)) (j : ℕ) :=
  T.powersetCard j \ (T \ C).powersetCard j

private lemma hit_card {T C : Finset (Fin n)} (hCT : C ⊆ T) (j : ℕ) :
    (hit T C j).card = starSize T.card C.card j := by
  have hsub : (T \ C).powersetCard j ⊆ T.powersetCard j := by
    intro e he
    obtain ⟨hes, hc⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨hes.trans sdiff_subset, hc⟩
  rw [hit, card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset hCT, starSize]

private lemma hit_inside {S C : Finset (Fin n)} (j : ℕ) :
    (hit univ C j).filter (· ⊆ S) = hit S C j := by
  ext e
  simp only [hit, mem_filter, mem_sdiff, mem_powersetCard, subset_iff, mem_univ]
  grind

private lemma hit_fiber {S C t : Finset (Fin n)} (hCT : C ⊆ S) (ht : t ⊆ univ \ S)
    (htc : t.card ≤ r) :
    starSize S.card C.card (r - t.card) ≤ (fiber (hit univ C r) S t).card := by
  rw [← hit_card hCT]
  refine card_le_card_of_injOn (· ∪ t) ?_ ?_
  · intro b hb
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hb
    obtain ⟨hbs, hbc⟩ := mem_powersetCard.mp hp
    have hd : Disjoint b t := by
      exact disjoint_sdiff.mono hbs ht
    have hc : (b ∪ t).card = r := by rw [card_union_of_disjoint hd, hbc]; omega
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, ?_⟩, ?_⟩
    · intro hm
      apply hn
      refine mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨hbs hx, ?_⟩, hbc⟩
      exact (mem_sdiff.mp ((mem_powersetCard.mp hm).1 (mem_union_left t hx))).2
    · ext x
      have hd' : x ∈ t → x ∉ S := fun a ↦ (mem_sdiff.mp (ht a)).2
      simp only [mem_sdiff, mem_union]
      grind
  · intro a ha b hb he
    have ha' := (mem_powersetCard.mp (mem_sdiff.mp ha).1).1
    have hb' := (mem_powersetCard.mp (mem_sdiff.mp hb).1).1
    change a ∪ t = b ∪ t at he
    ext x
    have eq : x ∈ a ∪ t ↔ x ∈ b ∪ t := by rw [he]
    simp only [mem_union] at eq
    simp only [subset_iff, mem_sdiff] at ht ha' hb'
    grind

private lemma outside_le {G B : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, e.card = r)
    (h : Shifted G) {z : Fin n} {C : Finset (Fin n)} (hC : C ⊆ Iio z)
    (hr : 1 ≤ r) (hsize : r ≤ (Iio z).card - C.card)
    (hb : B = ((Iio z).powersetCard (r-1)).filter (fun b ↦ insert z b ∈ G))
    (hcard : B.card ≤ starSize (Iio z).card C.card (r-1)) :
    let S := Iio z
    let A := hit univ C r
    (G.card - (G.filter (· ⊆ S)).card) * starSize S.card C.card (r-1) ≤
      B.card * (A.card - (A.filter (· ⊆ S)).card) := by
  intro S A
  have hout (J : Finset (Finset (Fin n))) : J.card - (J.filter (· ⊆ S)).card =
      ∑ t ∈ ((univ \ S).powerset.erase ∅), (fiber J S t).card := by
    have := fiber_card_sum J S
    omega
  rw [hout, hout, sum_mul, mul_sum]
  apply sum_le_sum
  intro t ht
  by_cases hg : (fiber G S t).Nonempty
  · obtain ⟨e, he⟩ := hg
    have hc (x : Finset (Fin n)) (hx : x ∈ fiber G S t) : t.card + (x ∩ S).card = r := by
      have := card_sdiff_add_card_inter x S
      rw [(mem_filter.mp hx).2, hG _ (mem_filter.mp hx).1] at this
      exact this
    obtain ⟨hne, hs⟩ := mem_erase.mp ht
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    let J := (fiber G S t).image (· ∩ S)
    have hj : J ⊆ S.powersetCard (r - t.card) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      refine mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩
      have := hc x hx
      omega
    have hB : B ⊆ S.powersetCard (r-1) := by rw [hb]; exact filter_subset _ _
    have hext : ∀ g ∈ J, ∀ b ∈ S.powersetCard (r-1), g ⊆ b → b ∈ B := by
      intro g hg b hb' hgb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
      rw [hb]
      exact mem_filter.mpr ⟨hb', fiber_extension hG h hx b hb' hgb hr⟩
    have := sublevels_le (s := C.card) (by omega) ((Nat.sub_le r _).trans hsize) hj hB hext hcard
    rw [show J.card = (fiber G S t).card from card_image_of_injOn intersect_inj] at this
    exact this.trans (Nat.mul_le_mul_left _ (hit_fiber hC (mem_powerset.mp hs) (by have := hc e he; omega)))
  · rw [not_nonempty_iff_eq_empty.mp hg, card_empty, zero_mul]; exact Nat.zero_le _

private lemma combine_levels {L D d g g₀ a a₀ b B : ℕ}
    (hp : 0 < B) (h : b ≤ B) (hg : g₀ ≤ g) (ha : a₀ ≤ a)
    (hl : d + g₀ = L) (hs : D + a₀ = L)
    (h₁ : b * D ≤ d * B) (h₂ : (g - g₀) * B ≤ b * (a - a₀))
    : g ≤ max L a := by
  have ht : g * B + b * L ≤ L * B + b * a := by
    have hg' := congrArg (· * B) (Nat.sub_add_cancel hg)
    have ha' := congrArg (b * ·) (Nat.sub_add_cancel ha)
    have hl' := congrArg (· * B) hl
    have hs' := congrArg (b * ·) hs
    simp only [Nat.add_mul, Nat.mul_add] at hg' ha' hl' hs'
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rcases le_total a L with hal | hla
  · rw [max_eq_left hal]
    exact Nat.le_of_add_le_add_right (ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b hal) _))
  · rw [max_eq_right hla]
    have := Nat.mul_le_mul_left (B-b) hla
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm B, Nat.mul_comm B] at this
    have hba := Nat.mul_le_mul_right a h
    rw [Nat.mul_comm B] at hba
    have := Nat.mul_le_mul_right L h
    rw [Nat.mul_comm B] at this
    omega

/-- Lift the partition using an extra vertex, and count the inside and outside
parts with the same ratio. -/
private theorem shifted_upper (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r*k-1 < n)
    (hratio : Adjacent r k) {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) (h : Shifted G) :
    G.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  let z : Fin n := ⟨r*k-1, hn⟩
  let S := Iio z
  have hS : S.card = r * k - 1 := Fin.card_Iio _
  have hz : z ∉ S := by simp [S]
  have hsize : r ≤ S.card - (k - 1) := by
    rw [hS]
    have hm := Nat.mul_le_mul_right (k-1) hr
    rw [Nat.mul_sub r, Nat.mul_one] at hm
    omega
  let F := G.filter (· ⊆ S)
  let B := (S.powersetCard (r-1)).filter (fun b ↦ insert z b ∈ G)
  have hF : F ⊆ S.powersetCard r := by
    intro e he
    exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hG e (mem_filter.mp he).1⟩
  have hB : B ⊆ S.powersetCard (r-1) := filter_subset _ _
  have hext : ∀ b ∈ B, ∀ e ∈ S.powersetCard r, b ⊆ e → e ∈ F := by
    intro b hb e he hbe
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
    obtain ⟨hbs, hbc⟩ := mem_powersetCard.mp (hB hb)
    refine mem_filter.mpr ⟨h.replace_all (mem_filter.mp hb).2 ?_ ?_, hs⟩
    · rw [hc, card_insert_of_notMem (fun h ↦ hz (hbs h)), hbc]; omega
    · intro x hx y hy
      rcases mem_insert.mp (mem_sdiff.mp hx).1 with rfl | hx'
      · exact mem_Iio.mp (hs (mem_sdiff.mp hy).1)
      · exact ((mem_sdiff.mp hx).2 (hbe hx')).elim
  have h₁ := hratio S hS F B hF hB hext (by
    rintro ⟨i₀, g, h₀, hf, hd⟩
    have hsub : ∀ i, g i ⊆ S := by
      intro i
      by_cases h' : i = i₀
      · subst i
        exact (mem_powersetCard.mp (hB h₀)).1
      · exact (mem_filter.mp (hf i h')).2
    apply hm
    refine ⟨fun i ↦ if i = i₀ then insert z (g i) else g i, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h'
      · subst i; exact (mem_filter.mp h₀).2
      · exact (mem_filter.mp (hf i h')).1
    · intro i j hij
      have hd' : Disjoint (g i) (g j) := hd hij
      have hi : z ∉ g i := fun h ↦ hz (hsub i h)
      have hj : z ∉ g j := fun h ↦ hz (hsub j h)
      dsimp only
      split_ifs <;> simp [hi, hj, hd']; grind)
  have hbc := bound_link (by omega) hsize hB hext h₁
  obtain ⟨C, hC, hcc⟩ := exists_subset_card_eq (show k - 1 ≤ S.card by omega)
  have h₂ := outside_le (B := B) hG h hC (by omega) (by rw [hcc]; exact hsize) rfl
    (by rw [hcc]; exact hbc)
  dsimp only at h₂
  rw [hcc] at h₂
  have hinside : (S.powersetCard r \ F).card + F.card = S.card.choose r := by
    rw [card_sdiff_add_card_eq_card hF, card_powersetCard]
  have hstar : (S.card - (k-1)).choose r + ((hit univ C r).filter (· ⊆ S)).card = S.card.choose r := by
    rw [hit_inside, hit_card hC, hcc, starSize]
    have := Nat.choose_le_choose r (Nat.sub_le S.card (k-1))
    omega
  have hp : 0 < starSize S.card (k-1) (r-1) := starSize_pos (by omega) (by omega) (by omega)
  have hfinal := combine_levels hp hbc (card_le_card (filter_subset _ _))
    (card_le_card (filter_subset _ _)) hinside hstar h₁ h₂
  rw [hit_card (subset_univ C), hcc, card_univ, Fintype.card_fin, hS, starSize,
    show n - (k - 1) = n - k + 1 by omega] at hfinal
  exact hfinal

/-- The upper bound in the matching conjecture follows from `Adjacent r k`,
without induction hypotheses at other parameter values. -/
theorem upper_of_adjacent (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k - 1 ≤ n)
    (hratio : Adjacent r k) (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    F.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  rcases hn.eq_or_lt with hn | hn
  · apply le_max_of_le_left
    rw [hn]
    have hsub : F ⊆ (univ : Finset (Fin n)).powersetCard r := by
      intro e he
      exact mem_powersetCard.mpr ⟨subset_univ _, hF e he⟩
    simpa using card_le_card hsub
  obtain ⟨G, hG, hG', hm', hs⟩ := shiftEx hF hm
  rw [← hG]
  exact shifted_upper hr hk hn hratio hG' hm' hs

end Erdos1020
