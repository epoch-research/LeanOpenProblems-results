import Submission.Base

/-! # Cut counting, growth, and edge-deletion stability for finite expanders

No simplicity or ambient-vertex assumption on the edge finset is needed. When
counting a cut, it is disjointness of its two sides that prevents double counting.
-/

namespace E184

@[simp] theorem mem_nbrs {v : Nodes} {e : Edges} {x y : ℕ} :
    y ∈ nbrs v e x ↔ y ∈ v ∧ s(x,y) ∈ e := Finset.mem_filter

theorem nbrs_subset (v : Nodes) (e : Edges) (x : ℕ) : nbrs v e x ⊆ v :=
  Finset.filter_subset ..

theorem nbrs_mono {v v' : Nodes} {e e' : Edges} {x : ℕ} (hv : v ⊆ v') (he : e ⊆ e') :
    nbrs v e x ⊆ nbrs v' e' x := by
  intro y hy
  exact mem_nbrs.mpr ⟨hv (mem_nbrs.mp hy).1, he (mem_nbrs.mp hy).2⟩

theorem mem_cut {q : Edge} {e : Edges} {a b : Nodes} :
    q ∈ cut e a b ↔ q ∈ e ∧ ∃ x ∈ a, ∃ y ∈ b, q = s(x,y) := by
  classical
  exact Finset.mem_filter

@[simp] theorem mem_cut_pair {x y : ℕ} {e : Edges} {a b : Nodes} :
    s(x,y) ∈ cut e a b ↔ s(x,y) ∈ e ∧ (x ∈ a ∧ y ∈ b ∨ y ∈ a ∧ x ∈ b) := by
  rw [mem_cut]
  constructor
  · rintro ⟨he, u, hu, v, hv, huv⟩
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨he, Or.inr ⟨hu, hv⟩⟩
  · rintro ⟨he, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact ⟨he, x, hx, y, hy, rfl⟩
    · exact ⟨he, y, hy, x, hx, Sym2.eq_swap⟩

theorem cut_subset (e : Edges) (a b : Nodes) : cut e a b ⊆ e :=
  fun _ h => (mem_cut.mp h).1

theorem cut_comm (e : Edges) (a b : Nodes) : cut e a b = cut e b a := by
  ext q
  constructor <;> intro h <;> obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_cut.mp h <;>
    exact mem_cut.mpr ⟨he, y, hy, x, hx, Sym2.eq_swap⟩

theorem cut_mono {e e' : Edges} {a a' b b' : Nodes}
    (he : e ⊆ e') (ha : a ⊆ a') (hb : b ⊆ b') : cut e a b ⊆ cut e' a' b' := by
  intro q hq
  obtain ⟨hq', x, hx, y, hy, hxy⟩ := mem_cut.mp hq
  exact mem_cut.mpr ⟨he hq', x, ha hx, y, hb hy, hxy⟩

theorem cut_union_left (e : Edges) (a b c : Nodes) :
    cut e (a ∪ b) c = cut e a c ∪ cut e b c := by
  ext q
  simp only [Finset.mem_union, mem_cut]
  constructor
  · rintro ⟨he, x, hx | hx, y, hy, hxy⟩
    · exact Or.inl ⟨he, x, hx, y, hy, hxy⟩
    · exact Or.inr ⟨he, x, hx, y, hy, hxy⟩
  · rintro (⟨he, x, hx, y, hy, hxy⟩ | ⟨he, x, hx, y, hy, hxy⟩)
    · exact ⟨he, x, Or.inl hx, y, hy, hxy⟩
    · exact ⟨he, x, Or.inr hx, y, hy, hxy⟩

theorem cut_union_right (e : Edges) (a b c : Nodes) :
    cut e c (a ∪ b) = cut e c a ∪ cut e c b := by
  rw [cut_comm e c (a ∪ b), cut_union_left, cut_comm e a c, cut_comm e b c]

theorem cut_sdiff (e f : Edges) (a b : Nodes) : cut (e \ f) a b = cut e a b \ cut f a b := by
  ext q
  simp only [mem_cut, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨he, hf⟩, hp⟩
    exact ⟨⟨he, hp⟩, fun h => hf h.1⟩
  · rintro ⟨⟨he, hp⟩, h⟩
    exact ⟨⟨he, fun hf => h ⟨hf, hp⟩⟩, hp⟩

theorem cut_eq_biUnion (e : Edges) (a b : Nodes) :
    cut e a b = a.biUnion (fun x => (nbrs b e x).image (fun y => s(x,y))) := by
  ext q
  simp only [mem_cut, Finset.mem_biUnion, Finset.mem_image, mem_nbrs]
  constructor
  · rintro ⟨he, x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, ⟨hy, he⟩, rfl⟩
  · rintro ⟨x, hx, y, ⟨hy, he⟩, rfl⟩
    exact ⟨he, x, hx, y, hy, rfl⟩

/-- In a disjoint cut, each edge is counted at exactly one vertex of `a`. -/
theorem card_cut_eq_sum_nbrs {e : Edges} {a b : Nodes} (hab : Disjoint a b) :
    (cut e a b).card = ∑ x ∈ a, (nbrs b e x).card := by
  rw [cut_eq_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ fun _ _ h => Sym2.congr_right.mp h
  · intro x hx u hu hxu
    apply Finset.disjoint_left.mpr
    intro q hqx hqu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hqx
    obtain ⟨v, _, huv⟩ := Finset.mem_image.mp hqu
    rcases Sym2.eq_iff.mp huv with ⟨h, _⟩ | ⟨rfl, _⟩
    · exact hxu h.symm
    · exact Finset.disjoint_left.mp hab hu (mem_nbrs.mp hy).1

/-- Split a disjoint cut by whether the endpoint on the left is in `s`. -/
theorem card_cut_partition_left (e : Edges) {a b : Nodes} (s : Nodes) (hab : Disjoint a b) :
    (cut e a b).card = (cut e (a ∩ s) b).card + (cut e (a \ s) b).card := by
  rw [card_cut_eq_sum_nbrs hab, card_cut_eq_sum_nbrs (hab.mono_left Finset.inter_subset_left),
    card_cut_eq_sum_nbrs (hab.mono_left Finset.sdiff_subset)]
  exact (Finset.sum_inter_add_sum_sdiff a s _).symm

theorem card_cut_le_of_degree_le {e : Edges} {a b : Nodes} {k : ℕ} (hab : Disjoint a b)
    (hk : ∀ x ∈ a, (nbrs b e x).card ≤ k) : (cut e a b).card ≤ k * a.card := by
  rw [card_cut_eq_sum_nbrs hab]
  calc
    _ ≤ ∑ _x ∈ a, k := Finset.sum_le_sum hk
    _ = _ := by simp [Nat.mul_comm]

theorem mul_card_le_cut_of_le_degree {e : Edges} {a b : Nodes} {k : ℕ} (hab : Disjoint a b)
    (hk : ∀ x ∈ a, k ≤ (nbrs b e x).card) : k * a.card ≤ (cut e a b).card := by
  rw [card_cut_eq_sum_nbrs hab]
  calc
    _ = ∑ _x ∈ a, k := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum hk

/-- Neighbors in `A` either use up a vertex of `a ∩ A` or are counted on the other side. -/
theorem card_nbrs_le_inter_add {A a b : Nodes} (e : Edges) (x : ℕ) (hA : A ⊆ a ∪ b) :
    (nbrs A e x).card ≤ (a ∩ A).card + (nbrs b e x).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le (a ∩ A) (nbrs b e x))
  intro y hy
  obtain ⟨hyA, hxy⟩ := mem_nbrs.mp hy
  rcases Finset.mem_union.mp (hA hyA) with ha | hb
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, hyA⟩)
  · exact Finset.mem_union_right _ (mem_nbrs.mpr ⟨hb, hxy⟩)

/-- Restrict expansion to the core of a partition, measured from its smaller core side. -/
theorem expand_core_cut {A a b : Nodes} {e : Edges} {h : ℕ} (hexp : Expand A e h)
    (hA : A ⊆ a ∪ b) (hab : Disjoint a b) (hminor : (a ∩ A).card ≤ (b ∩ A).card) :
    h * (a ∩ A).card ≤ (cut e (a ∩ A) b).card := by
  have hcompl : A \ (a ∩ A) = b ∩ A := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyA, hy'⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_union.mp (hA hyA) with ha | hb
      · exact (hy' (Finset.mem_inter.mpr ⟨ha, hyA⟩)).elim
      · exact Finset.mem_inter.mpr ⟨hb, hyA⟩
    · intro hy
      obtain ⟨hb, hyA⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_sdiff.mpr ⟨hyA, fun h' =>
        Finset.disjoint_left.mp hab (Finset.mem_inter.mp h').1 hb⟩
  have hcut := hexp (a ∩ A) Finset.inter_subset_right (hcompl ▸ hminor)
  rw [hcompl] at hcut
  exact hcut.trans (Finset.card_le_card (cut_mono (by rfl) (by rfl) Finset.inter_subset_left))

/-- Work with the side `a` that is smaller *inside the core*, not necessarily in `W`. -/
private theorem grow_on_minor_side {A a b : Nodes} {E : Edges} {N h r h' : ℕ}
    (hexp : Expand A E h) (hA : A ⊆ a ∪ b) (hab : Disjoint a b)
    (hminor : (a ∩ A).card ≤ (b ∩ A).card) (haN : a.card ≤ N)
    (hdeg : ∀ y ∈ a \ A, r ≤ (nbrs A E y).card) (hr : r ≤ h)
    (hdbl : 2 * h' ≤ r) (hbound : 2 * N * h' ≤ h * r) :
    h' * a.card ≤ (cut E a b).card := by
  have hcore := expand_core_cut hexp hA hab hminor
  by_cases hbig : r ≤ 2 * (a ∩ A).card
  · -- The core cut alone pays for all of `a`.
    calc
      h' * a.card ≤ h' * N := Nat.mul_le_mul_left _ haN
      _ ≤ h * (a ∩ A).card := by nlinarith only [hbound, Nat.mul_le_mul_left h hbig]
      _ ≤ _ := hcore.trans (Finset.card_le_card (cut_mono (by rfl) Finset.inter_subset_left (by rfl)))
  · -- Fewer than half the guaranteed neighbors fit on this side of the core.
    have hfresh : h' * (a \ A).card ≤ (cut E (a \ A) b).card := by
      apply mul_card_le_cut_of_le_degree (hab.mono_left Finset.sdiff_subset)
      intro y hy
      have := (hdeg y hy).trans (card_nbrs_le_inter_add E y hA)
      omega
    rw [card_cut_partition_left E A hab, ← Finset.card_inter_add_card_sdiff a A, Nat.mul_add]
    exact Nat.add_le_add ((Nat.mul_le_mul_right _ (show h' ≤ h by omega)).trans hcore) hfresh

/-- Grow an expanding core by vertices with at least `r` neighbors in the core.
The resulting expansion can be any natural number `h'` with `2 * N * h' ≤ h * r`.
In particular the statement does not divide by a potentially zero size bound. -/
theorem expand_grow {A W : Nodes} {E : Edges} {N h r h' : ℕ}
    (hexp : Expand A E h) (hAW : A ⊆ W) (hW : W.card ≤ N)
    (hdeg : ∀ y ∈ W \ A, r ≤ (nbrs A E y).card) (hh : h ≤ N) (hr : r ≤ h)
    (hbound : 2 * N * h' ≤ h * r) : Expand W E h' := by
  by_cases hN : N = 0
  · -- Even arbitrarily large `h'` works on the empty ambient set.
    intro a ha _
    have hzero : a.card = 0 := by
      have := (Finset.card_le_card ha).trans hW
      omega
    simp [hzero]
  have hdbl : 2 * h' ≤ r := Nat.le_of_mul_le_mul_left (c := N) (calc
    N * (2 * h') = 2 * N * h' := by ring
    _ ≤ h * r := hbound
    _ ≤ N * r := Nat.mul_le_mul_right _ hh) (Nat.pos_of_ne_zero hN)
  by_cases hr0 : r = 0
  · have : h' = 0 := by omega
    intro a _ _
    simp [this]
  intro a ha hsmall
  have one_side (s t : Nodes) (hs : s ⊆ W) (hpart : s ∪ t = W) (hd : Disjoint s t)
      (hm : (s ∩ A).card ≤ (t ∩ A).card) : h' * s.card ≤ (cut E s t).card := by
    apply grow_on_minor_side hexp (hpart ▸ hAW) hd hm ((Finset.card_le_card hs).trans hW) ?_ hr hdbl hbound
    intro y hy
    obtain ⟨hys, hyn⟩ := Finset.mem_sdiff.mp hy
    exact hdeg y (Finset.mem_sdiff.mpr ⟨hs hys, hyn⟩)
  rcases le_total (a ∩ A).card ((W \ a) ∩ A).card with hl | hl
  · exact one_side a (W \ a) ha (Finset.union_sdiff_of_subset ha) Finset.disjoint_sdiff hl
  · have hb := one_side (W \ a) a Finset.sdiff_subset (Finset.sdiff_union_of_subset ha)
        Finset.sdiff_disjoint hl
    rw [cut_comm] at hb
    exact (Nat.mul_le_mul_left _ hsmall).trans hb

/-- Removing an edge set of degree at most `k` on `W` loses at most `k` units
of expansion. No assumption `F ⊆ E` or `k ≤ h` is necessary. -/
theorem expand_sdiff {W : Nodes} {E F : Edges} {h k : ℕ} (hexp : Expand W E h)
    (hk : ∀ x ∈ W, (nbrs W F x).card ≤ k) : Expand W (E \ F) (h - k) := by
  intro a ha hsmall
  have hrem : (cut F a (W \ a)).card ≤ k * a.card := by
    apply card_cut_le_of_degree_le Finset.disjoint_sdiff
    intro x hx
    exact (Finset.card_le_card (nbrs_mono Finset.sdiff_subset (by rfl))).trans (hk x (ha hx))
  rw [cut_sdiff, Nat.sub_mul]
  apply Nat.sub_le_of_le_add
  calc
    h * a.card ≤ (cut E a (W \ a)).card := hexp a ha hsmall
    _ ≤ (cut E a (W \ a) \ cut F a (W \ a)).card + (cut F a (W \ a)).card :=
      Finset.card_le_card_sdiff_add_card
    _ ≤ _ := Nat.add_le_add_left hrem _

end E184
