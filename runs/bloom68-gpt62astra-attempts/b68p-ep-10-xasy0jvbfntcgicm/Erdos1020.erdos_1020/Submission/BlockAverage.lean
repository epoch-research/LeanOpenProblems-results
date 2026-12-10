import Submission.BlockLocal
import Submission.BlockPackets

/-! # Double-counting adjacent-width charges

Every width-`j` edge occurs in one restriction to `j` packets. A width-`i`
edge, `i+1=j`, occurs in `s-i` such restrictions. Consequently charges from
two adjacent packet rows can be combined into a bound on the whole last link.
-/
namespace Erdos1020.Blocks
open Finset Shift
variable {m s r : ℕ} {C L B P : Family m} {W e : Finset (Fin m)}

private abbrev hit (B : Family m) (e : Finset (Fin m)) := B.filter fun b => ¬ Disjoint b e

private theorem supported_iff (hp : Packets r s L C B W) (hP : P ⊆ B) :
    e ⊆ W ∪ P.biUnion id ↔ hit B e ⊆ P := by
  constructor
  · intro he b hb
    obtain ⟨hbB, hinter⟩ := mem_filter.mp hb
    obtain ⟨x, hxb, hxe⟩ := not_disjoint_iff.mp hinter
    rcases mem_union.mp (he hxe) with hx | hx
    · exact ((disjoint_left.mp (hp.avoid b hbB)) hx hxb).elim
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    have hab : a = b := by
      by_contra hh
      exact disjoint_left.mp (hp.apart (hP ha) hbB hh) hxa hxb
    exact hab ▸ ha
  · intro hh x hx
    have hall : x ∈ W ∪ B.biUnion id := hp.cover ▸ mem_univ x
    rcases mem_union.mp hall with hw | hb
    · exact mem_union_left _ hw
    obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hb
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,hh (mem_filter.mpr ⟨hb,
      not_disjoint_iff.mpr ⟨x,hxb,hx⟩⟩),hxb⟩)

theorem width_le_card (hp : Packets r s L C B W) (e : Finset (Fin m)) :
    width B e ≤ e.card := by
  classical
  choose v hv₁ hv₂ using fun b (hb : b ∈ hit B e) =>
    not_disjoint_iff.mp (mem_filter.mp hb).2
  apply card_le_card_of_injective (f := fun b : ↥(hit B e) => (⟨v b b.2, hv₂ b b.2⟩ : e))
  intro b b' heq
  apply Subtype.ext
  by_contra h
  have hv : v b b.2 = v b' b'.2 := congrArg Subtype.val heq
  exact disjoint_left.mp (hp.apart (mem_filter.mp b.2).1 (mem_filter.mp b'.2).1 h)
    (hv₁ b b.2) (hv.symm ▸ hv₁ b' b'.2)

theorem subset_W_of_width_zero (hp : Packets r s L C B W) (h : width B e = 0) : e ⊆ W := by
  have hz : hit B e = ∅ := card_eq_zero.mp h
  simpa using (supported_iff (P := ∅) hp (empty_subset _)).2 (by rw [hz])

private abbrev localCount (F P : Family m) (W : Finset (Fin m)) (i : ℕ) :=
  count (F.filter (· ⊆ W ∪ P.biUnion id)) P i

/-- Incidences of width-`i` edges with the induced `j`-block states. -/
private lemma sum_localCount (hp : Packets r s L C B W) (F : Family m) (i j : ℕ) (hi : i ≤ j) :
    (∑ P ∈ B.powersetCard j, localCount F P W i) = count F B i * (s-i).choose (j-i) := by
  have heq (P : Family m) (hP : P ∈ B.powersetCard j) :
      ((F.filter (· ⊆ W ∪ P.biUnion id)).filter (fun e => width P e = i)) = (F.filter (fun e => width B e = i)).filter (fun e => hit B e ⊆ P) := by
    have sub := (mem_powersetCard.mp hP).1
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨he,h⟩,hi⟩
      exact ⟨⟨he, (width_on_packet_support hp sub h).symm.trans hi⟩, (supported_iff hp sub).mp h⟩
    · rintro ⟨⟨he,hi⟩,h⟩
      have hsupp := (supported_iff hp sub).mpr h
      exact ⟨⟨he,hsupp⟩, (width_on_packet_support hp sub hsupp).trans hi⟩
  calc
    _ = ∑ P ∈ B.powersetCard j, ∑ e ∈ F with width B e = i, if hit B e ⊆ P then 1 else 0 := by
      apply sum_congr rfl
      intro P hP
      rw [localCount, count, heq P hP, card_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_const_nat
      intro e he
      have hw : width B e = i := (mem_filter.mp he).2
      have hc : (hit B e).card = i := hw
      rw [sum_boole, Nat.cast_id, card_filter_powersetCard_subset _ _ _ (filter_subset _ _)
        (hw ▸ hi : width B e ≤ j), hc, hp.size]


/-- Sum a single row over all choices of `i+1` out of the `s` packets. -/
theorem global_row (hl : Layers r s L C) (hp : Packets r s L C B W)
    {i a b d : ℕ} (row : Row r (i+1) a b d) :
    a*count L B (i+1) + b*(s-i)*count L B i ≤ d*count (gaps r C) B (i+1) := by
  have hh (P : Family m) (hP : P ∈ B.powersetCard (i+1)) :
      a*localCount L P W (i+1) + b*localCount L P W i ≤ d*localCount (gaps r C) P W (i+1) :=
    row_localize _ _ _ _ hl hp _ (mem_powersetCard.mp hP).1 (mem_powersetCard.mp hP).2 row
  have hs := sum_le_sum hh
  simp only [sum_add_distrib, ← mul_sum, sum_localCount hp _ _ _ (Nat.le_refl (i+1)),
    sum_localCount hp _ _ _ (Nat.le_succ i), Nat.sub_self, Nat.choose_zero_right, Nat.mul_one,
    show i.succ-i=1 by omega, Nat.choose_one_right] at hs
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hs

/-- On one packet the complement of every link is a missing core edge. -/
theorem row_one {r : ℕ} (hr : 2 ≤ r) : Row r 1 1 0 1 := by
  intro L C B W hl hp
  simp only [one_mul, zero_mul, add_zero, count]
  apply card_le_card_of_injOn (fun e => eᶜ) _ compl_injective.injOn
  intro e he
  obtain ⟨heL, -⟩ := mem_filter.mp he
  have hsize : eᶜ.card = r := by
    rw [card_compl, Fintype.card_fin, hl.linkSize _ heL]; omega
  have hmiss : eᶜ ∉ C := by
    intro hc
    exact hl.block e heL {eᶜ} (singleton_subset_iff.mpr hc) (card_singleton _)
      (by rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _)
      (by intro b hb; rw [mem_singleton.mp hb]; exact disjoint_compl_right)
  have hle : width B eᶜ ≤ 1 := (card_le_card (filter_subset _ _)).trans hp.size.le
  have hne : width B eᶜ ≠ 0 := by
    intro h
    have hh := card_le_card (subset_W_of_width_zero hp h)
    rw [hsize, hp.defectSize] at hh
    omega
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨Trace.mem_layer.mpr hsize,hmiss⟩, show width B eᶜ = 1 by omega⟩

private lemma count_sum (F B : Family m) (v : ℕ) (h : ∀ e ∈ F, width B e ≤ v) :
    (∑ i ∈ range (v+1), count F B i) = F.card :=
  (card_eq_sum_card_fiberwise (f := width B) (fun e he => mem_range.mpr (by have := h e he; omega))).symm

private lemma count_zero_link (hl : Layers r s L C) (hp : Packets r s L C B W) : count L B 0 = 0 := by
  apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
  intro e he hw
  have eq := eq_of_subset_of_card_le (subset_W_of_width_zero hp hw) ((hp.defectSize.trans (hl.linkSize _ he).symm).le)
  exact hp.missing (eq ▸ he)

private lemma count_gt_blocks (hp : Packets r s L C B W) {i : ℕ} (hi : s < i) : count L B i = 0 := by
  apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
  intro e _ hw
  have h : width B e ≤ s := (card_le_card (filter_subset _ _)).trans hp.size.le
  omega

/-- Coefficients for neighboring widths. The multiplication by `den` clears all
fractions in the local inequalities. `rate` is the total charge required per link. -/
structure RowCertificate (r s : ℕ) where
  den : ℕ
  rate : ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  positive : 0 < den
  scaled : (r*s+(r-1)-s).choose r * den ≤ Trace.starCount (r*s+(r-1)) s (r-1) * rate
  rows : ∀ j, 1 ≤ j → j ≤ r → Row r j (a j) (b j) den
  transfer : ∀ l, 1 ≤ l → l < r → l ≤ s → rate ≤ a l + b (l+1)*(s-l)

private theorem use_rows (hr : 2 ≤ r) (hm : m = r*s+(r-1))
    (hl : Layers r s L C) (hp : Packets r s L C B W) (z : RowCertificate r s) :
    (m-s).choose r * L.card ≤ Trace.starCount m s (r-1) * (gaps r C).card := by
  let p := count L B
  let q := count (gaps r C) B
  have h0 : p 0 = 0 := count_zero_link hl hp
  have hP : (∑ i ∈ range r, p i) = L.card := by
    rw [show r = (r-1)+1 by omega]; apply count_sum
    exact fun e he => (width_le_card hp e).trans (hl.linkSize _ he).le
  have hQ : (∑ i ∈ range (r+1), q i) = (gaps r C).card := by
    apply count_sum
    exact fun e he => (width_le_card hp e).trans (Trace.mem_layer.mp (mem_sdiff.mp he).1).le
  have sha : (∑ i ∈ range r, z.a i * p i) ≤ ∑ i ∈ range r, z.a (i+1)*p (i+1) := by
    have hh := sum_range_succ' (fun i => z.a i * p i) r
    rw [sum_range_succ, h0, Nat.mul_zero, Nat.add_zero] at hh
    omega
  have total : z.rate * L.card ≤ z.den * (gaps r C).card := calc
    _ = ∑ i ∈ range r, z.rate * p i := by rw [← mul_sum, hP]
    _ ≤ ∑ i ∈ range r, (z.a i * p i + z.b (i+1)*(s-i)*p i) := by
      refine sum_le_sum fun i hi => ?_
      by_cases hz : i = 0
      · simp [hz, h0]
      by_cases hbig : s < i
      · simp [p, count_gt_blocks hp hbig]
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (z.transfer i (by omega) (mem_range.mp hi) (by omega))
    _ ≤ ∑ i ∈ range r, (z.a (i+1)*p (i+1) + z.b (i+1)*(s-i)*p i) := by
      simp only [sum_add_distrib]; exact Nat.add_le_add_right sha _
    _ ≤ ∑ i ∈ range r, z.den * q (i+1) := by
      exact sum_le_sum fun i hi => global_row hl hp (z.rows _ (by omega) (by have := mem_range.mp hi; omega))
    _ ≤ z.den * (gaps r C).card := by
      rw [← mul_sum, ← hQ, sum_range_succ']; exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  apply Nat.le_of_mul_le_mul_right (c := z.den) _ z.positive
  have hz : (m-s).choose r * z.den ≤ Trace.starCount m s (r-1) * z.rate := hm ▸ z.scaled
  calc
    _ = ((m-s).choose r * z.den) * L.card := by ring
    _ ≤ (Trace.starCount m s (r-1) * z.rate) * L.card := Nat.mul_le_mul_right _ hz
    _ = _ := Nat.mul_assoc ..
    _ ≤ Trace.starCount m s (r-1) * (z.den * (gaps r C).card) := Nat.mul_le_mul_left _ total
    _ = _ := by ring

/-- A packet-row certificate is sufficient for the perfect-boundary slope. -/
theorem slope_of_rows (hr : 2 ≤ r) (hs : 1 ≤ s) (z : RowCertificate r s) :
    Trace.LastLinkSlope r (s+1) := by
  intro m hm D hd hu hb
  have hm' : m = r*s+(r-1) := by rw [Nat.mul_add_one] at hm; omega
  obtain ⟨L,C,B,W,hL,hC,hl,hp⟩ := exists_packets hr hs hm' D hd hu hb
  have h := use_rows hr hm' hl hp z
  have sub : C ⊆ Trace.layer m r := fun e he => Trace.mem_layer.mpr (hl.coreSize e he)
  rw [gaps, card_sdiff_of_subset sub, Trace.card_layer] at h
  simp only [Nat.add_sub_cancel] at *
  exact (Nat.mul_le_mul_left _ (card_le_card hL)).trans (h.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card hC) _)))

end Erdos1020.Blocks
