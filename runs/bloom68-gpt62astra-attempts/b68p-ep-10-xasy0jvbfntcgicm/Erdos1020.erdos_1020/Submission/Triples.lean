import Submission.TripleCert
import Submission.TripleLocal
import Submission.TriplePackets

/-!
# The last-link inequality in rank three

Localize to the pair `W` together with three of the `s` distinguished blocks.
A fixed edge of width `i` is counted on exactly `(s-i).choose (3-i)` restrictions.
After this double count the four local inequalities are combined with multipliers
`1`, `s-3`, `(s-3)^2` and `(s-3)^3` to yield the desired slope.
-/
namespace Erdos1020.Triples
open Finset Shift
variable {m s : ℕ} {C L B P : Family m} {W e : Finset (Fin m)}

private abbrev hit (B : Family m) (e : Finset (Fin m)) := B.filter fun b => ¬ Disjoint b e

private theorem supported_iff (hp : Packets L C B W s) (hP : P ⊆ B) :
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

private theorem width_le_card (hp : Packets L C B W s) (e : Finset (Fin m)) :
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

private theorem subset_W_of_width_zero (hp : Packets L C B W s) (h : width B e = 0) : e ⊆ W := by
  have hz : hit B e = ∅ := card_eq_zero.mp h
  simpa using (supported_iff (P := ∅) hp (empty_subset _)).2 (by rw [hz])

private theorem pair_card (hl : Layers L C s) (hp : Packets L C B W s) :
    L.card = (atWidth L B 1).card + (atWidth L B 2).card := by
  have hh : (L : Set (Finset (Fin m))).MapsTo (width B) ({1,2} : Finset ℕ) := by
    intro e he
    have hc := hl.pairs e he
    have hle := width_le_card hp e
    have hpos : width B e ≠ 0 := by
      intro hz
      have eq := eq_of_subset_of_card_le (subset_W_of_width_zero hp hz) (hp.pair.trans hc.symm).le
      exact hp.missing (eq ▸ he)
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  simpa [atWidth] using card_eq_sum_card_fiberwise hh

private theorem gap_card (hp : Packets L C B W s) :
    (gaps C).card = (atWidth (gaps C) B 1).card + (atWidth (gaps C) B 2).card +
      (atWidth (gaps C) B 3).card := by
  have hh : (gaps C : Set (Finset (Fin m))).MapsTo (width B) ({1,2,3} : Finset ℕ) := by
    intro e he
    have hc := Trace.mem_layer.mp (mem_sdiff.mp he).1
    have hle := width_le_card hp e
    have hpos : width B e ≠ 0 := by
      intro hz
      have := card_le_card (subset_W_of_width_zero hp hz)
      rw [hc, hp.pair] at this
      omega
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  simpa [atWidth, Nat.add_assoc] using card_eq_sum_card_fiberwise hh

private abbrev localCount (F P : Family m) (W : Finset (Fin m)) (i : ℕ) :=
  (atWidth (F.filter (· ⊆ W ∪ P.biUnion id)) P i).card

/-- Incidence between supported edges of width `i` and the three-packet samples. -/
private lemma sum_localCount (hp : Packets L C B W s) (F : Family m) (i : ℕ) (hi : i ≤ 3) :
    (∑ P ∈ B.powersetCard 3, localCount F P W i) = (atWidth F B i).card * (s-i).choose (3-i) := by
  have heq (P : Family m) (hP : P ∈ B.powersetCard 3) :
      atWidth (F.filter (· ⊆ W ∪ P.biUnion id)) P i = (atWidth F B i).filter (fun e => hit B e ⊆ P) := by
    have sub := (mem_powersetCard.mp hP).1
    ext e
    simp only [atWidth, mem_filter]
    constructor
    · rintro ⟨⟨he,h⟩,hi⟩
      exact ⟨⟨he, (width_on_packet_support hp sub h).symm.trans hi⟩, (supported_iff hp sub).mp h⟩
    · rintro ⟨⟨he,hi⟩,h⟩
      have hsupp := (supported_iff hp sub).mpr h
      exact ⟨⟨he,hsupp⟩, (width_on_packet_support hp sub hsupp).trans hi⟩
  calc
    _ = ∑ P ∈ B.powersetCard 3, ∑ e ∈ atWidth F B i, if hit B e ⊆ P then 1 else 0 := by
      apply sum_congr rfl
      intro P hP
      rw [localCount, heq P hP, card_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_const_nat
      intro e he
      have hw : width B e = i := (mem_filter.mp he).2
      have hc : (hit B e).card = i := hw
      rw [sum_boole, Nat.cast_id, card_filter_powersetCard_subset _ _ _ (filter_subset _ _)
        (hw ▸ hi : width B e ≤ 3), hc, hp.size]

private def Coeffs (p h a b c : ℕ) : Prop :=
  224*(p+h) ≤ 108*(a+b+c) ∧ 120*p+232*h ≤ 30*a+84*b+192*c ∧
    16*p+76*h ≤ 15*b+99*c ∧ 8*h ≤ 15*c

private lemma sum_coeffs {α : Type*} {T : Finset α} (p h a b c : α → ℕ)
    (hh : ∀ e ∈ T, Coeffs (p e) (h e) (a e) (b e) (c e)) :
    Coeffs (T.sum p) (T.sum h) (T.sum a) (T.sum b) (T.sum c) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [sum_add_distrib, ← mul_sum] using sum_le_sum (fun e he => (hh e he).1)
  · simpa only [sum_add_distrib, ← mul_sum] using sum_le_sum (fun e he => (hh e he).2.1)
  · simpa only [sum_add_distrib, ← mul_sum] using sum_le_sum (fun e he => (hh e he).2.2.1)
  · simpa only [← mul_sum] using sum_le_sum (fun e he => (hh e he).2.2.2)

private lemma cast_choose_three (v : ℕ) (hv : 2 ≤ v) :
    (v.choose 3 : ℚ) = v * (v-1) * (v-2) / 6 := by
  have h : (v.choose 3 : ℚ) * 3 = v.choose 2 * (v-2 : ℚ) := by
    exact_mod_cast (Nat.choose_succ_right_eq v 2)
  rw [Nat.cast_choose_two] at h
  linarith

private lemma combine {s p h a b c : ℕ} (hs : 3 ≤ s)
    (hh : Coeffs (p * (s-1).choose 2) (h*(s-2)) (a * (s-1).choose 2) (b*(s-2)) c) :
    (2*s+2).choose 3 * (p+h) ≤ Trace.starCount (3*s+2) s 2 * (a+b+c) := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hs
  subst s
  rw [show 3+x-1 = x+2 by omega, show 3+x-2 = x+1 by omega] at hh
  obtain ⟨h0,h1,h2,h3⟩ := hh
  let lhs := (2*(3+x)+2).choose 3
  let rhs := Trace.starCount (3*(3+x)+2) (3+x) 2
  have lhsQ : (lhs : ℚ) = (2*(3+x)+2) * (2*(3+x)+1) * (2*(3+x)) / 6 := by
    dsimp only [lhs]; rw [cast_choose_three _ (by omega)]; push_cast; ring
  have rhsQ : (rhs : ℚ) = (3+x)*(5*(3+x)+3)/2 := by
    dsimp only [rhs, Trace.starCount]
    rw [Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le ..)),
        show 3*(3+x)+2-(3+x) = 2*(3+x)+2 by omega]
    simp only [Nat.cast_choose_two]; push_cast; ring
  change lhs * (p+h) ≤ rhs * (a+b+c)
  -- Work over the rationals to use the polynomial binomial formulas.
  qify at h0 h1 h2 h3 ⊢
  rw [lhsQ, rhsQ]
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat] at h0 h1 h2 h3
  apply le_of_mul_le_mul_left (a := 6*((x:ℚ)+2)*(x+1)) _ (by positivity)
  linear_combination (3+(x:ℚ)) * h0 + (3+(x:ℚ)) * x * h1 +
    (3+(x:ℚ)) * x^2 * h2 + (3+(x:ℚ)) * x^3 * h3

private lemma enlarged_slope (hm : m = 3*s+2) (hs : 3 ≤ s)
    (hl : Layers L C s) (hp : Packets L C B W s) :
    (m-s).choose 3 * L.card ≤ Trace.starCount m s 2 * (gaps C).card := by
  let val (F : Family m) (i : ℕ) (P : Family m) := localCount F P W i
  let T := B.powersetCard 3
  have hh := sum_coeffs (T := T) (val L 1) (val L 2) (val (gaps C) 1) (val (gaps C) 2)
    (val (gaps C) 3) (by
    intro P hP
    have h := mem_powersetCard.mp hP
    exact packet_localize L C B W hl hp P h.1 h.2 local_eleven)
  change Coeffs (∑ P ∈ T, localCount L P W 1) (∑ P ∈ T, localCount L P W 2)
    (∑ P ∈ T, localCount (gaps C) P W 1) (∑ P ∈ T, localCount (gaps C) P W 2)
    (∑ P ∈ T, localCount (gaps C) P W 3) at hh
  dsimp only [T] at hh
  simp only [sum_localCount hp _ _ (by decide : 1 ≤ 3), sum_localCount hp _ _ (by decide : 2 ≤ 3),
    sum_localCount hp _ _ (by decide : 3 ≤ 3), Nat.reduceSub, Nat.choose_one_right,
    Nat.choose_zero_right, Nat.mul_one] at hh
  rw [pair_card hl hp, gap_card hp, show m-s = 2*s+2 by omega, congrArg (fun n => Trace.starCount n s 2) hm]
  exact combine hs hh

private lemma card_gaps {C : Family m} (hu : Uniform C 3) :
    (gaps C).card = m.choose 3 - C.card := by
  have sub : C ⊆ Trace.layer m 3 := fun e he => Trace.mem_layer.mpr (hu e he)
  rw [gaps, card_sdiff_of_subset sub, Trace.card_layer]

/-- The perfect-packing last-link slope is valid for all forbidden triple matching sizes ≥3. -/
theorem slope {k : ℕ} (hk : 3 ≤ k) : Trace.LastLinkSlope 3 k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro m hm D hd hu hb
  simp only [Nat.succ_sub_one]
  have heq : m = 3*s+2 := by omega
  by_cases h : s = 2
  · subst s
    norm_num at heq
    subst m
    have hl := layers_of_shifted D hd hu hb
    simpa only [card_gaps hl.triples, Trace.starCount, Nat.reduceSub, Nat.reduceAdd,
      show Nat.choose 6 3 = 20 by decide, show Nat.choose 8 2 = 28 by decide,
      show Nat.choose 6 2 = 15 by decide] using local_eight _ _ hl
  · obtain ⟨L,C,B,W,hL,hC,hl,hp⟩ := exists_packets heq (by omega) D hd hu hb
    have hsub := enlarged_slope heq (by omega) hl hp
    rw [card_gaps hl.triples] at hsub
    exact (Nat.mul_le_mul_left _ (card_le_card hL)).trans (hsub.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card hC) _)))

end Erdos1020.Triples
