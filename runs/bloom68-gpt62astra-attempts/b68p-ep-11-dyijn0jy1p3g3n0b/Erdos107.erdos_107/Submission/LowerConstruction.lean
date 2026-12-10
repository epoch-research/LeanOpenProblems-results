import Submission.IntGeometry

/-!
# The integer Erdős–Szekeres lower construction

Translate a right block far to the right, then far upwards, so that all left-left-right
turns are positive and all left-right-right turns are negative. We use this join twice:
first in Pascal's recurrence for cups-caps blocks, then along a row of Pascal's triangle.
-/

namespace Erdos107.IntegerPlane

open Finset Filter

/-- The order and mixed-turn conditions for a left-low/right-high join. -/
private structure Separated (L R : Finset Pt) : Prop where
  across : ∀ a ∈ L, ∀ b ∈ R, a.1 < b.1
  above : ∀ a ∈ L, ∀ b ∈ R, a.2 < b.2
  llr : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ R, a.1 < b.1 → 0 < turn a b c
  lrr : ∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R, b.1 < c.1 → turn a b c < 0

private def shift (x y : ℤ) : Pt ↪ Pt where
  toFun p := (p.1 + x, p.2 + y)
  inj' := fun _ _ h ↦ Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (add_right_cancel (congrArg Prod.snd h))

private theorem shift_fst (x y : ℤ) (p : Pt) : (shift x y p).1 = p.1 + x := rfl

private theorem shift_snd (x y : ℤ) (p : Pt) : (shift x y p).2 = p.2 + y := rfl

private theorem turn_shift (x y : ℤ) (a b c : Pt) :
    turn (shift x y a) (shift x y b) (shift x y c) = turn a b c := by
  simp [turn, shift_fst, shift_snd]

private theorem shift_gp {P : Finset Pt} (g : GP P) (x y : ℤ) : GP (P.map (shift x y)) := by
  constructor
  · intro a ha b hb e
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
    exact congrArg (shift x y) (g.1 ha' hb' (add_right_cancel e))
  · simpa only [forall_mem_map, shift_fst, add_lt_add_iff_right, turn_shift] using g.2

private theorem shift_bounded {P : Finset Pt} {h u d : ℕ} (bd : Bounded P h u d) (x y : ℤ) :
    Bounded (P.map (shift x y)) h u d := by
  intro S hS
  obtain ⟨T, hT, rfl⟩ := subset_map_iff.mp hS
  simpa only [card_map, Gon, Cup, Cap, forall_mem_map, shift_fst, add_lt_add_iff_right,
    turn_shift] using bd T hT

private theorem shift_past (L R : Finset Pt) (f : Pt → ℤ) :
    ∀ᶠ t : ℤ in atTop, ∀ a ∈ L, ∀ b ∈ R, f a < f b + t := by
  simp only [eventually_all_finset]
  intro a _ b _
  filter_upwards [eventually_gt_atTop (f a - f b)] with t ht
  omega

/-- Once horizontal separation is fixed, each required mixed turn is linear in the
vertical translation, with integer coefficient at least one in absolute value. Finiteness
lets us meet all these eventual sign conditions with a single integer translation. -/
private theorem separate (L R : Finset Pt) : ∃ x y : ℤ, Separated L (R.map (shift x y)) := by
  obtain ⟨x, hx⟩ := (shift_past L R Prod.fst).exists
  have ll : ∀ᶠ y : ℤ in atTop, ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ R,
      a.1 < b.1 → 0 < turn a b (shift x y c) := by
    simp only [eventually_all_finset]
    intro a _ b _ c _
    filter_upwards [eventually_gt_atTop (-turn a b (shift x 0 c)), eventually_ge_atTop (0 : ℤ)]
      with y hy hy₀ hab
    have e : turn a b (shift x y c) = turn a b (shift x 0 c) + (b.1 - a.1) * y := by
      simp only [turn, shift_fst, shift_snd]; ring
    have hm : y ≤ (b.1 - a.1) * y := le_mul_of_one_le_left hy₀ (by omega)
    rw [e]
    omega
  have rr : ∀ᶠ y : ℤ in atTop, ∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R,
      b.1 < c.1 → turn a (shift x y b) (shift x y c) < 0 := by
    simp only [eventually_all_finset]
    intro a _ b _ c _
    filter_upwards [eventually_gt_atTop (turn a (shift x 0 b) (shift x 0 c)),
      eventually_ge_atTop (0 : ℤ)] with y hy hy₀ hbc
    have e : turn a (shift x y b) (shift x y c) =
        turn a (shift x 0 b) (shift x 0 c) - (c.1 - b.1) * y := by
      simp only [turn, shift_fst, shift_snd]; ring
    have hm : y ≤ (c.1 - b.1) * y := le_mul_of_one_le_left hy₀ (by omega)
    rw [e]
    omega
  obtain ⟨y, hup, hll, hrr⟩ := ((shift_past L R Prod.snd).and (ll.and rr)).exists
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · simpa only [forall_mem_map, shift_fst] using hx
  · simpa only [forall_mem_map, shift_snd] using hup
  · simpa only [forall_mem_map] using hll
  · simpa only [forall_mem_map, shift_fst, add_lt_add_iff_right] using hrr

variable {L R : Finset Pt}

private theorem Separated.disj (s : Separated L R) : Disjoint L R :=
  disjoint_left.mpr fun a ha hb ↦ (lt_irrefl a.1) (s.across a ha a hb)

private theorem Separated.restrict {A B : Finset Pt} (s : Separated L R) (al : A ⊆ L)
    (br : B ⊆ R) : Separated A B where
  across a ha b hb := s.across a (al ha) b (br hb)
  above a ha b hb := s.above a (al ha) b (br hb)
  llr a ha b hb c hc := s.llr a (al ha) b (al hb) c (br hc)
  lrr a ha b hb c hc := s.lrr a (al ha) b (br hb) c (br hc)

private theorem Separated.gp_union (s : Separated L R) (gl : GP L) (gr : GP R) : GP (L ∪ R) := by
  constructor
  · intro a ha b hb e
    rcases mem_union.mp ha with hal | har <;> rcases mem_union.mp hb with hbl | hbr
    · exact gl.1 hal hbl e
    · exact ((s.across a hal b hbr).ne e).elim
    · exact ((s.across b hbl a har).ne e.symm).elim
    · exact gr.1 har hbr e
  · intro a ha b hb c hc hab hbc
    rcases mem_union.mp hb with hbl | hbr
    · have hal := (mem_union.mp ha).resolve_right fun har ↦ (s.across b hbl a har).not_gt hab
      rcases mem_union.mp hc with hcl | hcr
      · exact gl.2 a hal b hbl c hcl hab hbc
      · exact (s.llr a hal b hbl c hcr hab).ne'
    · have hcr := (mem_union.mp hc).resolve_left fun hcl ↦ (s.across c hcl b hbr).not_gt hbc
      rcases mem_union.mp ha with hal | har
      · exact (s.lrr a hal b hbr c hcr hbc).ne
      · exact gr.2 a har b hbr c hcr hab hbc

/-- A witness on the right forces every left triple of a polygon to be a cup triple. -/
private theorem Separated.gon_left_cup (s : Separated L R) (hr : R.Nonempty)
    (hg : Gon (L ∪ R)) : Cup L := by
  obtain ⟨d, hd⟩ := hr
  intro a ha b hb c hc hab hbc
  have h := hg a (mem_union_left R ha) b (mem_union_left R hb) c (mem_union_left R hc)
    d (mem_union_right L hd) hab hbc (s.across c hc d hd)
  simp only [mul_assoc] at h
  exact pos_of_mul_pos_left h (mul_nonneg (s.llr a ha b hb d hd hab).le
    (mul_nonneg (s.llr a ha c hc d hd (hab.trans hbc)).le (s.llr b hb c hc d hd hbc).le))

/-- With a witness on the left, the three mixed factors are negative, so the fourth
factor of the quadruple (the right triple) must be negative as well. -/
private theorem Separated.gon_right_cap (s : Separated L R) (hl : L.Nonempty)
    (hg : Gon (L ∪ R)) : Cap R := by
  obtain ⟨a, ha⟩ := hl
  intro b hb c hc d hd hbc hcd
  have h := hg a (mem_union_left R ha) b (mem_union_right L hb) c (mem_union_right L hc)
    d (mem_union_right L hd) (s.across a ha b hb) hbc hcd
  exact neg_of_mul_pos_right h (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (s.lrr a ha b hb c hc hbc) (s.lrr a ha b hb d hd (hbc.trans hcd)))
    (s.lrr a ha c hc d hd hcd)).le

private theorem card_le_one_of_no_pair {S : Finset Pt} (inj : Set.InjOn Prod.fst (S : Set Pt))
    (noPair : ∀ a ∈ S, ∀ b ∈ S, ¬a.1 < b.1) : S.card ≤ 1 :=
  card_le_one.mpr fun a ha b hb ↦ inj ha hb <|
    le_antisymm (le_of_not_gt (noPair b hb a ha)) (le_of_not_gt (noPair a ha b hb))

private theorem Separated.cup_right_small (s : Separated L R) (hl : L.Nonempty)
    (inj : Set.InjOn Prod.fst (R : Set Pt)) (hu : Cup (L ∪ R)) : R.card ≤ 1 := by
  obtain ⟨a, ha⟩ := hl
  apply card_le_one_of_no_pair inj
  intro b hb c hc hbc
  exact (s.lrr a ha b hb c hc hbc).not_gt (hu a (mem_union_left R ha) b (mem_union_right L hb)
    c (mem_union_right L hc) (s.across a ha b hb) hbc)

private theorem Separated.cap_left_small (s : Separated L R) (hr : R.Nonempty)
    (inj : Set.InjOn Prod.fst (L : Set Pt)) (hd : Cap (L ∪ R)) : L.card ≤ 1 := by
  obtain ⟨c, hc⟩ := hr
  apply card_le_one_of_no_pair inj
  intro a ha b hb hab
  exact (s.llr a ha b hb c hc hab).not_gt (hd a (mem_union_left R ha) b (mem_union_left R hb)
    c (mem_union_right L hc) hab (s.across b hb c hc))

private theorem cup_subset {S T : Finset Pt} (sub : S ⊆ T) (hu : Cup T) : Cup S :=
  fun a ha b hb c hc ↦ hu a (sub ha) b (sub hb) c (sub hc)

private theorem cap_subset {S T : Finset Pt} (sub : S ⊆ T) (hd : Cap T) : Cap S :=
  fun a ha b hb c hc ↦ hd a (sub ha) b (sub hb) c (sub hc)

private theorem bounded_weaken {P : Finset Pt} {h u d h' u' d' : ℕ} (bd : Bounded P h u d)
    (hh : h ≤ h') (hu : u ≤ u') (hd : d ≤ d') : Bounded P h' u' d' := by
  intro S sub
  obtain ⟨bh, bu, bc⟩ := bd S sub
  exact ⟨fun g ↦ (bh g).trans hh, fun c ↦ (bu c).trans hu, fun c ↦ (bc c).trans hd⟩

private theorem Separated.bounded_union {h₁ u₁ d₁ h₂ u₂ d₂ : ℕ} (s : Separated L R)
    (gl : GP L) (gr : GP R) (bl : Bounded L h₁ u₁ d₁) (br : Bounded R h₂ u₂ d₂) :
    Bounded (L ∪ R) (max (max h₁ h₂) (u₁ + d₂)) (max (u₁ + 1) u₂) (max d₁ (d₂ + 1)) := by
  intro S hS
  let A := S ∩ L
  let B := S ∩ R
  have al : A ⊆ L := inter_subset_right
  have br' : B ⊆ R := inter_subset_right
  have split : S = A ∪ B := by
    rw [← inter_eq_left.mpr hS, inter_union_distrib_left]
  by_cases ha : A = ∅
  · have e : S = B := by simpa only [ha, empty_union] using split
    rw [e]
    exact bounded_weaken br (by omega) (by omega) (by omega) B br'
  by_cases hb : B = ∅
  · have e : S = A := by simpa only [hb, union_empty] using split
    rw [e]
    exact bounded_weaken bl (by omega) (by omega) (by omega) A al
  have sa := s.restrict al br'
  have an := nonempty_iff_ne_empty.mpr ha
  have bn := nonempty_iff_ne_empty.mpr hb
  rw [split, card_union_of_disjoint sa.disj]
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have ac := (bl A al).2.1 (sa.gon_left_cup bn hg)
    have bc := (br B br').2.2 (sa.gon_right_cap an hg)
    omega
  · intro hu
    have ac := (bl A al).2.1 (cup_subset subset_union_left hu)
    have bc := sa.cup_right_small an (gr.1.mono br') hu
    omega
  · intro hd
    have ac := sa.cap_left_small bn (gl.1.mono al) hd
    have bc := (br B br').2.2 (cap_subset subset_union_right hd)
    omega

/-- A block of exactly `n` points with polygon, cup and cap bounds `h`, `u`, `d`. -/
private def Block (n h u d : ℕ) : Prop :=
  ∃ P : Finset Pt, GP P ∧ P.card = n ∧ Bounded P h u d

private theorem Block.weaken {n h u d h' u' d' : ℕ} (b : Block n h u d)
    (hh : h ≤ h') (hu : u ≤ u') (hd : d ≤ d') : Block n h' u' d' := by
  obtain ⟨P, gp, card, bd⟩ := b
  exact ⟨P, gp, card, bounded_weaken bd hh hu hd⟩

private theorem Block.join {n₁ h₁ u₁ d₁ n₂ h₂ u₂ d₂ : ℕ} (l : Block n₁ h₁ u₁ d₁)
    (r : Block n₂ h₂ u₂ d₂) : Block (n₁ + n₂) (max (max h₁ h₂) (u₁ + d₂))
      (max (u₁ + 1) u₂) (max d₁ (d₂ + 1)) := by
  obtain ⟨L, gl, cl, bl⟩ := l
  obtain ⟨R, gr, cr, br⟩ := r
  obtain ⟨x, y, s⟩ := separate L R
  have gr' := shift_gp gr x y
  refine ⟨_, s.gp_union gl gr', ?_, s.bounded_union gl gr' bl (shift_bounded br x y)⟩
  rw [card_union_of_disjoint s.disj, card_map, cl, cr]

private theorem block_one : Block 1 1 1 1 := by
  refine ⟨{(0, 0)}, ?_, card_singleton _, ?_⟩
  · simp [GP]
  · intro S hS
    have hs : S.card ≤ 1 := by simpa only [card_singleton] using card_le_card hS
    exact ⟨fun _ ↦ hs, fun _ ↦ hs, fun _ ↦ hs⟩

/-- The Pascal block with cup bound `i+1` and cap bound `j+1`. At an interior entry,
the left block has one smaller cup bound and the right block one smaller cap bound. -/
private theorem pascal (i j : ℕ) :
    Block ((i + j).choose i) (max 1 (i + j)) (i + 1) (j + 1) := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_zero_right]
    exact block_one.weaken (le_max_left _ _) le_rfl (by omega)
  | succ i left =>
    induction j with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_self]
      exact block_one.weaken (le_max_left _ _) (by omega) le_rfl
    | succ j right =>
      have both := (left (j + 1)).join right
      have e : (i + 1 + (j + 1)).choose (i + 1) =
          (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
        rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega, Nat.choose_succ_succ',
          show i + 1 + j = i + (j + 1) by omega]
      rw [e]
      exact both.weaken (by omega) (by omega) (by omega)

/-- Join the entries `0` through `t` of row `m`. The cup bound of the prefix grows by
one per entry; its height and cap bounds never exceed `m+1`. -/
private theorem pascal_prefix (m t : ℕ) (ht : t ≤ m) :
    Block (∑ i ∈ range (t + 1), m.choose i) (m + 1) (t + 1) (m + 1) := by
  induction t with
  | zero =>
    simp only [Nat.zero_add, sum_range_one]
    have b := pascal 0 m
    simp only [Nat.zero_add] at b
    exact b.weaken (by omega) le_rfl le_rfl
  | succ t ih =>
    have l := ih (by omega)
    have r := pascal (t + 1) (m - (t + 1))
    rw [show t + 1 + (m - (t + 1)) = m by omega] at r
    rw [sum_range_succ]
    exact (l.join r).weaken (by omega) (by omega) (by omega)

/-- The classical lower construction: `2^(k-1)` integer points in general position
with no polygon, cup, or cap of more than `k` points. -/
theorem exists_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Finset Pt, GP P ∧ P.card = 2^(k-1) ∧ Bounded P k k k := by
  cases k with
  | zero => omega
  | succ m =>
    simpa only [Block, Nat.sum_range_choose, Nat.succ_sub_one] using pascal_prefix m m le_rfl

end Erdos107.IntegerPlane
