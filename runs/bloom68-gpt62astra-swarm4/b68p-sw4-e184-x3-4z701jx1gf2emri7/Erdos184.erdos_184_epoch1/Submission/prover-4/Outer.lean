import Submission.Chains

/-!
# From a local rank reduction to a uniform partition bound

The splitter and the one-rank reduction are hypotheses, not global assumptions.
All edge and vertex counts are natural numbers. Only the upper bounds on part
counts use rationals, so that combining tiles does not introduce rounding costs.
-/

namespace E184

/-- Edge density permitted at rank `j`. -/
def rankScale (j : ℕ) : ℕ := 2 ^ (j ^ 4)

/-- Oversampling factor in the splitter at the step from `j+1` to `j`. -/
def rankUnit (j : ℕ) : ℕ := 2 ^ (j ^ 3)

/-- The bounded-circumference splitter (the `SparseSplitterHypothesis` interface). -/
abbrev OuterSplitterHypothesis : Prop :=
  ∀ (v : Nodes) (e : Edges) (k t : ℕ), IsGraph v e →
    (∀ p : List ℕ, p.Nodup → 3 ≤ p.length → cedges p ⊆ e → p.length ≤ t) →
    0 < k → 2 ≤ t → ∃ l : List (Nodes × Edges), Tiles (l.map Prod.snd) e ∧
      (∀ z ∈ l, z.1 ⊆ v ∧ IsGraph z.1 z.2 ∧ z.1.card ≤ 2 * k + t) ∧
      k * (l.map (fun z => z.1.card)).sum ≤ (k + t) * v.card

/-- A reduction on a single tile. The new graph need not have the old labels. -/
abbrev RankReductionAt (A j : ℕ) : Prop :=
  ∀ (v : Nodes) (e : Edges), IsGraph v e →
    v.card ≤ 3 * rankScale (j + 1) * (rankUnit j) ^ 2 →
    ∃ (w : Nodes) (f : Edges) (b : ℕ), IsGraph w f ∧ w.card ≤ v.card ∧
      f.card ≤ rankScale j * w.card ∧
      b * j ^ 3 ≤ A * v.card + A * (v.card - w.card) * j ^ 3 ∧
      ∀ p, HasParts f p → HasParts e (p + b)

/-- The local input is uniform in both the tile and all sufficiently large ranks. -/
abbrev RankLocalReduction : Prop := ∃ A J : ℕ, ∀ j ≥ J, RankReductionAt A j

private theorem cycle_card {p : List ℕ} (hn : p.Nodup) (hl : 3 ≤ p.length) :
    (cedges p).card = p.length := by
  rw [cedges, pedges, List.toFinset_card_of_nodup (nodup_wordEdges_close hn hl), length_wordEdges]
  cases p <;> simp

/-- Greedily remove long cycles, retaining a lifting map for any partition of the residue. -/
private theorem peel (e : Edges) (t : ℕ) :
    ∃ (r : Edges) (q : ℕ), r ⊆ e ∧
      (∀ p : List ℕ, p.Nodup → 3 ≤ p.length → cedges p ⊆ r → p.length ≤ t) ∧
      q * t ≤ e.card ∧ ∀ p, HasParts r p → HasParts e (q + p) := by
  classical
  by_cases h : ∃ p : List ℕ, p.Nodup ∧ 3 ≤ p.length ∧ cedges p ⊆ e ∧ t < p.length
  · obtain ⟨p, hn, hl, he, hlong⟩ := h
    have hcard := cycle_card hn hl
    have hcount := Finset.card_sdiff_add_card_eq_card he
    have hlt : (e \ cedges p).card < e.card := by omega
    obtain ⟨r, q, hr, hc, hq, lift⟩ := peel (e \ cedges p) t
    refine ⟨r, q + 1, hr.trans Finset.sdiff_subset, hc, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro k hk
      have hp : Piece (cedges p) := Or.inl ⟨p, hn, hl, rfl⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 q, Nat.add_left_comm] using
        hasParts_of_sdiff he hp.hasParts (lift k hk)
  · exact ⟨e, 0, Finset.Subset.rfl, fun p hn hl he => le_of_not_gt (fun hlong =>
      h ⟨p, hn, hl, he, hlong⟩), by simp, by simp⟩
termination_by e.card

/-- Rational price per vertex, bounded between `C` and `2*C`. -/
private def price (C : ℚ) (j : ℕ) : ℚ := C * (2 - 1 / ((j : ℚ) + 1))

private def loss (j : ℕ) : ℚ := 1 / (j : ℚ) ^ 3

private theorem loss_nonneg (j : ℕ) : 0 ≤ loss j := by unfold loss; positivity

private theorem price_lower {C : ℚ} (hC : 0 ≤ C) (j : ℕ) : C ≤ price C j := by
  have h : 1 / ((j : ℚ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℚ) j])
  simpa only [price, mul_one] using mul_le_mul_of_nonneg_left
    (show (1 : ℚ) ≤ 2 - 1 / ((j : ℚ) + 1) by linarith) hC

private theorem price_upper {C : ℚ} (hC : 0 ≤ C) (j : ℕ) : price C j ≤ 2 * C := by
  calc price C j ≤ C * 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC
       _ = _ := mul_comm ..

/-- The price increase absorbs five copies of the cubic error from rank 20 onwards. -/
private theorem loss_gap {j : ℕ} (hj : 20 ≤ j) :
    5 * loss j ≤ 1 / (((j : ℚ) + 1) * (j + 2)) := by
  have hjR : (20 : ℚ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < (j : ℚ) := by linarith
  rw [loss, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hprod := mul_le_mul (show (j : ℚ) + 1 ≤ 2 * j by linarith)
    (show (j : ℚ) + 2 ≤ 2 * j by linarith) (by positivity) (by positivity)
  nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hjR) (sq_nonneg (j : ℚ))]

private theorem price_step {C : ℚ} (hC : 1 ≤ C) {j : ℕ} (hj : 20 ≤ j) :
    loss j + (price C j + C * loss j) * (1 + loss j) ≤ price C (j + 1) := by
  have hC0 : 0 ≤ C := by linarith
  have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hj0 : 0 < (j : ℚ) := by linarith
  have hd0 := loss_nonneg j
  have hd1 : loss j ≤ 1 := (div_le_one (pow_pos hj0 3)).mpr (one_le_pow₀ hj1)
  calc loss j + (price C j + C * loss j) * (1 + loss j)
      ≤ price C j + C * (5 * loss j) := by
        nlinarith only [mul_le_mul_of_nonneg_right (price_upper hC0 j) hd0,
          mul_le_mul_of_nonneg_left hd1 (mul_nonneg hC0 hd0), mul_le_mul_of_nonneg_right hC hd0]
    _ ≤ price C j + C * (1 / (((j : ℚ) + 1) * (j + 2))) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left (loss_gap hj) hC0) _
    _ = price C (j + 1) := by
        simp only [price, Nat.cast_add, Nat.cast_one]
        field_simp
        ring

/-- The `N-W` term pays only for missing vertices, since the recursive price is at least `A`. -/
private theorem tile_charge {C : ℚ} {A j N W b p : ℕ}
    (hC : 0 ≤ C) (hA : (A : ℚ) ≤ C) (hj : 0 < j) (hw : W ≤ N)
    (hb : b * j ^ 3 ≤ A * N + A * (N - W) * j ^ 3)
    (hp : (p : ℚ) ≤ price C j * W) :
    ((p + b : ℕ) : ℚ) ≤ (price C j + C * loss j) * N := by
  have hx : 0 < (j : ℚ) ^ 3 := by exact_mod_cast pow_pos hj 3
  have hbR : (b : ℚ) * j ^ 3 ≤ (A : ℚ) * N + A * ((N : ℚ) - W) * j ^ 3 := by
    rw [← Nat.cast_sub hw]; exact_mod_cast hb
  have hb' : (b : ℚ) ≤ (A : ℚ) * N * loss j + A * ((N : ℚ) - W) := by
    apply ((le_div_iff₀ hx).mpr hbR).trans_eq
    unfold loss
    field_simp
  have hwR : (W : ℚ) ≤ N := by exact_mod_cast hw
  rw [Nat.cast_add]
  nlinarith only [hb', hp, mul_le_mul_of_nonneg_right (hA.trans (price_lower hC j))
    (sub_nonneg.mpr hwR), mul_le_mul_of_nonneg_right hA (mul_nonneg (Nat.cast_nonneg (α := ℚ) N) (loss_nonneg j))]

private theorem volume_charge {S n u j : ℕ} (hj : 0 < j) (hu : j ^ 3 ≤ u)
    (h : u * S ≤ (u + 1) * n) : (S : ℚ) ≤ (1 + loss j) * n := by
  have hx : 0 < (j : ℚ) ^ 3 := by exact_mod_cast pow_pos hj 3
  have hxu : (j : ℚ) ^ 3 ≤ u := by exact_mod_cast hu
  have hu0 := hx.trans_le hxu
  have h' : (u : ℚ) * S ≤ ((u : ℚ) + 1) * n := by exact_mod_cast h
  calc (S : ℚ) ≤ (1 + 1 / (u : ℚ)) * n := by
        apply le_of_mul_le_mul_left (a := (u : ℚ)) _ hu0
        apply h'.trans_eq
        field_simp
    _ ≤ (1 + loss j) * n := mul_le_mul_of_nonneg_right
        (add_le_add_right (one_div_le_one_div_of_le hx hxu) 1) (Nat.cast_nonneg _)

/-- Assemble integer budgets; even repeated or empty tiles incur no additive overhead. -/
private theorem sum_charge {l : List (Nodes × Edges)} {r : Edges} {B : ℚ}
    (ht : Tiles (l.map Prod.snd) r)
    (h : ∀ z ∈ l, ∃ p : ℕ, HasParts z.2 p ∧ (p : ℚ) ≤ B * z.1.card) :
    ∃ p : ℕ, HasParts r p ∧ (p : ℚ) ≤ B * (l.map (fun z => z.1.card)).sum := by
  induction l generalizing r with
  | nil => rw [← ht.2]; exact ⟨0, hasParts_empty, by simp⟩
  | cons z l ih =>
    change Tiles (z.2 :: l.map Prod.snd) r at ht
    obtain ⟨p, hp, hpc⟩ := h z (by simp)
    obtain ⟨q, hq, hqc⟩ := ih ht.tail (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨p + q, hasParts_of_sdiff (ht.subset_of_mem List.mem_cons_self) hp hq, ?_⟩
    simpa only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add] using add_le_add hpc hqc

private abbrev BoundAt (C : ℚ) (j : ℕ) : Prop :=
  ∀ (v : Nodes) (e : Edges), IsGraph v e → e.card ≤ rankScale j * v.card →
    ∃ p : ℕ, HasParts e p ∧ (p : ℚ) ≤ price C j * v.card

private theorem rank_step (split : OuterSplitterHypothesis) {C : ℚ} {A j : ℕ}
    (hC : 1 ≤ C) (hA : (A : ℚ) ≤ C) (hj : 20 ≤ j) (red : RankReductionAt A j)
    (ih : BoundAt C j) : BoundAt C (j + 1) := by
  intro v e hg hd
  let t := rankScale (j + 1) * rankUnit j
  let k := t * rankUnit j
  have hC0 : 0 ≤ C := by linarith
  have hj0 : 0 < j := by omega
  have hsu : 0 < rankScale (j + 1) := Nat.two_pow_pos _
  have hu : j ^ 3 < rankUnit j := Nat.lt_two_pow_self
  have hu0 : 0 < rankUnit j := Nat.two_pow_pos _
  have ht : 2 ≤ t := by
    have := Nat.le_mul_of_pos_left (rankUnit j) hsu
    have := pow_pos hj0 3
    dsimp only [t]
    omega
  have ht0 : 0 < t := by omega
  obtain ⟨r, q, hr, hc, hq, lift⟩ := peel e t
  have hgr : IsGraph v r := fun {_ _} he => hg (hr he)
  obtain ⟨l, htiled, hz, hsum⟩ := split v r k t hgr hc (Nat.mul_pos ht0 hu0) ht
  -- Cancel the scale in the cycle charge and the cutoff `t` in the volume charge.
  have hqu : q * rankUnit j ≤ v.card := by
    apply Nat.le_of_mul_le_mul_left (c := rankScale (j + 1)) _ hsu
    calc rankScale (j + 1) * (q * rankUnit j) = q * t := by dsimp only [t]; ring
         _ ≤ _ := hq.trans hd
  have hqr : (q : ℚ) ≤ loss j * v.card := by
    have hx : 0 < (j : ℚ) ^ 3 := by exact_mod_cast pow_pos hj0 3
    calc (q : ℚ) ≤ (v.card : ℚ) / (j : ℚ) ^ 3 := (le_div_iff₀ hx).mpr (by
           exact_mod_cast (Nat.mul_le_mul_left q hu.le).trans hqu)
         _ = _ := by unfold loss; ring
  let S := (l.map (fun z => z.1.card)).sum
  have hs : rankUnit j * S ≤ (rankUnit j + 1) * v.card := by
    apply Nat.le_of_mul_le_mul_left (c := t) _ ht0
    calc t * (rankUnit j * S) = k * S := (Nat.mul_assoc ..).symm
         _ ≤ (k + t) * v.card := hsum
         _ = _ := by dsimp only [k]; ring
  -- Recurse on each reduced graph separately. Only their part counts are combined.
  have htiles (z) (hmem : z ∈ l) :
      ∃ p : ℕ, HasParts z.2 p ∧ (p : ℚ) ≤ (price C j + C * loss j) * z.1.card := by
    obtain ⟨_, hgz, hsize⟩ := hz z hmem
    have hsize' : z.1.card ≤ 3 * rankScale (j + 1) * (rankUnit j) ^ 2 := calc
      z.1.card ≤ 2 * k + t := hsize
      _ ≤ 3 * k := by have : t ≤ k := Nat.le_mul_of_pos_right t hu0; omega
      _ = _ := by dsimp only [k, t]; ring
    obtain ⟨w, f, b, hwg, hw, hden, hb, putBack⟩ := red z.1 z.2 hgz hsize'
    obtain ⟨p, hp, hpc⟩ := ih w f hwg hden
    exact ⟨p + b, putBack p hp, tile_charge hC0 hA hj0 hw hb hpc⟩
  obtain ⟨p, hp, hpc⟩ := sum_charge htiled htiles
  refine ⟨q + p, lift p hp, ?_⟩
  have hB : 0 ≤ price C j + C * loss j :=
    add_nonneg (hC0.trans (price_lower hC0 j)) (mul_nonneg hC0 (loss_nonneg j))
  have hpr := hpc.trans (mul_le_mul_of_nonneg_left (volume_charge hj0 hu.le hs) hB)
  calc ((q + p : ℕ) : ℚ) = (q : ℚ) + p := Nat.cast_add ..
       _ ≤ loss j * v.card + (price C j + C * loss j) * ((1 + loss j) * v.card) :=
         add_le_add hqr hpr
       _ = (loss j + (price C j + C * loss j) * (1 + loss j)) * v.card := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (price_step hC hj) (Nat.cast_nonneg _)

/-- A bounded-circumference splitter and the stated local rank reduction imply a uniform
linear part bound, without any restriction on the size or density of the input graph. -/
theorem uniform_bound_of_rank_reduction (split : OuterSplitterHypothesis) (H : RankLocalReduction) :
    ∃ C : ℕ, ∀ (v : Nodes) (e : Edges), IsGraph v e → HasParts e (C * v.card) := by
  obtain ⟨A, J, red⟩ := H
  let base := max J 20
  let C := A + rankScale base + 1
  have hC : (1 : ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by dsimp only [C]; omega)
  have hC0 : (0 : ℚ) ≤ C := by linarith
  have hA : (A : ℚ) ≤ C := by exact_mod_cast (show A ≤ C by dsimp only [C]; omega)
  have hbase : (rankScale base : ℚ) ≤ C := by
    exact_mod_cast (show rankScale base ≤ C by dsimp only [C]; omega)
  have bound (i : ℕ) : BoundAt C (base + i) := by
    induction i with
    | zero =>
      simp only [Nat.add_zero]
      intro v e hg hd
      refine ⟨e.card, hg.hasParts_card, ?_⟩
      have hd' : (e.card : ℚ) ≤ (rankScale base : ℚ) * v.card := by exact_mod_cast hd
      exact hd'.trans (mul_le_mul_of_nonneg_right (hbase.trans (price_lower hC0 base)) (Nat.cast_nonneg _))
    | succ i ih =>
      have hcut : base ≤ base + i := by omega
      exact rank_step split hC hA ((le_max_right J 20).trans hcut)
        (red _ ((le_max_left J 20).trans hcut)) ih
  refine ⟨2 * C, fun v e hg => ?_⟩
  by_cases he : e.Nonempty
  · obtain ⟨q, hq⟩ := he
    have hv : 0 < v.card := by
      induction q using Sym2.inductionOn with
      | _ x y => exact Finset.card_pos.mpr ⟨x, (hg hq).1⟩
    let j := base + e.card
    have hd : e.card ≤ rankScale j * v.card := calc
      e.card ≤ j := Nat.le_add_left ..
      _ ≤ j ^ 4 := Nat.le_self_pow (by decide) j
      _ ≤ rankScale j := Nat.lt_two_pow_self.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ hv
    obtain ⟨p, hp, hpc⟩ := bound e.card v e hg hd
    apply hasParts_mono hp
    exact_mod_cast hpc.trans (mul_le_mul_of_nonneg_right (price_upper hC0 j) (Nat.cast_nonneg v.card))
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact hasParts_mono hasParts_empty (Nat.zero_le _)

end E184
