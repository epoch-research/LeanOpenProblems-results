import Submission.EG.CoresBasic

/-! # Sparse-cut extraction

At a split of orders `a,b`, the smaller side's integer logarithm drops
by at least one. Thus `n * n.log2` pays for the smaller side, including
for unbalanced cuts; there is no charge for the depth of the larger side.
-/

namespace EG.Cores

theorem Family.union {X Y E h C D} (hC : Family X E h C) (hD : Family Y E h D)
    (hd : Disjoint X Y) : Family (X ∪ Y) E h (C ∪ D) where
  sub A ha := (Finset.mem_union.mp ha).elim
    (fun hA => (hC.sub A hA).trans Finset.subset_union_left)
    (fun hA => (hD.sub A hA).trans Finset.subset_union_right)
  disj := by
    rw [Finset.coe_union]
    exact hC.disj.union hD.disj (fun _ ha _ hb _ => hd.mono (hC.sub _ ha) (hD.sub _ hb))
  two_le A ha := (Finset.mem_union.mp ha).elim (hC.two_le A) (hD.two_le A)
  expands A ha := (Finset.mem_union.mp ha).elim (hC.expands A) (hD.expands A)

/-- Discrete potential paying for one copy of each vertex on the smaller side. -/
theorem log2_split_charge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a * a.log2 + b * b.log2 + min a b ≤ (a+b) * (a+b).log2 := by
  have small {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
      x * x.log2 + y * y.log2 + x ≤ (x+y) * (x+y).log2 := by
    simp only [Nat.log2_eq_log_two]
    have hl : Nat.log 2 x + 1 ≤ Nat.log 2 (x+y) := by
      rw [← Nat.log_mul_base Nat.one_lt_two hx.ne']
      exact Nat.log_mono_right (by omega)
    have hm : Nat.log 2 y ≤ Nat.log 2 (x+y) := Nat.log_mono_right (by omega)
    simpa [Nat.mul_add, Nat.add_mul, Nat.add_right_comm] using
      Nat.add_le_add (Nat.mul_le_mul_left x hl) (Nat.mul_le_mul_left y hm)
  rcases le_total a b with hab | hba
  · simpa [min_eq_left hab] using small ha hab
  · rw [min_eq_right hba, Nat.add_comm a b, Nat.add_comm (a * a.log2)]
    exact small hb hba

private noncomputable def rest (E : Edges) (T : VSet) (C : Finset VSet) :=
  inside E T \ interiors E C

private theorem rest_split (E : Edges) (X Y : VSet) (C D : Finset VSet) :
    (rest E (X ∪ Y) (C ∪ D)).card ≤ (rest E X C).card + (rest E Y D).card + cross E X Y := by
  have hs : rest E (X ∪ Y) (C ∪ D) ⊆ rest E X C ∪ rest E Y D ∪ between E X Y := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp hi
      rw [show interiors E (C ∪ D) = interiors E C ∪ interiors E D from Finset.union_biUnion] at hn
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨mem_inside_mk.mpr ⟨he, hx, hy⟩, fun ha => hn (Finset.mem_union_left _ ha)⟩))
      · exact Finset.mem_union_right _ (mem_between he hx hy)
      · rw [Sym2.eq_swap (a := x) (b := y)] at he ⊢
        exact Finset.mem_union_right _ (mem_between he hy hx)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨mem_inside_mk.mpr ⟨he, hx, hy⟩, fun ha => hn (Finset.mem_union_right _ ha)⟩))
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_union_le ..) (card_between_le ..)))

private theorem extract_aux {S : VSet} {E : Edges} {h : ℝ} (hg : On S E) (hh : 0 < h) (T : VSet) :
    ∃ C, Family T E h C ∧ ((rest E T C).card : ℝ) ≤ h * (T.card * T.card.log2 : ℕ) := by
  classical
  by_cases ht : 2 ≤ T.card
  · by_cases he : Expands E T h
    · refine ⟨{T}, ⟨by simp, by simp,
          by simpa, by simpa⟩, ?_⟩
      simp [rest, interiors]; positivity
    · unfold Expands at he
      push Not at he
      obtain ⟨X, hx, hcut⟩ := he
      let Y := T \ X
      change (cross E X Y : ℝ) < h * (min X.card Y.card : ℕ) at hcut
      have hpos : 0 < min X.card Y.card := by
        by_contra! h0
        rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, mul_zero] at hcut
        exact (Nat.cast_nonneg _).not_gt hcut
      have hxy : X.card + Y.card = T.card := by
        have := Finset.card_sdiff_add_card_eq_card hx
        dsimp only [Y]; omega
      have hl : X.card < T.card := by omega
      have hr : Y.card < T.card := by omega
      obtain ⟨C, hc, hc'⟩ := extract_aux hg hh X
      obtain ⟨D, hd, hd'⟩ := extract_aux hg hh Y
      have hU : X ∪ Y = T := Finset.union_sdiff_of_subset hx
      refine ⟨C ∪ D, hU ▸ hc.union hd Finset.disjoint_sdiff, ?_⟩
      have charged : X.card * X.card.log2 + Y.card * Y.card.log2 + min X.card Y.card ≤
          T.card * T.card.log2 := hxy ▸ log2_split_charge (a := X.card) (b := Y.card) (by omega) (by omega)
      have hrec := rest_split E X Y C D
      rw [hU] at hrec
      calc
        _ ≤ ((rest E X C).card : ℝ) + (rest E Y D).card + cross E X Y := by exact_mod_cast hrec
        _ ≤ h * (X.card * X.card.log2 : ℕ) + h * (Y.card * Y.card.log2 : ℕ) +
            h * (min X.card Y.card : ℕ) := add_le_add (add_le_add hc' hd') hcut.le
        _ = h * ((X.card * X.card.log2 + Y.card * Y.card.log2 + min X.card Y.card : ℕ) : ℝ) := by
          push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast charged) hh.le
  · have hi : inside E T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro he
        obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp he
        exact (hg he).2.2 (Finset.card_le_one.mp (by omega : T.card ≤ 1) x hx y hy)
    exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp [rest, hi]; positivity⟩
termination_by T.card

/-- Initial nonsingleton cores and the exact sparse remainder. The bound even
uses `log2 s` without the additional `1`. Use `Family.part_order` and
`Family.count_le` independently on any later family as well. -/
theorem initial {S : VSet} {E : Edges} {h : ℝ} (hg : On S E) (hh : 0 < h) :
    ∃ C : Finset VSet, Family S E h C ∧ (C.card : ℝ) ≤ (S.card : ℝ) / h ∧
      (∀ A ∈ C, h + 1 ≤ (A.card : ℝ)) ∧
      ((remainder E C).card : ℝ) ≤ h * S.card * S.card.log2 := by
  obtain ⟨C, hc, hm⟩ := extract_aux hg hh S
  refine ⟨C, hc, hc.count_le hh, fun _ ha => hc.part_order ha, ?_⟩
  simpa [rest, remainder, inside_eq_of_on hg, mul_assoc] using hm

end EG.Cores
