import Submission.Rich

/-! Cut expansion on ambient finsets and the large scored seed. -/

namespace EG184
open Finset EG184Rich

open scoped Classical in
/-- Expansion of the actual induced edge set on `D`, counts in the ambient type.
Both shores may be empty. No hypothesis on the size of the first shore. -/
def CutExpands {V : Type*} (G : SimpleGraph V) (D : Finset V) (u : ℕ) : Prop :=
  ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = D → u * min X.card Y.card ≤ cut G X Y

theorem CutExpands.mono {V : Type*} {G : SimpleGraph V} {D : Finset V} {u w : ℕ}
    (h : CutExpands G D u) (hle : w ≤ u) : CutExpands G D w :=
  fun X Y hd hU => (Nat.mul_le_mul_right _ hle).trans (h X Y hd hU)

/-- Apply the cut certificate with the caller's equality decision procedure. -/
theorem CutExpands.partition {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V} {u : ℕ}
    (h : CutExpands G D u) (X Y : Finset V) (hd : Disjoint X Y) (hu : X ∪ Y = D) :
    u * min X.card Y.card ≤ cut G X Y := by
  apply h X Y hd
  ext x
  simpa only [mem_union] using (Finset.ext_iff.mp hu x)

theorem CutExpands.shore {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V} {u : ℕ}
    (h : CutExpands G D u) {X : Finset V} (hx : X ⊆ D) :
    u * min X.card (D \ X).card ≤ cut G X (D \ X) :=
  h.partition _ _ disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hx)

open scoped Classical in
/-- Degree sum identifies the rational score mass with the library edge count. -/
theorem selector_mass_univ {V : Type*} [Fintype V] (G : SimpleGraph V) [I : Fintype G.edgeSet] :
    mass G univ = (G.edgeFinset.card : ℚ) := by
  classical
  rw [Subsingleton.elim I G.fintypeEdgeSet]
  have h : cut G univ univ = 2 * (@SimpleGraph.edgeFinset _ G G.fintypeEdgeSet).card := by
    simpa only [cut, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using
      G.sum_degrees_eq_twice_card_edges
  simp only [mass, h, Nat.cast_mul, Nat.cast_ofNat]; ring

private theorem selector_cut_self_le {V : Type*} (G : SimpleGraph V) (X : Finset V) :
    cut G X X ≤ X.card ^ 2 := by
  classical
  calc
    _ ≤ ∑ _x ∈ X, X.card := sum_le_sum fun x _ => card_filter_le X (G.Adj x)
    _ = _ := by simp [pow_two]

open scoped Classical in
/-- For any denominator `q` and integer seed expansion `d`, it is enough that
the logarithmic score penalty is at most half the starting density. -/
theorem exists_dense_scored_seed {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {q d : ℕ} (hn : 0 < Fintype.card V) (hdense : (Fintype.card V)^2 < G.edgeFinset.card * q)
    (hpen : 2 * d * (Fintype.card V).log2 * q ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ Fintype.card V ≤ S.card * q ∧ CutExpands G S d := by
  classical
  let n := Fintype.card V
  let B := (univ : Finset V)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hq : q ≠ 0 := by intro h; simp [h] at hdense
  have hqQ : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hB : B.Nonempty := card_pos.mp (by simpa [B] using hn)
  obtain ⟨S,-,hS,hscore,hcuts⟩ := exists_scored_seed G (d : ℚ) (Nat.cast_nonneg _) B hB
  have hsQ : (0 : ℚ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hmass : mass G S / S.card ≤ (S.card : ℚ) / 2 := by
    rw [div_le_iff₀ hsQ, mass]
    have hc : (cut G S S : ℚ) ≤ (S.card : ℚ)^2 := by exact_mod_cast selector_cut_self_le G S
    linarith only [hc]
  have hlow : (n : ℚ) / (2 * q) < score G d B := by
    have hd : (n : ℚ)^2 < (G.edgeFinset.card : ℚ) * q := by exact_mod_cast hdense
    have hp : (2 : ℚ) * d * n.log2 * q ≤ n := by exact_mod_cast hpen
    simp only [score, B, selector_mass_univ, card_univ]
    change _ < _ / (n : ℚ) - (d : ℚ) * n.log2
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hnQ]
    apply (mul_lt_mul_iff_of_pos_right (show (0 : ℚ) < 2*q by positivity)).mp
    field_simp
    nlinarith only [hd, mul_le_mul_of_nonneg_left hp hnQ.le]
  have hupp : score G d S ≤ (S.card : ℚ) / 2 := by
    unfold score
    exact (sub_le_self _ (by positivity)).trans hmass
  have hsize' : (n : ℚ) < S.card * (q : ℚ) := by
    have h := (div_lt_iff₀ (show (0 : ℚ) < 2*q by positivity)).mp ((hlow.trans_le hscore).trans_le hupp)
    linarith only [h]
  refine ⟨S,hS,by exact_mod_cast hsize'.le,?_⟩
  intro X Y hxy hu
  by_cases hx : X.Nonempty
  · by_cases hy : Y.Nonempty
    · rcases le_total X.card Y.card with h|h
      · rw [min_eq_left h]; exact_mod_cast hcuts X Y hx hy hxy hu h
      · rw [min_eq_right h, cut_comm]
        exact_mod_cast hcuts Y X hy hx hxy.symm ((union_comm Y X).trans hu) h
    · simp [not_nonempty_iff_eq_empty.mp hy]
  · simp [not_nonempty_iff_eq_empty.mp hx]

end EG184
