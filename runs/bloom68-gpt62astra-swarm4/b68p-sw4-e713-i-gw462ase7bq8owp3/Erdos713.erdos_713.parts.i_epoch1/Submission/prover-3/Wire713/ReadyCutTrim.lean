import Submission.Wire713.CoreReady

/-! # Counting and high-degree trimming for an oriented cut

In a `K_{h,h}`-free graph only `O_{q,h}(1)` vertices have degree above `n / q`,
once `n` is large enough. We use a fixed-width rectangle: if we select `(h+1)*q`
high rows, then all but `O_{q,h}(1)` columns meet at most `h` selected rows. This
counts only `h`-sets in the bounded set of rows; the threshold in `n` may be huge.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Wire713.Clean.ReadyCut

variable {V : Type*} [Fintype V]

/-- Neighbors of a vertex on the specified shore. -/
abbrev row (G : SimpleGraph V) (B : Finset V) (x : V) : Finset V := G.neighborFinset x ∩ B

lemma row_mono (G : SimpleGraph V) {B B' : Finset V} (h : B ⊆ B') (x : V) :
    row G B x ⊆ row G B' x := fun _ hy =>
  mem_inter.mpr ⟨(mem_inter.mp hy).1, h (mem_inter.mp hy).2⟩

lemma cut_comm (G : SimpleGraph V) (A B : Finset V) : cutCount G A B = cutCount G B A := by
  classical
  have e (U : Finset V) (v : V) : G.neighborFinset v ∩ U = U.filter (G.Adj v) := by
    ext; simp [and_comm]
  simp only [cutCount, e, card_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

lemma cut_le (G : SimpleGraph V) (A B : Finset V) (d : ℕ)
    (hd : ∀ x ∈ A, (row G B x).card ≤ d) : cutCount G A B ≤ A.card * d := by
  simpa only [cutCount, smul_eq_mul] using A.sum_le_card_nsmul (fun x => (row G B x).card) d hd

lemma le_cut (G : SimpleGraph V) (A B : Finset V) (d : ℕ)
    (hd : ∀ x ∈ A, d ≤ (row G B x).card) : A.card * d ≤ cutCount G A B := by
  simpa only [cutCount, sum_const, smul_eq_mul] using sum_le_sum hd

private lemma drop_left (G : SimpleGraph V) (A B S : Finset V) (d : ℕ)
    (hd : ∀ x ∈ A, (row G B x).card ≤ d) :
    cutCount G A B ≤ cutCount G (A \ S) B + S.card * d := by
  have e : cutCount G (A \ S) B + cutCount G (A ∩ S) B = cutCount G A B := by
    unfold cutCount
    rw [← sum_union (disjoint_sdiff_inter A S), sdiff_union_inter]
  rw [← e]
  exact Nat.add_le_add_left ((cut_le G _ _ _ (fun x hx => hd x (mem_inter.mp hx).1)).trans
    (Nat.mul_le_mul_right _ (card_le_card inter_subset_right))) _

/-- Dropping vertices on both shores loses at most the sum of the two deletion
budgets times the maximum restricted degree. -/
lemma drop_cut (G : SimpleGraph V) (A B S T : Finset V) (d : ℕ)
    (hA : ∀ x ∈ A, (row G B x).card ≤ d) (hB : ∀ y ∈ B, (row G A y).card ≤ d) :
    cutCount G A B ≤ cutCount G (A \ S) (B \ T) + (S.card + T.card) * d := by
  have h₁ := drop_left G A B S d hA
  have h₂ := drop_left G B (A \ S) T d fun y hy =>
    (card_le_card (row_mono G sdiff_subset y)).trans (hB y hy)
  rw [cut_comm G B, cut_comm G (B \ T)] at h₂
  rw [Nat.add_mul]
  omega

/-- Vertices above the global degree cap. Global trimming in particular bounds
both directional maxima for *every* subsequent restriction of the cut. -/
def high (G : SimpleGraph V) (q : ℕ) : Finset V :=
  univ.filter fun x => Fintype.card V / q < (G.neighborFinset x).card

private def common (G : SimpleGraph V) (U : Finset V) : Finset V :=
  univ.filter fun y => ∀ x ∈ U, G.Adj x y

private lemma common_lt (G : SimpleGraph V) {h : ℕ}
    (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G) (U : Finset V) (hu : U.card = h) :
    (common G U).card < h := by
  by_contra! hn
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hn
  apply hf
  refine completeBipartiteGraph_isContained_iff.mpr ⟨U, T, by simpa using hu, by simpa using hc, ?_⟩
  intro x hx y hy
  exact (mem_filter.mp (hT hy)).2 x hx

/-- A quantitative rectangular bound. Here `m = (h+1)*q` is independent of the
order of the host. In particular at most `m` high-degree vertices are discarded. -/
theorem high_card_lt (G : SimpleGraph V) (q h : ℕ) (hq : 0 < q)
    (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (hn : 2 ^ ((h+1)*q) * h * ((h+1)*q) ≤ Fintype.card V) :
    (high G q).card < (h+1)*q := by
  classical
  let m := (h+1)*q
  let n := Fintype.card V
  change (high G q).card < m
  by_contra! hbig
  obtain ⟨U, hU, hu⟩ := exists_subset_card_eq hbig
  -- Every column having at least h selected neighbors belongs to this union.
  let P := (U.powersetCard h).biUnion (common G)
  have hp : P.card ≤ 2^m * h := by
    calc
      _ ≤ (U.powersetCard h).card * h := card_biUnion_le_card_mul _ _ _ fun T hT =>
        (common_lt G hf T (mem_powersetCard.mp hT).2).le
      _ ≤ U.powerset.card * h := Nat.mul_le_mul_right _ (card_le_card fun T hT =>
        mem_powerset.mpr (mem_powersetCard.mp hT).1)
      _ = _ := by rw [card_powerset, hu]
  have hout : ∀ y ∈ (univ \ P), (row G U y).card ≤ h := by
    intro y hy
    by_contra! hc
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hc.le
    apply (mem_sdiff.mp hy).2
    refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hT.trans inter_subset_right, ht⟩,
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro x hx
    exact ((G.mem_neighborFinset y x).mp (mem_inter.mp (hT hx)).1).symm
  have upper : cutCount G univ U ≤ n*h + 2^m*h*m := by
    calc
      _ ≤ cutCount G (univ \ P) U + P.card*m := drop_left G _ _ _ _ fun _ _ =>
        (card_le_card inter_subset_right).trans hu.le
      _ ≤ n*h + 2^m*h*m := Nat.add_le_add
        ((cut_le G _ U h hout).trans (Nat.mul_le_mul_right h (card_le_univ _)))
        (Nat.mul_le_mul_right _ hp)
  have lower : (h+1)*n < cutCount G univ U := by
    calc
      _ < m*(n/q+1) := by
        change (h+1)*n < ((h+1)*q)*(n/q+1)
        rw [Nat.mul_assoc, Nat.mul_comm q]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hq)
          (Nat.succ_pos _)
      _ ≤ cutCount G U univ := by
        rw [← hu]
        apply le_cut
        intro x hx
        have := (mem_filter.mp (hU hx)).2
        simpa only [row, inter_univ] using Nat.succ_le_of_lt this
      _ = _ := cut_comm G U univ
  change 2^m*h*m ≤ n at hn
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h n] at lower
  omega

/-- Trim at most `O_{q,h}(n)` incidences, leaving subsets of the specified shores
all of whose vertices have (even global) degree at most `n/q`. -/
theorem trim_high (G : SimpleGraph V) (A B : Finset V) (q h : ℕ) (hq : 0 < q)
    (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (hn : 2 ^ ((h+1)*q) * h * ((h+1)*q) ≤ Fintype.card V) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (∀ x ∈ A', (G.neighborFinset x).card ≤ Fintype.card V / q) ∧
      (∀ y ∈ B', (G.neighborFinset y).card ≤ Fintype.card V / q) ∧
      cutCount G A B ≤ cutCount G A' B' + (2*((h+1)*q))*Fintype.card V := by
  classical
  let S := high G q
  have cap (U : Finset V) : ∀ x ∈ U \ S, (G.neighborFinset x).card ≤ Fintype.card V / q := by
    intro x hx
    exact le_of_not_gt fun hx' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hx'⟩)
  refine ⟨A \ S, sdiff_subset, B \ S, sdiff_subset, cap _, cap _, ?_⟩
  have hc : S.card < (h+1)*q := high_card_lt G q h hq hf hn
  exact (drop_cut G A B S S _ (fun _ _ => card_le_univ _) (fun _ _ => card_le_univ _)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : S.card + S.card ≤ 2*((h+1)*q))) _)

end Wire713.Clean.ReadyCut
