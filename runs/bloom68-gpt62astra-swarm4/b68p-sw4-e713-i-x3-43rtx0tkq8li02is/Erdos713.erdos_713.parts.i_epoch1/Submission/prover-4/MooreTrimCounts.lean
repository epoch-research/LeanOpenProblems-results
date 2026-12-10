import Submission.MooreDirections
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Sqrt

/-!
# Spanning deletion and the finite near-Moore budget

All pairs are ordered; the diagonal is omitted from `repeatMass` and `missTotal`.
The variance is taken about the *prescribed* integer `k`, not about the mean.
-/

namespace Erdos713.Moore.Trim

open Finset SimpleGraph

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

/-- Isolate a finset without changing the ambient type. -/
def isolate (B : Finset I) : SimpleGraph I where
  Adj x y := G.Adj x y ∧ x ∉ B ∧ y ∉ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (B : Finset I) : DecidableRel (isolate G B).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x ∉ B ∧ y ∉ B))

omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
theorem isolate_le (B : Finset I) : isolate G B ≤ G := fun _ _ h => h.1

/-- Missing darts are paid for by twice the sum of degrees of the isolated labels.
This estimate needs no bound on the maximum degree. -/
theorem isolate_dart_cost (B : Finset I) : Fintype.card G.Dart ≤
    Fintype.card (isolate G B).Dart + 2 * ∑ x ∈ B, G.degree x := by
  let lost := B.biUnion fun x => G.incidenceFinset x
  have hsub : G.edgeFinset ⊆ (isolate G B).edgeFinset ∪ lost := by
    rintro ⟨a,b⟩ he
    have hab := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    apply mem_union.mpr
    by_cases ha : a ∈ B
    · exact Or.inr (mem_biUnion.mpr ⟨a, ha, (G.mem_incidenceFinset ..).mpr
        (G.mk'_mem_incidenceSet_iff.mpr ⟨hab, Or.inl rfl⟩)⟩)
    by_cases hb : b ∈ B
    · exact Or.inr (mem_biUnion.mpr ⟨b, hb, (G.mem_incidenceFinset ..).mpr
        (G.mk'_mem_incidenceSet_iff.mpr ⟨hab, Or.inr rfl⟩)⟩)
    exact Or.inl (mem_edgeFinset.mpr ((isolate G B).mem_edgeSet.mpr ⟨hab, ha, hb⟩))
  have hc : lost.card ≤ ∑ x ∈ B, G.degree x := by
    simpa only [lost, card_incidenceFinset_eq_degree] using
      (card_biUnion_le (s := B) (t := fun x => G.incidenceFinset x))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [G.dart_card_eq_twice_card_edges, dart_card_eq_twice_card_edges]
  omega

theorem codeg_mono {H : SimpleGraph I} [DecidableRel H.Adj] (h : H ≤ G) (x y : I) :
    codeg H x y ≤ codeg G x y := card_le_card fun _ hz =>
  (mem_common G).mpr ⟨h ((mem_common H).mp hz).1, h ((mem_common H).mp hz).2⟩

/-- Monotonicity of the *weighted* repeated joins; misses themselves need not be monotone. -/
theorem repeatMass_mono {H : SimpleGraph I} [DecidableRel H.Adj] (h : H ≤ G) :
    repeatMass H ≤ repeatMass G := by
  rw [repeatMass_eq_sum, repeatMass_eq_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hh : x ≠ y ∧ 1 < codeg H x y
  · have hc := codeg_mono G h x y
    rw [if_pos hh, if_pos ⟨hh.1, hh.2.trans_le hc⟩]; exact hc
  · rw [if_neg hh]; exact Nat.zero_le _

omit [DecidableRel G.Adj] in
private theorem transpose (F : I → I → Finset I) :
    (∑ x, (univ.filter fun p : I × I => x ∈ F p.1 p.2).card) = ∑ a, ∑ b, (F a b).card := by
  simp only [card_filter]; rw [sum_comm]; simp [Fintype.sum_prod_type]

/-- Number of repeated ordered two-paths whose *middle* vertex is `x`. -/
def centerBad (x : I) : ℕ := (univ.filter fun p : I × I => x ∈ repeats G p.1 p.2).card

theorem sum_centerBad : ∑ x, centerBad G x = repeatMass G := transpose (repeats G)

/-- Distinct common neighbors of `x,y` form a defective endpoint pair through `x`.
In particular even one large codegree is visible to the middle-vertex budget. -/
theorem codeg_mul_pred_le {x y : I} (hne : x ≠ y) :
    codeg G x y * (codeg G x y - 1) ≤ centerBad G x := by
  have hs : (common G x y).offDiag ⊆ univ.filter fun p : I × I => x ∈ repeats G p.1 p.2 := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp
    obtain ⟨hxa,hya⟩ := (mem_common G).mp ha
    obtain ⟨hxb,hyb⟩ := (mem_common G).mp hb
    have hx := (mem_common G).mpr ⟨hxa.symm,hxb.symm⟩
    have hy := (mem_common G).mpr ⟨hya.symm,hyb.symm⟩
    have hbig : 1 < codeg G a b := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
    have hrep : a ≠ b ∧ 1 < codeg G a b := ⟨hab,hbig⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [repeats, if_pos hrep] using hx⟩
  simpa only [codeg, offDiag_card, Nat.mul_sub_left_distrib, mul_one, centerBad] using card_le_card hs

private theorem sum_codeg : ∑ a, ∑ b, codeg G a b = ∑ x, G.degree x ^ 2 := by
  unfold codeg; rw [← transpose (common G)]
  apply sum_congr rfl; intro x _
  have h : (univ.filter fun p : I × I => x ∈ common G p.1 p.2) =
      G.neighborFinset x ×ˢ G.neighborFinset x := by
    ext ⟨a,b⟩; simp only [mem_filter, mem_univ, true_and, mem_common, mem_product,
      mem_neighborFinset, G.adj_comm a x, G.adj_comm b x]
  rw [h, card_product, card_neighborFinset_eq_degree, sq]

/-- Square deviations, in natural numbers. -/
def variance (k : ℕ) : ℕ := ∑ x, (Nat.dist (G.degree x) k)^2

private theorem dist_identity (d k : ℕ) : (Nat.dist d k)^2 + 2*k*d = d^2 + k^2 := by
  rcases le_total d k with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    have hk := Nat.sub_add_cancel h
    calc
      _ = (k-d)^2 + 2*((k-d)+d)*d := by rw [hk]
      _ = d^2 + ((k-d)+d)^2 := by ring
      _ = _ := by rw [hk]
  · rw [Nat.dist_eq_sub_of_le_right h]
    have hd := Nat.sub_add_cancel h
    calc
      _ = (d-k)^2 + 2*k*((d-k)+k) := by rw [hd]
      _ = ((d-k)+k)^2 + k^2 := by ring
      _ = _ := by rw [hd]

/-- A single exact ledger: the off-diagonal two-walks are the unique joins plus
all the paths over repeated joins. The diagonal on the walk side has weight `#Dart`. -/
theorem defect_identity (k : ℕ) :
    variance G k + missTotal G + Fintype.card I + 2*k*Fintype.card G.Dart =
      Fintype.card I ^ 2 + Fintype.card G.Dart + repeatMass G + Fintype.card I * k^2 := by
  have h (a b : I) : (if b ≠ a ∧ codeg G a b ≠ 1 then 1 else 0) +
      (if a = b then 1 else 0) + codeg G a b = 1 + (if a = b then G.degree a else 0) +
      (if a ≠ b ∧ 1 < codeg G a b then codeg G a b else 0) := by
    by_cases he : a = b
    · subst b; simp
    · by_cases hm : 1 < codeg G a b
      · simp [he, Ne.symm he, hm, ne_of_gt hm]
      · simp [he, Ne.symm he, hm]; split <;> omega
  have hsum := sum_congr (s₁ := univ) rfl fun a _ => sum_congr (s₁ := univ) rfl fun b _ => h a b
  simp only [sum_add_distrib, ← missTotal_eq_sum, ← repeatMass_eq_sum, sum_codeg, sum_ite_eq,
    mem_univ, if_true, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ] at hsum
  have hv := sum_congr (s₁ := univ) rfl fun x _ => dist_identity (G.degree x) k
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, ← mul_sum] at hv
  rw [G.dart_card_eq_sum_degrees, variance, sq (Fintype.card I)]
  omega

/-- Natural, division-free deficit at the floor-square-root scale. -/
def gap (k : ℕ) : ℕ := Fintype.card I * k - Fintype.card G.Dart

/-- Inverse-error `s`: both the missing darts and the repeated two-path mass are small. -/
structure Near (k s : ℕ) : Prop where
  darts : s * gap G k ≤ Fintype.card I * k
  repeats : s * repeatMass G ≤ Fintype.card I ^ 2

private theorem defect_arith {n k M R W s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k)
    (hlo : k^2 ≤ n) (hhi : n ≤ k^2+2*k)
    (hbal : W+n+2*k*M = n^2+M+R+n*k^2)
    (he : s * (n*k - M) ≤ n*k) (hr : s*R ≤ n^2) : s*W ≤ 6*n^2 := by
  let p := 2*k-1
  have hp : p+1 = 2*k := by dsimp [p]; omega
  have hM : p*M + M = 2*k*M := by rw [← Nat.add_one_mul, hp]
  have hbal' : W+p*M ≤ n^2+R+n*k^2 := by omega
  have hbase : s*(n*k) ≤ s*M+n*k := by
    have hb : n*k ≤ M + (n*k - M) := by omega
    nlinarith only [Nat.mul_le_mul_left s hb, he]
  have hledger : s*W+s*p*(n*k) ≤ s*(n^2+R+n*k^2) + p*(n*k) := by
    nlinarith only [Nat.mul_le_mul_left s hbal', Nat.mul_le_mul_left p hbase]
  have hpk : p*(n*k) + n*k = 2*n*k^2 := by nlinarith only [congrArg (· * (n*k)) hp]
  have hsk : s*n*k ≤ n^2 := by nlinarith only [Nat.mul_le_mul_left (n*k) hs, Nat.mul_le_mul_left n hlo]
  nlinarith only [hledger, hpk, congrArg (s * ·) hpk, Nat.mul_le_mul_left (s*n) hhi,
    hsk, hr, Nat.mul_le_mul_left n hlo, Nat.zero_le (n*k)]

/-- Near-Moore density controls both the degree variance and the number of
ordered pairs without a unique join, even before the degree cutoff. -/
theorem Near.defects {k s : ℕ} (h : Near G k s) (hk : 1 ≤ k) (hs : s ≤ k)
    (hlo : k^2 ≤ Fintype.card I) (hhi : Fintype.card I ≤ k^2 + 2*k) :
    s * (variance G k + missTotal G) ≤ 6 * Fintype.card I ^ 2 :=
  defect_arith hk hs hlo hhi (defect_identity G k) h.darts h.repeats

end Erdos713.Moore.Trim
