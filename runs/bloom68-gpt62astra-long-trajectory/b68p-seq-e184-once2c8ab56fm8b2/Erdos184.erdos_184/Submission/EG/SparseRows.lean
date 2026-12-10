import Submission.EG.Rows
import Submission.EG.SparseRowsChunk
import Submission.EG.SparseRowsAccount

/-! Partition a bounded-degree graph into joined rows of two-vertex paths,
up to one unused edge per matching/label bin. -/

namespace EG
namespace SparseRows

/-- Sum the per-bin inequalities without rounding, charging the two possible
short pieces to their tag instead of to their vertices. -/
private theorem pack_tags {D : Finset ℕ} {f : ℕ → ℕ} {d : ℕ} {J : Edges} {tag : Edge → Tag}
    (hd : 0 < d) (hbin : ∀ k : Tag, Bin D f k.2.1 k.2.2 (J.filter fun e => tag e = k))
    (T : Finset Tag) : ∃ rs F, Packing f d (J.filter fun e => tag e ∈ T) rs F ∧
      (rs.length + F.card)*d ≤ (J.filter fun e => tag e ∈ T).card + (2*T.card)*d := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Finset.filter_false, Finset.card_empty, mul_zero, zero_mul, add_zero]
    exact ⟨[], ∅, Packing.unused .., by simp⟩
  | insert k T hk ih =>
    let B := J.filter fun e => tag e = k
    let K := J.filter fun e => tag e ∈ T
    have hdis : Disjoint B K := Finset.disjoint_left.mpr fun e hb he =>
      hk ((Finset.mem_filter.mp hb).2 ▸ (Finset.mem_filter.mp he).2)
    have hu : B ∪ K = J.filter fun e => tag e ∈ insert k T := by
      ext e; simp [B, K, and_or_left]
    obtain ⟨rs, F, p, hc⟩ := pack_bin hd (hbin k)
    obtain ⟨ts, H, u, ht⟩ := ih
    rw [← hu]
    refine ⟨rs ++ ts, F ∪ H, p.append u hdis, ?_⟩
    rw [List.length_append, Finset.card_union_of_disjoint (hdis.mono p.extra u.extra),
      Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hk]
    calc
      (rs.length + ts.length + (F.card + H.card)) * d =
          (rs.length + F.card)*d + (ts.length + H.card)*d := by ring
      _ ≤ (B.card + 2*d) + (K.card + 2*T.card*d) := Nat.add_le_add hc ht
      _ = _ := by ring

private theorem tag_budget {q : ℕ} (hq : 1 ≤ q) : 2*(palette (q^6500) (q^100)).card ≤ 10*q^6800 := by
  rw [palette_card]
  have hc : 2*q^6500 + 1 ≤ 3*q^6500 := by
    rw [Nat.succ_mul 2]
    exact Nat.add_le_add_left (one_le_pow₀ (n := 6500) hq) _
  calc
    2*((2*q^6500 + 1)*(q^100*q^100)) ≤ 2*((3*q^6500)*(q^100*q^100)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = 6*q^(6500+(100+100)) := by rw [pow_add q 6500 (100+100), pow_add q 100 100]; ring
    _ ≤ 10*q^6800 := Nat.mul_le_mul (by decide) (pow_le_pow_right' hq (by decide))

end SparseRows

open SparseRows in
/-- Greedily split the edges into matchings and group each matching by its two
endpoint labels. Alternating orientations in even chunks joins the rows, and
the distinct edge keys bound the endpoint load by the degree. -/
theorem sparse_rows {q : ℕ} (hq : 2^10000 ≤ q) {D : Finset ℕ} {J : Edges} {f : ℕ → ℕ}
    (hJ : On D J) (hf : ∀ x ∈ D, f x < q^100) (hd : ∀ x ∈ D, (nbr D J x).card ≤ q^6500) :
    ∃ (rs : List Row) (F : Edges), F ⊆ J ∧ RowsOK rs D f J (2*q^6500+2) (q^6500) ∧
      J ⊆ unitEdges rs ∪ F ∧ rs.length + F.card ≤ D.card + 10*q^6800 := by
  have hq₁ : 1 ≤ q := (one_le_pow₀ (n := 10000) (by decide : 1 ≤ (2:ℕ))).trans hq
  have hpos : 0 < q^6500 := one_le_pow₀ (n := 6500) hq₁
  obtain ⟨tag, htag, hbin⟩ := label_bins hJ hd hf
  obtain ⟨ss, F, hp, hc⟩ := pack_tags hpos hbin (palette (q^6500) (q^100))
  rw [Finset.filter_eq_self.mpr htag] at hp hc
  refine ⟨render ss, F, hp.extra, hp.rowsOK hJ hd, by rw [unit_render]; exact hp.cover, ?_⟩
  have hn : ss.length + F.card ≤ D.card + 2*(palette (q^6500) (q^100)).card := by
    apply Nat.le_of_mul_le_mul_right (c := q^6500) _ hpos
    rw [Nat.add_mul D.card]
    exact hc.trans (Nat.add_le_add_right (edge_bound hJ hd) _)
  simpa only [render, List.length_map] using hn.trans (Nat.add_le_add_left (tag_budget hq₁) _)

end EG
