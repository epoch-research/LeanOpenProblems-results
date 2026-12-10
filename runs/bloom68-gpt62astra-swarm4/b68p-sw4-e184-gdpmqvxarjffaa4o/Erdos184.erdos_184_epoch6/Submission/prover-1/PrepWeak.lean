import Submission.PrepCore
import Submission.WeakGroups
import Submission.WeakPieces

/-! # Preprocessing edges with distinct endpoint labels

Keep the long cycles from `weak_pieces`. Group its short demands with `weak_groups`,
and append the pieces paid for by grouping to the long cycles.
-/

namespace EG184
open SimpleGraph

variable {V J : Type*} {G : SimpleGraph V}

/-- Budgets for the total number of short demands, the batch-count quotient,
and the number of color/label classes. -/
private theorem weak_estimates (k n r : ℕ) (hr : 10000 ≤ r) (hnhi : n ≤ 2*r^1000)
    (hk : k ≤ r^4) :
    4*k*n ≤ r^1006 ∧ 4*k ≤ r^240 ∧ ((r^170+1)*r^410+1)*k^2 ≤ r^590 := by
  have hrpos : 0 < r := by omega
  have twice (i : ℕ) : 2*r^i ≤ r^(i+1) :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ r)).trans_eq (pow_succ' r i).symm
  have bump (i : ℕ) : r^i+1 ≤ r^(i+1) := calc
    r^i+1 ≤ r^i + r^i := Nat.add_le_add_left (Nat.pow_pos hrpos) _
    _ = 2*r^i := (two_mul _).symm
    _ ≤ _ := twice i
  have hcoef : 4*k ≤ r^5 :=
    (Nat.mul_le_mul (by omega : 4 ≤ r) hk).trans_eq (pow_succ' r 4).symm
  have hforbid : (r^170+1)*r^410 ≤ r^581 := calc
    _ ≤ r^171*r^410 := Nat.mul_le_mul_right _ (bump 170)
    _ = _ := by rw [← pow_add]
  have hcolors : (r^170+1)*r^410+1 ≤ r^582 := by
    simpa only [Nat.reduceAdd] using (Nat.add_le_add_right hforbid 1).trans (bump 581)
  have hpairs : k^2 ≤ r^8 := (Nat.pow_le_pow_left hk 2).trans_eq (pow_mul r 4 2).symm
  have hn : n ≤ r^1001 := by simpa only [Nat.reduceAdd] using hnhi.trans (twice 1000)
  refine ⟨?_, hcoef.trans (Nat.pow_le_pow_right hrpos (by decide : 5 ≤ 240)), ?_⟩
  · simpa only [← pow_add, Nat.reduceAdd] using Nat.mul_le_mul hcoef hn
  · simpa only [← pow_add, Nat.reduceAdd] using Nat.mul_le_mul hcolors hpairs

open scoped Classical in
/-- Prepare all edges of a bounded-incidence set whose endpoint labels differ. -/
theorem prep_weak [Fintype V] [DecidableEq V] [Fintype J] (oracle : BipOracle G)
    (lab : V → J) (S : Finset (Sym2 V)) (r : ℕ) (hr : 10000 ≤ r)
    (hnlo : r^1000 ≤ Fintype.card V) (hnhi : Fintype.card V ≤ 2*r^1000)
    (hk : Fintype.card J ≤ r^4) (hS : ∀ u v, s(u,v) ∈ S → G.Adj u v ∧ lab u ≠ lab v)
    (hcard : S.card ≤ r^1140) (hinc : ∀ v, (S.filter (fun e => v ∈ e)).card ≤ r^410) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)), PrepPack lab S D L ∧
      D.length ≤ 2*Fintype.card V ∧ L.length ≤ 2*Fintype.card V ∧ D.flatten.length ≤ r^1006 ∧
      (∀ b ∈ D, b.length ≤ 2*r^240) ∧ ∀ v, portLoad D.flatten v ≤ r^410 := by
  have hrpos : 0 < r := by omega
  have mono {i j : ℕ} (h : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right hrpos h
  have hd : 2 ≤ r^170 := calc
    2 ≤ r := by omega
    _ = r^1 := (pow_one _).symm
    _ ≤ _ := mono (by decide)
  obtain ⟨P, Llong, hp, hlongPack, hsep, hcov, hlongCost, hlenP, hshort, hload, _⟩ :=
    weak_pieces oracle lab S (r^170) (r^410) hd hS hinc
  obtain ⟨D, Lsingles, hpackD, hdisD, hcycD, hcap, hsinglePack, hsepD, hcovD, hflat,
      hports, hlenD, hsingleCost, _⟩ :=
    weak_groups lab P (r^170) (r^410) (r^240) hp hshort hload (Nat.pow_pos hrpos)

  -- The grouping partitions just `demandCover P`, so both outputs avoid the long cycles.
  rw [← hcovD, Finset.disjoint_union_left] at hsep
  have hpack : PrepPack lab S D (Llong ++ Lsingles) := by
    refine ⟨hpackD, hdisD, hcycD, isPack_append.mpr ⟨hlongPack, hsinglePack, hsep.1.symm⟩, ?_, ?_⟩
    · simpa only [covered_append, Finset.disjoint_union_left] using And.intro hsep.2.symm hsepD
    · rw [← hcov, ← hcovD, covered_append]
      ext e
      simp only [Finset.mem_union]
      tauto

  obtain ⟨hmax, hcoef, hK⟩ := weak_estimates _ _ r hr hnhi hk
  have hquot : P.length / r^240 ≤ Fintype.card V :=
    Nat.div_le_of_le_mul (hlenP.trans (Nat.mul_le_mul_right _ hcoef))
  have hlong : Llong.length ≤ r^970 := by
    apply Nat.le_of_mul_le_mul_right (c := r^170) _ (Nat.pow_pos hrpos)
    simpa only [← pow_add, Nat.reduceAdd] using hlongCost.trans hcard
  have hsingles : Lsingles.length ≤ r^760 := by
    simpa only [← pow_add, Nat.reduceAdd] using hsingleCost.trans (Nat.mul_le_mul_left _ hK)
  refine ⟨D, Llong ++ Lsingles, hpack, ?_, ?_, hflat.trans (hlenP.trans hmax), hcap, hports⟩
  · rw [two_mul]
    exact hlenD.trans (Nat.add_le_add (hK.trans ((mono (by decide)).trans hnlo)) hquot)
  · rw [List.length_append, two_mul]
    exact Nat.add_le_add (hlong.trans ((mono (by decide)).trans hnlo))
      (hsingles.trans ((mono (by decide)).trans hnlo))

end EG184
