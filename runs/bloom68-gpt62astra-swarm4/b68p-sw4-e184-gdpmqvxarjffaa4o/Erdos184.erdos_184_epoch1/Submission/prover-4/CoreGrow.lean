import Submission.SelectDefs
import Submission.CoreCut

/-! # Growing a cut-dense core by adjoining its heavy outsiders -/

namespace EG184

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {C X : Finset V} {t : ℕ}

/-- Sum the heavy-vertex threshold over any family of heavy rows. -/
private theorem heavy_rows (hX : X ⊆ heavySet G C t) :
    X.card * Fintype.card V ≤ t^82 * cross G X C := by
  classical
  calc
    _ = ∑ _ ∈ X, Fintype.card V := by simp
    _ ≤ ∑ u ∈ X, t^82 * (C.filter (G.Adj u)).card :=
      Finset.sum_le_sum fun _ hu => (Finset.mem_filter.mp (hX hu)).2
    _ = _ := by rw [cross_eq_sum, Finset.mul_sum]

/-- The total number of edges from nonheavy outsiders is small at the scale of the core. -/
theorem light_edges (ht : 2 ≤ t) (hsize : Fintype.card V ≤ t * C.card) :
    t^80 * cross G (Cᶜ \ heavySet G C t) C ≤ C.card^2 := by
  classical
  let U := Cᶜ \ heavySet G C t
  have row (u : V) (hu : u ∈ U) : t^82 * (C.filter (G.Adj u)).card ≤ Fintype.card V := by
    obtain ⟨huC, huH⟩ := Finset.mem_sdiff.mp hu
    exact (lt_of_not_ge (fun h => huH (Finset.mem_filter.mpr ⟨huC, h⟩))).le
  have hsum : t^82 * cross G U C ≤ (Fintype.card V)^2 := calc
    _ = ∑ u ∈ U, t^82 * (C.filter (G.Adj u)).card := by rw [cross_eq_sum, Finset.mul_sum]
    _ ≤ ∑ _ ∈ U, Fintype.card V := Finset.sum_le_sum row
    _ = U.card * Fintype.card V := by simp
    _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_right _ U.card_le_univ
    _ = _ := (pow_two _).symm
  change t^80 * cross G U C ≤ C.card^2
  apply Nat.le_of_mul_le_mul_left (c := t^2) _ (Nat.pow_pos (by omega : 0 < t))
  calc
    _ = t^82 * cross G U C := by rw [← Nat.mul_assoc, ← pow_add]
    _ ≤ (Fintype.card V)^2 := hsum
    _ ≤ (t * C.card)^2 := Nat.pow_le_pow_left hsize _
    _ = _ := mul_pow _ _ _

/-- Orient a cut so its first shore contains at most half the old core. Its old
vertices are paid for by the old cut. For its heavy vertices, sum all their edges
into the core: those not crossing the cut land in that same small old shore. -/
private theorem grown_cut (hc : DenseOn G C t) (hsize : Fintype.card V ≤ t * C.card)
    (S U : Finset V) (hSU : Disjoint S U) (hpart : S ∪ U = C ∪ heavySet G C t)
    (hle : (C ∩ S).card ≤ (C ∩ U).card) :
    S.card * U.card ≤ (2*t^2 + t^82*(2*t^2 + 1)) * cross G S U := by
  let n := Fintype.card V
  let e := cross G S U
  let A := C ∩ S
  let B := C ∩ U
  let X := heavySet G C t ∩ S
  have hAB : A ∪ B = C := by
    change C ∩ S ∪ C ∩ U = C
    rw [← Finset.inter_union_distrib_left, hpart]
    exact inf_sup_self
  have hd : Disjoint A B := hSU.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcut : A.card * B.card ≤ t * e := by
    have hB : C \ A = B := by rw [← hAB, Finset.union_sdiff_cancel_left hd]
    have h := hc A Finset.inter_subset_left
    rw [hB] at h
    exact h.trans <| Nat.mul_le_mul_left _ <| cross_mono G
      (show A ⊆ S from Finset.inter_subset_right) (show B ⊆ U from Finset.inter_subset_right)
  have hnB : n ≤ 2*t*B.card := calc
    n ≤ t * C.card := hsize
    _ = t * (A.card + B.card) := by rw [← hAB, Finset.card_union_of_disjoint hd]
    _ ≤ t * (B.card + B.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hle _)
    _ = _ := by ring
  have old : A.card*n ≤ 2*t^2*e := calc
    _ ≤ A.card * (2*t*B.card) := Nat.mul_le_mul_left _ hnB
    _ = (2*t) * (A.card * B.card) := by ring
    _ ≤ (2*t) * (t*e) := Nat.mul_le_mul_left _ hcut
    _ = _ := by ring
  have edges : cross G X C ≤ (2*t^2 + 1)*e := calc
    _ = cross G X A + cross G X B := (congrArg (cross G X) hAB.symm).trans (cross_union_right G X hd)
    _ ≤ X.card*A.card + e := Nat.add_le_add (cross_le_card_mul G X A) (cross_mono G
      (show X ⊆ S from Finset.inter_subset_right) (show B ⊆ U from Finset.inter_subset_right))
    _ ≤ n*A.card + e := Nat.add_le_add_right (Nat.mul_le_mul_right _ X.card_le_univ) _
    _ ≤ 2*t^2*e + e := Nat.add_le_add_right ((Nat.mul_comm n A.card) ▸ old) _
    _ = _ := by ring
  have newRows : X.card*n ≤ t^82*((2*t^2 + 1)*e) :=
    (heavy_rows (show X ⊆ heavySet G C t from Finset.inter_subset_left)).trans
      (Nat.mul_le_mul_left _ edges)
  have hAX : A ∪ X = S := by
    change C ∩ S ∪ heavySet G C t ∩ S = S
    rw [← Finset.union_inter_distrib_right, ← hpart, Finset.union_inter_cancel_left]
  have hS : S.card ≤ A.card + X.card := hAX ▸ Finset.card_union_le A X
  change S.card * U.card ≤ (2*t^2 + t^82*(2*t^2 + 1)) * e
  calc
    _ ≤ S.card*n := Nat.mul_le_mul_left _ U.card_le_univ
    _ ≤ (A.card + X.card)*n := Nat.mul_le_mul_right _ hS
    _ = A.card*n + X.card*n := Nat.add_mul ..
    _ ≤ 2*t^2*e + t^82*((2*t^2 + 1)*e) := Nat.add_le_add old newRows
    _ = _ := by ring

/-- Adjoining every heavy outsider preserves cut density with parameter `t^200`. -/
theorem grow_core (ht : 2 ≤ t) (hc : DenseOn G C t) (hsize : Fintype.card V ≤ t * C.card) :
    DenseOn G (C ∪ heavySet G C t) (t^200) := by
  have ht1 : 1 ≤ t := by omega
  have hscale : 2*t^2 + t^82*(2*t^2 + 1) ≤ t^200 := calc
    _ ≤ 5*(t^82*t^2) := by
      nlinarith only [Nat.le_mul_of_pos_left (t^2) (Nat.one_le_pow 82 t ht1),
        Nat.le_mul_of_pos_right (t^82) (Nat.one_le_pow 2 t ht1)]
    _ ≤ t^3*(t^82*t^2) := Nat.mul_le_mul_right _
      ((by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left ht 3))
    _ = t^87 := by ring
    _ ≤ t^200 := Nat.pow_le_pow_right ht1 (by decide)
  intro S hS
  let U := (C ∪ heavySet G C t) \ S
  have hpart : S ∪ U = C ∪ heavySet G C t := Finset.union_sdiff_of_subset hS
  have hd : Disjoint S U := Finset.disjoint_sdiff
  apply le_trans _ (Nat.mul_le_mul_right (cross G S U) hscale)
  rcases le_total (C ∩ S).card (C ∩ U).card with hle | hle
  · exact grown_cut hc hsize S U hd hpart hle
  · have h := grown_cut hc hsize U S hd.symm ((Finset.union_comm U S).trans hpart) hle
    rwa [Nat.mul_comm U.card S.card, cross_comm G U S] at h

end EG184
