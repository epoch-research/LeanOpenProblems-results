import Submission.Proof.RectangleIncidenceVisits
import Submission.Proof.RectangleIncidenceKST
import Submission.Proof.RectangleIncidenceCaps

/-! # Incidences on an arbitrary pair of scalar squares
At the cubical scale `n ≤ m³`, use `m²` ordered blocks of capacity `m` on
the scalar column list. The actual common-output graph has `O_format(m⁸)`
edges, including diagonals and exceptional columns. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Finset Set
open scoped Classical

def incidencePrice (v A d : ℕ) := exceptionalPrice v A d * fiberPrice v A d ^ 2 +
  (5*visitPrice v A d*partnerPrice v A d + codegreePrice v A d)

theorem Presentation.grid_incidence {k v : Type} [Field k] [Algebra k ℝ] [Countable k] [Fintype v] {S : ℝ → ℝ → ℝ → Prop}
    (P : Presentation k v S) (hp : FinitePairs S) (hr : RankFour k S) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d)
    {m : ℕ} (hm : 0 < m) (X Y : Finset ℝ) (hx : X.card ≤ m^3) (hy : Y.card ≤ m^3) :
    (incidences (X ×ˢ X) (Y ×ˢ Y) (Edge S)).card ≤ incidencePrice (Fintype.card v) P.tests.card d * m^8 := by
  classical
  let v' := Fintype.card v; let A := P.tests.card; let K := codegreePrice v' A d
  let L := partnerPrice v' A d; let F := fiberPrice v' A d; let W := visitPrice v' A d; let H := exceptionalPrice v' A d
  let R := X ×ˢ X; let U := Y ×ˢ Y
  let Ex := U.filter fun q ↦ q ∈ exceptional S K L; let G := U.filter fun q ↦ q ∉ exceptional S K L
  let I := fun Q ↦ incidences R Q (Edge S)
  have cover : I U ⊆ I Ex ∪ I G := by
    rintro e he; obtain ⟨he,ok⟩ := mem_filter.mp he; obtain ⟨he,hq⟩ := mem_product.mp he
    by_cases h : e.2 ∈ exceptional S K L
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_filter.mpr ⟨hq,h⟩⟩,ok⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_filter.mpr ⟨hq,h⟩⟩,ok⟩)
  have ex : Ex.card ≤ H*m^3 := P.exceptional_columns hp hr d hd hy hy
  have small : (I Ex).card ≤ H*F^2*m^8 := by
    have h := bucket_bound (s := I Ex) (t := Ex) Prod.snd (fun e h ↦ (mem_product.mp (mem_filter.mp h).1).2) (N := X.card*F^2) (by
      intro q _; apply le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) ((P.caps hp d hd).column X q)
      · intro e h; obtain ⟨h,he⟩ := mem_filter.mp h; obtain ⟨h,ok⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(mem_product.mp h).1,he ▸ ok⟩
      · intro e he f hf h'; exact Prod.ext h' ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
    calc _ ≤ Ex.card*(X.card*F^2) := h
         _ ≤ H*m^3*(m^3*F^2) := Nat.mul_le_mul ex (Nat.mul_le_mul_right _ hx)
         _ = H*F^2*m^6 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide))
  let B := orderedBlocks Y (m^2) m hm (by simpa only [← pow_succ] using hy)
  have hg : G ⊆ U := filter_subset ..
  have hv (p : Pair) : ((G.filter (Edge S p)).image B.box).card ≤ W*(4*m^2+1) :=
    P.visits hp d hd B p _ ((filter_subset ..).trans hg) fun _ h ↦ (mem_filter.mp h).2
  have main := blocked_incidence R G (Edge S) (fun q r ↦ r ∈ partners S K q) B.box (L := L) (K := K) (V := W*(4*m^2+1)) (M := m^2)
    (fun q hq ↦ sample_bound id (t := partners S K q) (fun _ h ↦ (mem_filter.mp h).2) Function.injective_id.injOn (le_of_not_gt (mem_filter.mp hq).2))
    (fun q _ r _ h ↦ sample_bound id (t := joint S q r) (fun _ h ↦ joint_iff.mpr (mem_filter.mp h).2) Function.injective_id.injOn (le_of_not_gt h))
    (fun p _ ↦ hv p) (B.box_cap hg)
  have psize : R.card ≤ m^6 := (card_product ..).le.trans ((Nat.mul_le_mul hx hx).trans (by rw [← pow_add]))
  have qsize : G.card ≤ m^6 := (Finset.card_le_card hg).trans ((card_product ..).le.trans ((Nat.mul_le_mul hy hy).trans (by rw [← pow_add])))
  have cut : 4*m^2+1 ≤ 5*m^2 := by have := Nat.pow_pos (n := 2) hm; omega
  have hmain : (I G).card ≤ (5*W*L+K)*m^8 := calc
    _ ≤ R.card*(W*(4*m^2+1)*L)+G.card*(m^2*K) := main
    _ ≤ m^6*(W*(5*m^2)*L)+m^6*(m^2*K) := Nat.add_le_add (Nat.mul_le_mul psize (Nat.mul_le_mul_right L (Nat.mul_le_mul_left W cut))) (Nat.mul_le_mul_right _ qsize)
    _ = _ := by ring
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans ((Nat.add_le_add small hmain).trans (by rw [← add_mul]; exact le_rfl)))

end
end Audit104.RectangleIncidence
