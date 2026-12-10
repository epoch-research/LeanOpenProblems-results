import Submission.Proof.MinorExtractWitness
import Submission.Proof.MixedMinorHeight
import Submission.Proof.FollowForce

/-! # From the numbered unit minor to a rectangle of the requested side
The finite lists are images of the selected pins. On transposing, swap the
cell arguments and invert the turn at **that site**. Reciprocal heights are
equal for the unnormalized whole-curve height. -/
namespace MinorExtract
open MixedMinor Audit104.FollowLocal Audit104.FollowForce Audit104.Height Finset
open scoped Classical
noncomputable section
universe u v
variable {I E F : Type*} [Field F] {row col : E → I} {G : Finset E}

def pairPt (p : Point F) : Pt F := (p.x,p.y)
def baseRow : Index 96 := ⟨0,by decide⟩

/-- A convenient specialization of the absolute comparison at one fixed size
and corner. This lemma's witness is chosen **before** fields and densities. -/
def FixedPrice (k F : Type*) [Field k] [Field F] [Algebra k F] (K : ℕ) :=
  ∀ (P : Index 96 → Pt F) (A : Fin 4 → Pt F) (T : Index 96 → Fin 4 → F), Good P A T →
    univ.sup (fun ef : (Index 96 ⊕ Fin 4) × (Index 96 ⊕ Fin 4) => height k (distSq (pin P A ef.1) (pin P A ef.2))) ≤
      K * univ.sup (fun ij : Index 96 × Fin 4 => height k (rectangle T baseRow 0 ij.1 ij.2))

theorem absolute_price : ∃ K : ℕ, 0 < K ∧ ∀ (k : Type v) (F : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F], FixedPrice k F K := by
  obtain ⟨C,hC⟩ := mixed_height.{u,v}
  refine ⟨C+1,Nat.succ_pos _,?_⟩; intro k F _ _ _ _ _ _ _ _ P A T hg
  exact (hC k F _ le_rfl P A T hg baseRow 0).trans (Nat.mul_le_mul_right _ (Nat.le_succ C))

def numbering {J : Type*} [Fintype J] (f : J → I) (inj : Function.Injective f) : J ≃ ↑(univ.image f) :=
  Equiv.ofBijective (fun i => (⟨f i,mem_image_of_mem _ (mem_univ _)⟩ : univ.image f))
    ⟨fun _ _ eq => inj (congrArg Subtype.val eq),fun j => by
      obtain ⟨i,_,h⟩ := mem_image.mp j.property; exact ⟨i,Subtype.ext h⟩⟩

private theorem cover_dist {J : Type*} [Fintype J] (B : Block row col G) (k : Type*) [Field k] [Algebra k F]
    (p : I → Point F) (f : J → Pt F) (cov : ∀ x ∈ B.rows ∪ B.cols, ∃ i, f i = pairPt (p x)) :
    B.maxDist k p ≤ univ.sup (fun ij : J × J => height k (distSq (f ij.1) (f ij.2))) := by
  unfold Block.maxDist; apply Finset.sup_le; rintro ⟨x,y⟩ h
  obtain ⟨i,hi⟩ := cov x (mem_product.mp h).1; obtain ⟨j,hj⟩ := cov y (mem_product.mp h).2
  calc height k (chord (p x) (p y)) = height k (distSq (f i) (f j)) := by rw [hi,hj]; rfl
       _ ≤ _ := le_sup (s := univ) (b := (i,j)) (f := fun ij : J × J => height k (distSq (f ij.1) (f ij.2))) (mem_univ _)

private theorem le_corner (B : Block row col G) (k : Type*) [Field k] [Algebra k F] (z : E → F) (i : B.rows) (j : B.cols) :
    height k (B.cross z i B.i₀ j B.j₀) ≤ univ.sup (fun ij : B.rows × B.cols => height k (B.cross z ij.1 B.i₀ ij.2 B.j₀)) :=
  le_sup (s := univ) (b := (i,j)) (f := fun ij : B.rows × B.cols => height k (B.cross z ij.1 B.i₀ ij.2 B.j₀)) (mem_univ _)

namespace Cells
variable (c : Cells row col G)

def block : Block row col G where
  rows := univ.image c.r
  cols := univ.image c.a
  i₀ := numbering c.r c.rows_inj baseRow
  j₀ := numbering c.a c.cols_inj 0
  cell i j := c.e ((numbering c.r c.rows_inj).symm i) ((numbering c.a c.cols_inj).symm j)
  mem _ _ := c.mem ..
  row_eq i _ := (c.re ..).trans (congrArg Subtype.val ((numbering c.r c.rows_inj).apply_symm_apply i))
  col_eq _ j := (c.ce ..).trans (congrArg Subtype.val ((numbering c.a c.cols_inj).apply_symm_apply j))

theorem block_sizes : c.block.rows.card = 4753 ∧ c.block.cols.card = 4 := by
  change (univ.image c.r).card = 4753 ∧ (univ.image c.a).card = 4
  rw [card_image_of_injective _ c.rows_inj,card_image_of_injective _ c.cols_inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  decide

theorem numbered_cell (i : Index 96) (j : Fin 4) :
    c.block.cell (numbering c.r c.rows_inj i) (numbering c.a c.cols_inj j) = c.e i j := by simp [block]

/-- On this very block, all distances in the union (including same-role
pairs) are priced by its actual turns, already relative to one corner. -/
theorem height_corner {k : Type*} [Field k] [Algebra k F] {K : ℕ} (price : FixedPrice k F K)
    (p : I → Point F) (s : E → Point F)
    (hg : Good (pairPt ∘ p ∘ c.r) (pairPt ∘ p ∘ c.a) (c.turn (pairPt ∘ p) (pairPt ∘ s))) :
    c.block.maxDist k p ≤ K * univ.sup (fun ij : c.block.rows × c.block.cols => height k
      (c.block.cross (sideRatio row col p s) ij.1 c.block.i₀ ij.2 c.block.j₀)) := by
  let P := pairPt ∘ p ∘ c.r; let A := pairPt ∘ p ∘ c.a; let T := c.turn (pairPt ∘ p) (pairPt ∘ s)
  have hd := cover_dist c.block k p (pin P A) (by
    intro x hx; rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,ei⟩ := mem_image.mp h; exact ⟨.inl i,by rw [← ei]; rfl⟩
    · obtain ⟨j,_,ej⟩ := mem_image.mp h; exact ⟨.inr j,by rw [← ej]; rfl⟩)
  apply hd.trans ((price P A T hg).trans (Nat.mul_le_mul_left _ ?_))
  apply Finset.sup_le; rintro ⟨i,j⟩ _; let u := numbering c.r c.rows_inj; let v := numbering c.a c.cols_inj
  have eqT (a b) : sideRatio row col p s (c.e a b) = T a b := by simp only [sideRatio,c.re,c.ce]; rfl
  have eq : c.block.cross (sideRatio row col p s) (u i) c.block.i₀ (v j) c.block.j₀ = rectangle T baseRow 0 i j := by
    change crossRatio _ _ _ _ = _
    change crossRatio (sideRatio row col p s (c.block.cell (u i) (v j))) (sideRatio row col p s (c.block.cell (u baseRow) (v 0)))
      (sideRatio row col p s (c.block.cell (u i) (v 0))) (sideRatio row col p s (c.block.cell (u baseRow) (v j))) = _
    simp only [u,v,numbered_cell,eqT]; rfl
  exact (congrArg (height k) eq.symm).le.trans (le_corner c.block k _ (u i) (v j))

end Cells

/-- Geometrically transpose the extracted block, retaining the original site
keys and both slot equalities. -/
def transpose (B : Block col row G) : Block row col G where
  rows := B.cols; cols := B.rows; i₀ := B.j₀; j₀ := B.i₀
  cell i j := B.cell j i
  mem i j := B.mem j i
  row_eq i j := B.col_eq j i
  col_eq i j := B.row_eq j i

theorem transpose_dist (B : Block col row G) (k : Type*) [Field k] [Algebra k F] (p : I → Point F) :
    (transpose B).maxDist k p = B.maxDist k p := by simp only [Block.maxDist,transpose,union_comm B.cols B.rows]

theorem transpose_cross (B : Block col row G) (p : I → Point F) (s : E → Point F)
    (i t : B.rows) (j u : B.cols) :
    (transpose B).cross (sideRatio row col p s) j u i t = (B.cross (sideRatio col row p s) i t j u)⁻¹ := by
  have rev (e : E) : sideRatio row col p s e = (sideRatio col row p s e)⁻¹ := by simp [sideRatio]
  simp only [Block.cross,transpose,crossRatio,rev,← mul_inv,inv_div,div_inv_eq_mul]; ring

variable {k : Type*} [Field k] [Algebra k F] [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]

theorem transpose_corner (B : Block col row G) (p : I → Point F) (s : E → Point F) :
    univ.sup (fun ij : B.rows × B.cols => height k (B.cross (sideRatio col row p s) ij.1 B.i₀ ij.2 B.j₀)) ≤
    univ.sup (fun ij : (transpose B).rows × (transpose B).cols => height k
      ((transpose B).cross (sideRatio row col p s) ij.1 (transpose B).i₀ ij.2 (transpose B).j₀)) := by
  apply Finset.sup_le; rintro ⟨i,j⟩ _
  have h := le_sup (s := univ) (b := (j,i)) (f := fun ij : (transpose B).rows × (transpose B).cols => height k
    ((transpose B).cross (sideRatio row col p s) ij.1 (transpose B).i₀ ij.2 (transpose B).j₀)) (mem_univ _)
  change height k ((transpose B).cross _ j B.j₀ i B.i₀) ≤ _ at h; rwa [transpose_cross,height_inv] at h

end
end MinorExtract
