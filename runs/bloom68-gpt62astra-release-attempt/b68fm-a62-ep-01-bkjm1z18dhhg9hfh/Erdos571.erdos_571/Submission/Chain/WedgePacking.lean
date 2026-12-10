import Submission.Chain.WedgePlacement

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite keys encode the vertex and, only for private vertices, its row.
Thus a frame on a fixed finite key type produces an actual labelled packing,
not just a homomorphism or an unlabelled subgraph. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

abbrev Labels (P : Form) (b : ℕ) := Option (Fin b) × Option P.verts
abbrev arity (P : Form) (b : ℕ) := Fintype.card (Labels P b)

def tag (P : Form) {b : ℕ} (r : Fin b) (x : ℕ) : Fin (arity P b) := (Fintype.equivFin (Labels P b))
  (if x∈P.roots then none else some r, if h : x∈P.verts then some ⟨x,h⟩ else none)

private theorem tag_vertex {P b r r' x y} (h : tag P (b:=b) r x = tag P r' y) (hx : x∈P.verts) (hy : y∈P.verts) : x=y := by
  have he := (Fintype.equivFin (Labels P b)).injective h
  simpa [hx,hy,Subtype.ext_iff] using congrArg Prod.snd he

private theorem tag_row {P b r r' x y} (h : tag P (b:=b) r x = tag P r' y) (hx : x∈P.inner) (hy : y∈P.inner) : r=r' := by
  have he := (Fintype.equivFin (Labels P b)).injective h
  simpa [(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2] using congrArg Prod.fst he

/-- Relative to the shape's global site numbering, this rotation puts `site l`
on the rich pair side, for either amplitude type and either parity of `k`. -/
def orientation (k l : ℕ) (op : Bool) := xor (bit (l*k)) op

@[simp] theorem orientation_first_site (k l : ℕ) (op : Bool) :
    xor (chainSide k (site l)) (orientation k l op) = op := by
  simp only [chainSide_site,orientation,bit]; cases decide ((l*k)%2=1) <;> simp

theorem occurs_of_frame {H op k m l h b} (hk : 2≤k)
    (F : Frame H op (Fin (arity (chain k m l h) b))) : Occurs (chain k m l h) H (orientation k l op) b := by
  let P := chain k m l h
  let v (r : Fin b) := piece k l (tag P r)
  have ids (r : Fin b) {x} (hx : x ∈ P.verts) : ident (v r x) = tag P r x := ident_piece hk _ hx
  refine ⟨fun r x ↦ F.val (v r x), ?_, ?_⟩
  · intro r
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy he
      have eq := congrArg ident (F.val.injective he)
      exact tag_vertex (by simpa only [ids r hx,ids r hy] using eq) hx hy
    · intro x hx
      obtain ⟨hm,ht⟩ := F.typed (v r x)
      rw [show shade (v r x) = _ from shade_piece hk _ hx, Bool.xor_assoc] at ht
      exact ⟨hm,ht⟩
    · exact fun e he ↦ F.near (near_piece hk _ he)
  · intro r s hn
    refine ⟨?_,?_⟩
    · intro x hx
      exact congrArg F.val (shared_piece hk (fun i hi ↦ by simp [tag,hi,P]) hx)
    · intro x hx y hy eq
      have he := congrArg ident (F.val.injective eq)
      exact hn (tag_row (by simpa only [ids r (mem_sdiff.mp hx).1,ids s (mem_sdiff.mp hy).1] using he) hx hy)

end
end SC.Wedge
