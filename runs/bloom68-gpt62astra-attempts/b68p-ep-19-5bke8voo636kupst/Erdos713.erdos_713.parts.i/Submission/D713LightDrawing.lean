import Submission.D713LightGuard
import Submission.D713LightWire
import Submission.D713LightLayout

/-! Open each transition on the long walks into its representative square.
The full edge label is the link box. No label or line token is used as a
state: the right spine has both state roles as actual book neighbors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open SimpleGraph Finset Function Heavy Route
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Deck G} {θ : ℝ} {K t : ℕ}
variable (R : RealBeds D θ K t) (Q : Template R.toBeds (token D θ)) (P : wireType R Q)

def drawing : Drawing D θ := by
  let lines (j : Fin 8) := token D θ (Q.y j)
  let sq (j : Gadget.Link len) := rep D (Wire.adj P j)
  let root : Gadget.BookID len → V := Sum.elim Q.y (fun j ↦ sq j B)
  let box : Gadget.BookID len → Finset V := Sum.elim lines (fun j ↦ label D θ (Wire.edge P j))
  have sqB (j) : sq j ∈ D.books := (rep_spec D (Wire.adj P j)).1
  have box_eq j : box (.inr j) = insert (sq j U) (token D θ (sq j B)) := label_eq D (Wire.adj P j)
  have across y j : Disjoint (lines y) (label D θ (Wire.edge P j)) := by
    apply Finset.disjoint_left.mpr; intro z hz hz'
    exact Wire.mark_off P j hz' (fixed_line _ lines y hz)
  have sep : ∀ r s, r ≠ s → Disjoint (box r) (box s) := by
    rintro (y|j) (v|k) ne
    · exact Q.sep _ _ fun e ↦ ne (congrArg Sum.inl e)
    · exact across _ _
    · exact (across _ _).symm
    · exact Wire.mark_sep P fun e ↦ ne (congrArg Sum.inr e)
  refine ⟨⟨Wire.state P,Wire.state_inj P (fixed_point Q.x lines)⟩,root,fun j ↦ sq j U,box,?_,?_,?_,?_,?_,?_,sep,?_,?_⟩
  · rintro ⟨i,_|⟨y,k⟩⟩
    · exact Or.inr (xRole R Q i)
    · let j : Gadget.Link len := (⟨i,y⟩,k)
      change HasRole D A (Wire.post P j) ∨ HasRole D V₁ (Wire.post P j)
      rcases ends D (Wire.adj P j) with h|h
      · exact Or.inr ⟨_,sqB j,h.2⟩
      · exact Or.inl ⟨_,sqB j,h.1⟩
  · rintro (y|j); exact yRole R Q y; exact ⟨_,sqB j,rfl⟩
  · exact fun j ↦ ⟨_,sqB j,rfl⟩
  · rintro (y|j); exact mem_insert_self ..; rw [box_eq]; exact mem_insert_of_mem (mem_insert_self ..)
  · intro j; rw [box_eq]; exact mem_insert_self ..
  · rintro (y|j)
    · exact fun z hz ↦ mem_insert_of_mem hz
    · rw [box_eq]; exact fun z hz ↦ mem_insert_of_mem (mem_insert_of_mem hz)
  · intro j v hv
    change G.Adj (Wire.state P (Wire.index j.1 j.2.castSucc)) v ∧ G.Adj (Wire.state P (Wire.index j.1 j.2.succ)) v
    rw [Wire.state_at,Wire.state_at]; rcases mem_insert.mp hv with rfl|hv
    · exact square D (Wire.adj P j) (Or.inl (rfl : B=B))
    · obtain rfl := mem_singleton.mp hv; exact square D (Wire.adj P j) (Or.inr (rfl : U=U))
  · intro f; change G.Adj (Wire.state P (Wire.index f (Fin.last len))) (Q.y f.2.val)
    rw [Wire.end_state]; exact (R.thin _ _ (mem_filter.mp (Q.hit f.1 f.2.val)).2.2).1
end
end D713.Pack.Light
