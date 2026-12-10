import Submission.Erdos595.FirstDisagreement
import Submission.Erdos595.Graph
import Submission.Erdos595.Rounds

/-!
# A K₄-free graph arrowing the triangle

The inner product of `FirstDisagreement` supplies rows with two properties:
large homogeneous sets of heads for arbitrary readings of tag pairs, and at
most one common head when the root of one row belongs to the other.
`Rounds` repeats these rows and forces a matching of three token colors.
`Graph` uses a second product, with one row at each first disagreement. The
intersection property forbids K₄. Applying the comb lemma to whole tables of
edge colors realizes the matching on all three edges of an actual triangle.
-/
namespace CorrelatedRows595
open Function Set SimpleGraph
universe u
noncomputable section

def Arrows {V : Type u} (G : SimpleGraph V) (C : Type u) : Prop :=
  ∀ c : V → V → C, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
    c x y = c x z ∧ c x z = c y z

/-- Read a whole table of actual edge colors on each branch pair, not just one
color per split. The comb produces the token reading to which `bad` applies. -/
theorem lift_tests {T P J C : Type u} [LinearOrder J] [WellFoundedLT J] [Nonempty C]
    [LinearOrder (Alpha J (T → T → C))] (M : Menu T P) (row : J → P)
    (bad : ∀ f : J → T → C, HasTest M row f) :
    Arrows (graph (A := Alpha J (T → T → C)) M row) C := by
  intro c
  let table (b d : J → Alpha J (T → T → C)) (u v : T) := c (vert b u) (vert d v)
  obtain ⟨b,x,h,sp,step,top,stab⟩ := comb J (T → T → C) table
  obtain ⟨i,j,w,lt,hv,hw,hb,e₁,e₂⟩ := bad (fun i => h i (M.root (row i)))
  let u := M.root (row i)
  let v := M.root (row j)
  refine ⟨vert (x i) u,vert (x j) v,vert b w,Or.inl ⟨i,step i j lt,rfl,hv⟩,
    Or.inl ⟨i,sp i,rfl,hw⟩,Or.inl ⟨j,sp j,rfl,hb⟩,?_,?_⟩
  · exact (congrFun (congrFun (stab i j lt) u) v).trans
      (e₁.trans (congrFun (congrFun (top i) u) w).symm)
  · exact (congrFun (congrFun (top i) u) w).trans
      (e₂.trans (congrFun (congrFun (top j) v) w).symm)

/-- A guarded menu satisfying the strong rooted pencil test suffices. -/
theorem menu_witness {T P C Y : Type u} [Nonempty C] [LinearOrder Y] (M : Menu T P)
    (rich : M.Rich (Set C) Y) (large : ∀ f : Y → C, ¬Injective f) :
    ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧ Arrows G C := by
  classical
  obtain ⟨_,_⟩ := exists_wellFoundedLT P
  obtain ⟨_,_⟩ := exists_wellFoundedLT (Rounds T C)
  let : LinearOrder T := (exists_wellFoundedLT T).choose
  let J := Rounds T C ×ₗ P
  let row (j : J) := (ofLex j).2
  let A := Alpha J (T → T → C)
  let : LinearOrder A := (exists_wellFoundedLT A).choose
  exact ⟨Vertex J A T,graph M row,graph_safe M row,lift_tests M row (all_rounds M rich large)⟩

/-- For every set-sized palette there is a K₄-free graph arrowing a triangle
for that palette. An edge coloring extends to the total reading in `Arrows`. -/
theorem all_palettes (C : Type u) [Nonempty C] :
    ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧ Arrows G C := by
  classical
  obtain ⟨_,_⟩ := exists_wellFoundedLT (Bigger C)
  obtain ⟨T,P,M,hr⟩ := exists_rich_menu (Set C) (Bigger C)
  exact menu_witness M hr bigger

/-- The countable palette, with the literal supremum/triangle-free clauses. -/
theorem countable_case : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  obtain ⟨V,G,free,arrows⟩ := all_palettes (ULift.{u} ℕ)
  have inf : Infinite V := by
    by_contra hn
    obtain ⟨n,⟨f⟩⟩ := finite_iff_exists_equiv_fin.mp (not_infinite_iff_finite.mp hn)
    obtain ⟨x,y,z,xy,_,_,_,eq⟩ := arrows (fun x _ => ULift.up (f x).val)
    exact xy.ne (f.injective (Fin.ext (congrArg ULift.down eq)))
  refine ⟨V,inf,G,free,?_⟩
  rintro ⟨H,hH,heq⟩
  let k (x y : V) := if h : ∃ i, (H i).Adj x y then Nat.find h else 0
  have mem {x y : V} (e : G.Adj x y) : (H (k x y)).Adj x y := by
    rw [heq,iSup_adj] at e
    simpa only [k,dif_pos e] using Nat.find_spec e
  obtain ⟨x,y,z,xy,xz,yz,e₁,e₂⟩ := arrows (fun x y => ULift.up (k x y))
  have hz : k x y = k x z := congrArg ULift.down e₁
  have h' : k x z = k y z := congrArg ULift.down e₂
  apply hH (k x y) {x,y,z}
  exact is3Clique_triple_iff.mpr ⟨mem xy,hz ▸ mem xz,(hz.trans h') ▸ mem yz⟩

end
end CorrelatedRows595
