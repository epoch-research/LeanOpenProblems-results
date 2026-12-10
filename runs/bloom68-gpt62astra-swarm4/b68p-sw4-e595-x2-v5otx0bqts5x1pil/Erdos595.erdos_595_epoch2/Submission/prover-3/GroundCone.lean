import Submission.LocalEnrich
import Submission.ShiftSource

/-! A well-ordered ground graph whose every set-valued edge coloring has a
unicolored cone over a triangle-free, noncountably-vertex-colorable rim. -/
namespace Erdos595.Solution
open SimpleGraph Cardinal Set
universe u

private abbrev Hue := ULift.{u} (Set ℕ × Bool)

private structure Labels (C : Type u) where
  S : Set C

private def labelEquiv (C : Type u) : Labels C ≃ Set C := ⟨Labels.S, Labels.mk, fun _ => rfl, fun _ => rfl⟩

/-- Supply the auxiliary coarse graph, using a large index set of layers. -/
theorem groundCone : ∃ (X : Type u) (_ : LinearOrder X) (_ : WellFoundedLT X)
    (G : SimpleGraph X), ConeProperty G := by
  classical
  obtain ⟨U,R,htf,hchi,hsource⟩ := shiftSource.{u}
  obtain ⟨u,v,huv,_⟩ := hchi (fun _ => 0)
  let I := Labels Hue.{u}
  obtain ⟨iOrd, iWF⟩ := exists_wellFoundedLT I
  let stk : EStack.Stack R I Hue.{u} := EStack.buildStack (fun D => hsource D Hue.{u})
  let E := EStack.make stk ⟨u,v,huv⟩
  obtain ⟨xo,xwf⟩ := exists_wellFoundedLT E.X
  refine ⟨E.X,xo,xwf,E.G,?_⟩
  intro d
  let c (x y : E.X) : Hue.{u} := ⟨d x y, decide (x < y)⟩
  obtain ⟨p,r,m,hp,hr,hadj,hcol⟩ := E.comb c
  obtain ⟨M,hM⟩ := Cardinal.exists_infinite_fiber' m (show #(Hue.{u}) < #I by
    rw [Cardinal.mk_congr (labelEquiv Hue.{u}), Cardinal.mk_set]; exact Cardinal.cantor _)
  let B := m ⁻¹' ({M} : Set Hue.{u})
  have infB : Infinite B := hM
  have hiM (b : B) : m b.val = M := b.property
  have sign : M.down.2 = true := by
    by_contra hn
    have back {i j : B} (hij : i < j) : p j.val < p i.val := by
      let h := hp i.val j.val hij
      have ne := h.2.1.ne
      have hcs : c (p i.val) (p j.val) = M := h.2.2.trans (hiM i)
      have hh := congrArg (fun q : Hue.{u} => q.down.2) hcs
      change decide (p i.val < p j.val) = M.down.2 at hh
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hn (hh ▸ decide_eq_true h))) ne.symm
    letI wrev : WellFoundedGT B := ⟨Subrelation.wf (fun {x y} (h : x > y) => back h)
      (InvImage.wf (fun b : B => p b.val) wellFounded_lt)⟩
    exact (@Infinite.not_finite B infB) (Finite.of_wellFoundedLT_wellFoundedGT B)
  have hit {x y : E.X} (h : c x y = M) : x < y ∧ d x y = M.down.1 := by
    have hs : decide (x < y) = M.down.2 := congrArg (fun q : Hue.{u} => q.down.2) h
    exact ⟨of_decide_eq_true (hs.trans sign), congrArg (fun q : Hue.{u} => q.down.1) h⟩
  obtain ⟨i,j,hij⟩ := exists_pair_lt B
  let a := p i.val
  let g := r j.val
  refine ⟨a,M.down.1,Set.range g,?_,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    have h := hr i.val j.val hij z
    have t := hit (h.2.2.trans (hiM i))
    exact ⟨t.1,h.2.1,t.2⟩
  · rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ hzw azw
    have ar := (hadj j.val z w).mp azw
    rcases @lt_trichotomy E.X E.lex (g z) (g w) with ha|ha|ha
    · exact (hit ((hcol j.val z w ar ha).trans (hiM j))).2
    · exact (azw.ne ha).elim
    · exact ((hit ((hcol j.val w z ar.symm ha).trans (hiM j))).1.not_gt hzw).elim
  · intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
    obtain ⟨x',hx'⟩ := x.property
    obtain ⟨y',hy'⟩ := y.property
    obtain ⟨z',hz'⟩ := z.property
    change E.G.Adj x.val y.val at hxy
    change E.G.Adj x.val z.val at hxz
    change E.G.Adj y.val z.val at hyz
    rw [← hx',← hy'] at hxy
    rw [← hx',← hz'] at hxz
    rw [← hy',← hz'] at hyz
    exact htf _ (is3Clique_triple_iff.mpr ⟨(hadj j.val x' y').mp hxy,
      (hadj j.val x' z').mp hxz,(hadj j.val y' z').mp hyz⟩)
  · intro f
    obtain ⟨x,y,axy,hf⟩ := hchi (fun v => f ⟨g v,Set.mem_range_self v⟩)
    exact ⟨⟨g x,Set.mem_range_self x⟩,⟨g y,Set.mem_range_self y⟩,(hadj j.val x y).2 axy,hf⟩

end Erdos595.Solution
