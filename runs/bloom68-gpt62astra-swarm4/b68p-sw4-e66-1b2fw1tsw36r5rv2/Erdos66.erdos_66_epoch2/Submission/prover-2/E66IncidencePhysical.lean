import Submission.E66IncidenceDiagram
import Submission.E66IncidenceMonitors
import Submission.E66PhysicalGraph

/-! Scalar native tests and inverted pins for the paths and cycles of the calendar overlay. -/
noncomputable section
namespace E66Incidence
open E66Layout E66PhysicalGraph E66PhysicalGraph.Comparison
open scoped Classical

/-- Numerical inputs on actual native tests; neither incidence, degree, nor a solution
count occurs in these hypotheses. -/
structure NativeBounds (P : SitePlan) (o n : Row) (U : ℕ) : Prop where
  left : ∀ e ∈ (P.layout o.t).links, o.slope P e ≠ 0 ∧ wrappers P e.bits ≤ U
  right : ∀ e ∈ (P.layout n.t).links, n.slope P e ≠ 0 ∧ wrappers P e.bits ≤ U

/-- Literal signed-product test on same-field cycles. The two lists of actual links
are parameterized by common x/y indices. In particular each list has distinct x and y.
The singleton case says the two slopes are nonopposite, NOT that offsets agree. -/
def Products (P : SitePlan) (o n : Row) : Prop := ∀ (w k : ℕ) (x y : Fin k → ℕ) (σ : Equiv.Perm (Fin k)),
  0 < k → σ.IsCycleOn Set.univ → Function.Injective x → Function.Injective y →
  (∀ i, One (P.layout o.t) w (x i) (y i)) → (∀ i, One (P.layout n.t) w (x i) (y (σ.symm i))) →
  (∏ i, n.slope P (atom w (x i) (y (σ.symm i)))) ≠ (-1 : FieldAt P w)^k * ∏ i, o.slope P (atom w (x i) (y i))

/-- Monitors may be any subset of the retired physical y prefix, including BOTH tests
in a compound old unit. No test at or above the new boundary is erased. -/
def Erasable (L M : Layout) (del : Finset Link) := ∀ e ∈ L.links, e ∈ del → e.y < M.half

theorem Early.erasable {L M : Layout} {r : ℕ} (H : Early L M r) (reg : L.Regular) : Erasable L M (firstLinks L r) := by
  intro e he hm; have ht := H e hm
  have hp := (reg.ypos.1 _ (Finset.mem_image_of_mem _ he)).1
  change e.y + e.bits ≤ M.half at ht; change 0 < e.bits at hp; omega

private theorem portion (i w : ℕ) (hi : i%2=0) : i*w = (i/2)*(2*w) := by
  conv_lhs => rw [show i=2*(i/2) by omega]
  ring
private theorem portion' (i w : ℕ) (hi : i%2≠0) : i*w = (i/2)*(2*w)+w := by
  conv_lhs => rw [show i=2*(i/2)+1 by omega]
  ring

theorem pin {G : Comparison} {U i j : ℕ} (bd : NativeBounds G.P G.old G.new U)
    (h : Placed (G.P.layout G.new.t) G.w i j ∨ PinnedSlice (G.P.layout G.new.t) G.w G.top i j)
    (hy : G.top ≤ j*G.w) : G.Anchor U ⟨i*G.w,G.w⟩ := by
  rcases h with (h | ⟨s,hs,lohi⟩) | ⟨h,_,ht⟩
  · exact .invert _ _ (.one _ h (bd.right _ h).1 (bd.right _ h).2) hy
  · let x := i*G.w
    let y := j*G.w
    have lo : (⟨x,y,s⟩ : Link) ∈ G.right := by
      have H := lohi 0 (by decide); simpa [atom,x,y,hs,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm,One,right] using H
    have hi : (⟨x+s,y+s,s⟩ : Link) ∈ G.right := by
      have H := lohi 1 (by decide); simpa [atom,x,y,hs,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm,One,right] using H
    have e := NativeEdge.two (P := G.P) (r := G.new) x y s lo hi (bd.right _ lo).1 (bd.right _ hi).1 (bd.right _ lo).2
    have hh : G.w=s+s := by omega
    change G.Anchor U ⟨x,G.w⟩; rw [hh]; exact .invert _ _ e hy
  · let e := atom (2*G.w) (i/2) (j/2)
    have big : G.Anchor U e.xs := .invert _ e.ys (.one _ h (bd.right _ h).1 (bd.right _ h).2) ht
    change G.Anchor U ⟨(i/2)*(2*G.w),2*G.w⟩ at big
    have B : G.Anchor U ⟨(i/2)*(2*G.w),G.w+G.w⟩ := by simpa only [← two_mul] using big
    by_cases parity : i%2=0
    · rw [portion _ _ parity]; exact .lower _ _ B
    · rw [portion' _ _ parity]; exact .upper _ _ B

namespace Overlay
variable {P : SitePlan} {o n : Row} {w : ℕ} (D : Overlay (P.layout o.t) (P.layout n.t) w)
    (target : ℕ) (del : Finset Link)
abbrev cmp : Comparison := ⟨P,o,n,target,w,2*D.a,del⟩


private theorem kept {i j : ℕ} (h : One (P.layout o.t) w i j) (hh : D.b ≤ j)
    (hd : Erasable (P.layout o.t) (P.layout n.t) del) : atom w i j ∈ (D.cmp target del).kept := by
  refine Finset.mem_sdiff.mpr ⟨h,fun hm => ?_⟩
  have := hd _ h hm; rw [D.newHalf] at this; exact this.not_ge (Nat.mul_le_mul_right w hh)

def asPath (i : D.Hole) : (D.cmp target del).Path := ⟨D.pathLen i,D.path i,some ⟨D.cut i,by dsimp [pathLen]; omega⟩⟩

private theorem armStep {U : ℕ} (hd : Erasable (P.layout o.t) (P.layout n.t) del) (bd : NativeBounds P o n U)
    (t : D.routes.Sink) (j : Fin (D.armLen t)) : (D.cmp target del).Step U (D.arm t j.castSucc) (D.arm t j.succ) := by
  have hj : j.val < 2*D.routes.len t := j.isLt
  let k : Fin (D.routes.len t) := ⟨j.val/2,by omega⟩
  have ⟨le,re⟩ := D.arm_scalar t k
  have hl : D.Live (D.routes.atArm t k.succ) := (D.routes.at_succ t k).1
  by_cases even : j.val%2=0
  · rw [D.arm_even _ j.castSucc k.castSucc (by change j.val=2*(j.val/2); omega),
      D.arm_odd _ j.succ k (by change j.val+1=2*(j.val/2)+1; omega)]
    exact .inr (.one _ re (bd.right _ re).1 (bd.right _ re).2)
  · rw [D.arm_odd _ j.castSucc k (by change j.val=2*(j.val/2)+1; omega),
      D.arm_even _ j.succ k.succ (by change j.val+1=2*(j.val/2+1); omega)]
    exact .inl (.reverse (.one _ (D.kept target del le hl.2 hd) (bd.left _ le).1 (bd.left _ le).2))

private theorem armEnd {U : ℕ} (bd : NativeBounds P o n U) (t : D.routes.Sink) :
    (D.cmp target del).Anchor U ((D.cmp target del).slot (D.arm t (Fin.last _))) := by
  rw [D.arm_even _ _ (Fin.last _) rfl]
  let x := D.routes.atArm t (Fin.last _)
  have high := D.arm_high t
  apply pin bd (D.new x.val (x.isLt.trans_le (min_le_left ..)))
  change 2*(P.layout o.t).half ≤ D.q.y x * w
  rw [D.oldHalf,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ high

private theorem reverseStep {U : ℕ} {v z : (D.cmp target del).V} (h : (D.cmp target del).Step U v z) : (D.cmp target del).Step U z v :=
  h.elim (fun e => .inl e.reverse) (fun e => .inr e.reverse)

theorem path_good {U : ℕ} (hd : Erasable (P.layout o.t) (P.layout n.t) del) (bd : NativeBounds P o n U)
    (i : D.Hole) : (D.asPath target del i).Good U := by
  constructor
  · change (D.cmp target del).Anchor U ((D.cmp target del).slot (D.path i 0)); rw [D.path_left i 0 (Fin.last _) (by simp)]; exact D.armEnd target del bd _
  · change (D.cmp target del).Anchor U ((D.cmp target del).slot (D.path i (Fin.last _))); rw [D.path_right _ _ (Fin.last _) rfl]; exact D.armEnd target del bd _
  · intro j hj
    change Fin (D.pathLen i) at j
    have bound : j.val < D.cut i+1+D.armLen (D.right i) := j.isLt
    have ne : j.val ≠ D.cut i := fun h => hj (congrArg some (Fin.ext h))
    change (D.cmp target del).Step U (D.path i j.castSucc) (D.path i j.succ)
    by_cases left : j.val < D.cut i
    · let k : Fin (D.cut i) := ⟨D.cut i-(j.val+1),by omega⟩
      rw [D.path_left i j.castSucc k.succ (by change j.val+(D.cut i-(j.val+1)+1)=_; omega),
        D.path_left i j.succ k.castSucc (by change j.val+1+(D.cut i-(j.val+1))=_; omega)]
      exact D.reverseStep target del (D.armStep target del hd bd _ k)
    · let k : Fin (D.armLen (D.right i)) := ⟨j.val-(D.cut i+1),by omega⟩
      rw [D.path_right i j.castSucc k.castSucc (by change j.val=D.cut i+1+(j.val-(D.cut i+1)); omega),
        D.path_right i j.succ k.succ (by change j.val+1=D.cut i+1+(j.val-(D.cut i+1)+1); omega)]
      exact D.armStep target del hd bd _ k

abbrev ord (s : D.routes.Orbit) := Fintype.equivFin s.Item

def asCycle (s : D.routes.Orbit) : (D.cmp target del).Cycle where
  len := Fintype.card s.Item
  x i := D.low ((D.ord s).symm i).val
  y i := D.mid ((D.ord s).symm i).val (s.live ((D.ord s).symm i).2)
  σ := (D.ord s).permCongrHom s.perm

private theorem cyclic (s : D.routes.Orbit) : (D.asCycle target del s).σ.IsCycleOn Set.univ := by
  let e := D.ord s
  constructor
  · exact (D.asCycle target del s).σ.bijective.bijOn_univ
  · intro x _ y _; obtain ⟨z,hz⟩ := s.single.2 (x := e.symm x) (Set.mem_univ _) (y := e.symm y) (Set.mem_univ _)
    refine ⟨z,?_⟩; change ((e.permCongrHom s.perm)^z) x=y
    rw [← map_zpow]; change e (((s.perm)^z) (e.symm x))=y; exact (congrArg e hz).trans (e.apply_symm_apply y)

theorem cycle_good {U : ℕ} (hd : Erasable (P.layout o.t) (P.layout n.t) del) (bd : NativeBounds P o n U)
    (prod : Products P o n) (s : D.routes.Orbit) (hs : D.Scalar s) : (D.asCycle target del s).Good := by
  let C := D.asCycle target del s
  have inv (i : Fin C.len) : (D.ord s).symm (C.σ i) = s.perm ((D.ord s).symm i) := by
    change (D.ord s).symm ((D.ord s) _) = _; rw [Equiv.symm_apply_apply]; rfl
  have old (i : Fin C.len) := (hs _ ((D.ord s).symm i).2).1
  have new (i : Fin C.len) : C.right i ∈ (D.cmp target del).right := by
    obtain ⟨j,rfl⟩ := C.σ.surjective i
    change (D.cmp target del).edge (C.x (C.σ j)) (C.y (C.σ.symm (C.σ j))) ∈ (D.cmp target del).right
    rw [Equiv.symm_apply_apply]
    change One (P.layout n.t) w ((D.ord s).symm (C.σ j)).val.val (D.p.y ((D.ord s).symm j).val.val)
    rw [inv]; exact (hs _ ((D.ord s).symm j).2).2
  have ix : Function.Injective (fun i => (C.x i).val) := by
    intro i j h; exact (D.ord s).symm.injective (Subtype.ext (Fin.ext h))
  have iy : Function.Injective (fun i => (C.y i).val) := by
    intro i j h; apply ix
    exact D.p.injY (s.live ((D.ord s).symm i).2).1 (s.live ((D.ord s).symm j).2).1 h
  obtain ⟨r,_,hr⟩ := s.property
  have hp : 0 < Fintype.card s.Item := Fintype.card_pos_iff.mpr ⟨⟨r,(hr r).mpr Equiv.Perm.SameCycle.rfl⟩⟩
  exact ⟨D.cyclic target del s,prod _ _ _ _ C.σ hp (D.cyclic target del s) ix iy old new,
    fun i => D.kept target del (old i) (s.live ((D.ord s).symm i).2).2 hd,new,
    fun i => (bd.left _ (old i)).1,fun i => (bd.right _ (new i)).1⟩
end Overlay
end E66Incidence
