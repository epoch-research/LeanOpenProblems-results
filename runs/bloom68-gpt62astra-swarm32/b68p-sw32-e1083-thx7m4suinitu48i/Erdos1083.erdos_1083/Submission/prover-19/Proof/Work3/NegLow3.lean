import Submission.Proof.Work3.NegInstance3
import Submission.Proof.Work.WCutScene14

/-! # A single native witness wall for a low-low mask

`menu` chooses the packet limits before the parent (even before the family). Given any
eligible low submask of the assigned original edges, it uses the two **current guarded
fibers** for the endpoint relations. The wall, unlike a strict leaf, is a witness on
exactly the old occurrences whose assigned site meets the equation. Its active-count
potential drops, not necessarily its dimension. -/

noncomputable section
namespace Erdos1083.NegLow3
open NegInstance3 PolarForest32 RealRank RQE ZoneGates WitnessCut14 WitnessCut14.Forest Finset
open scoped Classical

variable {a b nx ny d : ℕ} {F : Family a b} {i : F.ι} {E T : Finset (F.Pair i)}
    {ha : 2 ≤ a} {hab : a ≤ b} {ε η : ℝ}

/-- Last allowed low red and blue trace orders. -/
def tX (a b z : ℕ) := z*(b-1)/(a+b-1)
def tY (a b z : ℕ) := z*(a-1)/(a+b-1)

def highX (s : Witness ha hab i nx ny d E) (u : F.Left i) : Prop :=
  s.atlas.native.x u ∈ rankMask s.Sx (tX a b (dim s.W)+1)

def highY (s : Witness ha hab i nx ny d E) (v : F.Right i) : Prop :=
  s.atlas.native.y v ∈ rankMask s.Sy (tY a b (dim s.W)+1)

/-- Literally the f820 scene on `T`, with the guarded, not the uncut, witness traces. -/
def scene (s : Witness ha hab i nx ny d E) (T : Finset (F.Pair i)) (hT : T ⊆ E)
    (elig : T ⊆ F.flags i) : Scene F i (Fin (a+b-1)) where
  E := T
  eligible := elig
  W := s.W
  w := s.w
  Sx u := fiberSet s.Sx (s.atlas.native.x u)
  Sy v := fiberSet s.Sy (s.atlas.native.y v)
  valid e he := ⟨(s.ends (hT he)).2.2, s.red_mem e (hT he), s.blue_mem e (hT he)⟩

/-- Only the actual cut and its active projection are chosen. All native-wall data
below are derived from this packet, so there is no unspecified wall/child oracle. -/
structure Output (s : Witness ha hab i nx ny d E) (T : Finset (F.Pair i))
    (ε η : ℝ) (B : Bounds) where
  sub : T ⊆ E
  eligible : T ⊆ F.flags i
  J : Finset (Fin (a+b-1))
  live : J ∈ active s.W
  width : J.card = dim s.W
  packet : Packet F T (Gate.π J ∘ s.w) ε η B

namespace Output
variable {s : Witness ha hab i nx ny d E} {B : Bounds} (o : Output s T ε η B)

/-- A *single* renamed polynomial on the original H witness coordinates. -/
def P := Gate.ambient o.J o.packet.g

theorem nonzero : o.P ≠ 0 := Gate.ambient_ne_zero.mpr o.packet.nz

theorem degree : o.P.totalDegree ≤ B.degree := (Gate.ambient_degree_le ..).trans o.packet.deg

def wallMask := zeroMask T (Gate.π o.J ∘ s.w) o.packet.g

theorem mem_wallMask {e : F.Pair i} : e ∈ o.wallMask ↔ e ∈ T ∧ MvPolynomial.eval (s.w e) o.P = 0 := by
  simp only [wallMask, zeroMask, mem_filter, Function.comp_apply, P, Gate.eval_ambient]

theorem wall_sub : o.wallMask ⊆ T := filter_subset ..

def lower : Witness ha hab i nx ny (max (d+1) B.degree) o.wallMask :=
  s.wall o.P o.degree o.wallMask (o.wall_sub.trans o.sub) (fun _ he => (o.mem_wallMask.mp he).2)

@[simp] theorem lower_W : o.lower.W = s.W ∩ {w | MvPolynomial.eval w o.P = 0} := rfl
@[simp] theorem lower_w : o.lower.w = s.w := rfl
@[simp] theorem lower_native : o.lower.atlas.native = s.atlas.native := rfl

theorem drop : (active o.lower.W).card < (active s.W).card := by
  rw [lower_W, P, ← Gate.child_eq_ambient]
  exact Gate.progress o.live o.packet.nz

theorem cover : (3/4:ℝ)*T.card ≤ (o.wallMask.card:ℝ) + ∑ k, ((o.packet.strict k).E.card:ℝ) :=
  o.packet.cover

end Output

/-- One choice of radius threshold, fanout, degree and radius ratio works for *every*
positive dimension used by this branch. Neither population, mask, current guard, chart,
sample nor active projection participates in that choice. -/
theorem menu (ha : 2 ≤ a) (hab : a ≤ b) (nx ny d : ℕ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ B : Bounds, ∀ (F : Family a b) (i : F.ι) (E : Finset (F.Pair i))
      (s : Witness ha hab i nx ny d E) (T : Finset (F.Pair i)), T ⊆ E → T ⊆ F.flags i →
      (∀ e ∈ T, ¬highX s e.1 ∧ ¬highY s e.2) → b ≤ dim s.W → B.Rmin ≤ F.R i →
      Nonempty (Output s T ε η B) := by
  obtain ⟨D, gates⟩ := uniform_gates ha hab nx ny d
  have rx (z : ℕ) : tX a b z*(a+b-1) ≤ z*(a+b-1-a) := by
    rw [show a+b-1-a = b-1 by omega]; exact Nat.div_mul_le_self ..
  have ry (z : ℕ) : tY a b z*(a+b-1) ≤ z*(a+b-1-b) := by
    rw [show a+b-1-b = a-1 by omega]; exact Nat.div_mul_le_self ..
  obtain ⟨B, run⟩ := through (a+b-1) (tX a b) (tY a b) (fun _ => D*D) (fun _ => D*D)
    (by omega : 0<a) (by omega : 0<b) (fun z _ _ => rx z) (fun z _ _ => ry z) hε hη
  refine ⟨B, ?_⟩
  intro F i E s T hT elig low large hR
  let A := scene s T hT elig
  obtain ⟨dx,dy⟩ := gates F i E s
  have hz : 0 < dim s.W := by omega
  obtain ⟨J, live, width⟩ := Gate.exists_max_active hz
  change J.card = dim s.W at width
  have hcap := (dim_le_slots s.W).trans_eq (Fintype.card_fin _)
  have ht : A.low (highX s) (highY s) = T := filter_eq_self.mpr low
  have ⟨hx,hy⟩ := A.low_wallDeps (highX s) (highY s) J
    (jx := tX a b (dim s.W)) (jy := tY a b (dim s.W)) (Dx := D*D) (Dy := D*D)
    (fun _ _ hlo f => dx.low_relation hlo f) (fun _ _ hlo f => dy.low_relation hlo f)
  rw [ht] at hx hy
  have cut : Available a b J.card (tX a b (dim s.W)) (tY a b (dim s.W)) (D*D) (D*D) ε η B := by
    rw [width]; exact run _ hz hcap
  obtain ⟨p⟩ := cut F i hR T (Gate.π J ∘ s.w) elig hx hy
  exact ⟨⟨hT,elig,J,live,width,p⟩⟩

end Erdos1083.NegLow3
