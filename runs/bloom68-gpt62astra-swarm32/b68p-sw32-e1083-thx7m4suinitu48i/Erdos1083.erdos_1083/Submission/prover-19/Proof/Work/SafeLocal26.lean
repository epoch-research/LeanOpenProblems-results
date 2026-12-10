import Submission.Proof.Work.SafeGeometry26
import Submission.Proof.Work.SafeMenu26

/-! # Native wall children and the cut on a screened endpoint window

A window records only two bounded-format restrictions and open coordinate
embeddings. A genuine packet on a mask in that window returns two explicit
same-parent children. In particular this interface also works after processing
an exceptional set by a different geometric argument.
-/
namespace Erdos1083.Safe26

open MvPolynomial PolarForest32 PolarClaims5 RealRank Finset
noncomputable section

variable {a b nx ny D hmax jmax : ℕ} {A ε η : ℝ} {F : Family a b} {i : F.ι}
  {s : Node F i nx ny D A ε hmax jmax}

/-- Restrict a support scene without changing its original edge population or names. -/
def Node.restrict (s : Node F i nx ny D A ε hmax jmax) (U : Set (Pt nx)) (V : Set (Pt ny))
    (u : U ⊆ s.Sx) (v : V ⊆ s.Sy) {fmt : ℕ} (fx : Format U fmt) (fy : Format V fmt)
    (L : Finset (F.Pair i)) (sel : L ⊆ s.E)
    (ends : ∀ z ∈ L, s.scene.x z.1 ∈ U ∧ s.scene.y z.2 ∈ V) : Node F i nx ny D A ε hmax jmax :=
  ⟨s.scene, U, V, (dim_mono26 u).trans s.hx, (dim_mono26 v).trans s.hy,
    fmt, fx, fy, L, sel.trans s.sub, ends⟩

theorem Node.score_lt {s t : Node F i nx ny D A ε hmax jmax} (u : t.Sx ⊆ s.Sx) (v : t.Sy ⊆ s.Sy)
    (drop : (active t.Sx).card + (active t.Sy).card < (active s.Sx).card + (active s.Sy).card) :
    t.score < s.score := by
  have hd := Nat.mul_le_mul_right (2^nx+2^ny+1) (Nat.add_le_add (dim_mono26 u) (dim_mono26 v))
  dsimp only [Node.score]
  omega

/-- A pair of actual coordinate charts. Their arities need not be identical. -/
structure Window (s : Node F i nx ny D A ε hmax jmax) (O h j : ℕ) where
  U : Set (Pt nx)
  V : Set (Pt ny)
  subX : U ⊆ s.Sx
  subY : V ⊆ s.Sy
  fmtX : Format U O
  fmtY : Format V O
  ex : Fin h ↪ Fin nx
  ey : Fin j ↪ Fin ny
  gx : NativeGate U ex
  gy : NativeGate V ey

variable {O h j : ℕ}

abbrev Window.p (w : Window s O h j) (x : F.Left i) : Pt h := s.scene.x x ∘ w.ex
abbrev Window.q (w : Window s O h j) (y : F.Right i) : Pt j := s.scene.y y ∘ w.ey

/-- The mask is expressed in original labels, not projected coordinates. -/
structure Screen (w : Window s O h j) where
  E : Finset (F.Pair i)
  sub : E ⊆ s.E
  ends : ∀ z ∈ E, s.scene.x z.1 ∈ w.U ∧ s.scene.y z.2 ∈ w.V

namespace Screen
variable {w : Window s O h j} (r : Screen w)

/-- A one-wall return with the exact original zero mask, ambient support format
and strict rank decrease built in. -/
structure Child (s : Node F i nx ny D A ε hmax jmax) (T : Finset (F.Pair i)) (fmt : ℕ) where
  node : Node F i nx ny D A ε hmax jmax
  eq : node.E = T
  lower : node.score < s.score
  fmt_le : node.fmt ≤ fmt

def left {g : Poly h} (hg : g ≠ 0) {N : ℕ} (hd : g.totalDegree ≤ N) :
    Child s (wallMask r.E Prod.fst w.p g) (max (O+1) N) := by
  classical
  let V := {z | z ∈ w.U ∧ eval (z ∘ w.ex) g = 0}
  have inc : V ⊆ w.U := fun _ hz => hz.1
  have hs : ↑(wallMask r.E Prod.fst w.p g) ⊆ r.E := by
    intro z hz; exact (mem_filter.mp hz).1
  let t := s.restrict V w.V (inc.trans w.subX) w.subY (w.fmtX.inter_native_zero w.ex hd)
    (w.fmtY.mono ((Nat.le_succ O).trans (le_max_left ..))) _ (fun z hz => r.sub (hs hz))
    (fun z hz => ⟨⟨(r.ends z (hs hz)).1, (mem_filter.mp hz).2⟩, (r.ends z (hs hz)).2⟩)
  refine ⟨t,rfl,Node.score_lt (s := s) (t := t) (inc.trans w.subX) w.subY ?_,le_rfl⟩
  exact Nat.add_lt_add_of_lt_of_le ((w.gx.progress hg).trans_le (card_le_card (active_mono w.subX)))
    (card_le_card (active_mono w.subY))

def right {g : Poly j} (hg : g ≠ 0) {N : ℕ} (hd : g.totalDegree ≤ N) :
    Child s (wallMask r.E Prod.snd w.q g) (max (O+1) N) := by
  classical
  let V := {z | z ∈ w.V ∧ eval (z ∘ w.ey) g = 0}
  have inc : V ⊆ w.V := fun _ hz => hz.1
  have hs : ↑(wallMask r.E Prod.snd w.q g) ⊆ r.E := by
    intro z hz; exact (mem_filter.mp hz).1
  let t := s.restrict w.U V w.subX (inc.trans w.subY)
    (w.fmtX.mono ((Nat.le_succ O).trans (le_max_left ..))) (w.fmtY.inter_native_zero w.ey hd)
    _ (fun z hz => r.sub (hs hz))
    (fun z hz => ⟨(r.ends z (hs hz)).1, (r.ends z (hs hz)).2, (mem_filter.mp hz).2⟩)
  refine ⟨t,rfl,Node.score_lt (s := s) (t := t) w.subX (inc.trans w.subY) ?_,le_rfl⟩
  exact Nat.add_lt_add_of_le_of_lt (card_le_card (active_mono w.subX))
    ((w.gy.progress hg).trans_le (card_le_card (active_mono w.subY)))

end Screen

/-- The uniform forest limits used below, in particular an original-parent
rectangle coefficient and a fraction independent of which support pair wins. -/
def limits (N O B : ℕ) (hB : 0 < B) (A : ℝ) (hA : 0 ≤ A) : Limits where
  M := N
  strictMax := N
  wallMax := 2
  nextFmt := max (O + 1) N
  Rmin := N
  frac := (3/4:ℝ) / B
  frac_pos := by positivity
  A := 2*A
  A_nonneg := by positivity

/-- A terminal scene paid directly, without a spurious dummy lower node. -/
def directCut (s : Node F i nx ny D A ε hmax jmax) (q : Limits) {η : ℝ} (hη : 0 ≤ η)
    (L : Finset (F.Pair i)) (bill : (L.card : ℝ) ≤ q.A*price a b (F.R i) ε)
    (cover : q.frac*s.E.card ≤ L.card) : Cut (strata F nx ny D hmax jmax A ε) ε η q s where
  ns := 0
  strict := Fin.elim0
  ns_le := Nat.zero_le _
  nw := 0
  wall := Fin.elim0
  nw_le := Nat.zero_le _
  lower := fun k => Fin.elim0 k
  format_le := fun k => Fin.elim0 k
  direct := L
  direct_bill := bill
  cover := by simpa using cover
  packing := by simpa [price] using mul_nonneg (mul_nonneg q.frac_pos.le hη) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- All wall data come from the actual `Packet`; a separate direct debit is
allowed. No proper-codimension or eligibility oracle is hidden in the result. -/
def Screen.cutOfPacket {w : Window s O h j} (r : Screen w) {N B : ℕ} {η₀ : ℝ} (hB : 0 < B)
    (hA : 0 ≤ A) (q : Packet F r.E w.p w.q ε η₀ N)
    (L : Finset (F.Pair i)) (bill : (L.card : ℝ) ≤ 2*A*price a b (F.R i) ε)
    (retained : (3/4:ℝ) / B * s.E.card ≤ L.card + (3/4:ℝ) * r.E.card)
    (pack : (3/4:ℝ)*η₀ ≤ (3/4:ℝ) / B * η) :
    Cut (strata F nx ny D hmax jmax A ε) ε η (limits N O B hB A hA) s := by
  let x := r.left q.rx_ne q.rx_deg
  let y := r.right q.ry_ne q.ry_deg
  refine {
    ns := q.ns, strict := q.strict, ns_le := q.fan, nw := 2, wall := ![x.node,y.node],
    nw_le := le_rfl, lower := ?_, format_le := ?_, direct := L, direct_bill := bill,
    cover := ?_, packing := ?_ }
  · intro k; fin_cases k <;> first | exact x.lower | exact y.lower
  · intro k; fin_cases k <;> exact le_rfl
  · change (3/4:ℝ) / B * s.E.card ≤ L.card + _ + ∑ k : Fin 2, ((![x.node,y.node] k).E.card : ℝ)
    rw [Fin.sum_univ_two]
    change _ ≤ L.card + _ + ((x.node.E.card:ℝ) + y.node.E.card)
    rw [x.eq,y.eq]
    linarith only [retained, q.cover]
  · exact q.pack.trans (mul_le_mul_of_nonneg_right pack (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end
end Erdos1083.Safe26
