import Submission.Proof.Work.PositiveScreenTypes11
import Submission.Proof.Work3.FoldedForest
import Submission.Proof.Work.SafePackets24

/-! # The proper low/exceptional-high screen as a cut on original masks

The integer envelope precedes the data, including the two local dimensions.
Use the two native walls from the selected low packet itself.  Each high
sector can go directly to a bill, to an independently folded arm, or to a
bounded list of the latter; no common rank comparison with an external arm.
-/
noncomputable section
namespace Erdos1083.PositiveScreenFold11
open Finset PolarForest32 PolarClaims5 FoldedForest Safe26
open scoped BigOperators Classical

variable {a b : ℕ} {F : Family a b} {i : F.ι} {ε τ : ℝ}

/-- Enlarge the single packet envelope without modifying any endpoint or radius. -/
def widen {E : Finset (F.Pair i)} {n m N N' : ℕ} {p : F.Left i → Pt n} {q : F.Right i → Pt m}
    (P : Packet F E p q ε τ N) (h : N ≤ N') : Packet F E p q ε τ N' :=
  { P with rx_deg := P.rx_deg.trans h, ry_deg := P.ry_deg.trans h, fan := P.fan.trans h,
           strict := fun k => Polar24.ToForest.widenLeaf (P.strict k) h }

/-- A uniform menu entry for arbitrary actual dimensions and codimensions up
to the two ambient dimensions; `cx=0`/`cy=0` and zero dimensions need no
special cases here. The caller must only enter this arm at a feasible `Schedule`. -/
def Menu (F : Family a b) (H J DX DY N : ℕ) (ε τ : ℝ) : Prop :=
  ∀ {h j cx cy : ℕ}, h ≤ H → j ≤ J → cx ≤ h → cy ≤ j → Nonempty (Polar24.Schedule a b h j cx cy) →
    ∀ i : F.ι, N ≤ F.R i → ∀ E : Finset (F.Pair i), E ⊆ F.flags i →
      ∀ (p : F.Left i → Pt h) (q : F.Right i → Pt j),
        (∀ v ∈ F.Y i, Relations (probe E Prod.fst Prod.snd p v) (h-cx) DX) →
        (∀ u ∈ F.X i, Relations (probe E Prod.snd Prod.fst q u) (j-cy) DY) →
        Nonempty (Packet F E p q ε τ N)

/-- The true f824 producer is invoked at numerical indices only. No support,
scene or label changes the strict/wall/Rmin envelope `N`. -/
theorem uniform_menu (F : Family a b) (H J DX DY : ℕ) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ N : ℕ, Menu F H J DX DY N ε τ := by
  let hp := Safe26.provider_of_schedule F ha hb hε
  let I := Fin (H+1) × Fin (J+1) × Fin (H+1) × Fin (J+1)
  let ok (z : I) := z.2.2.1.val ≤ z.1.val ∧ z.2.2.2.val ≤ z.2.1.val ∧
    Nonempty (Polar24.Schedule a b z.1.val z.2.1.val z.2.2.1.val z.2.2.2.val)
  let run (z : {z : I // ok z}) := hp z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2 DX DY
    z.2.1 z.2.2.1 z.2.2.2.some τ hτ
  let N := Finset.univ.sup (fun z => (run z).choose)
  refine ⟨N,?_⟩
  intro h j cx cy hh hj hc hd hs i hR E elig p q dx dy
  let z : {z : I // ok z} := ⟨(⟨h,by omega⟩,⟨j,by omega⟩,⟨cx,by omega⟩,⟨cy,by omega⟩),hc,hd,hs⟩
  have hn : (run z).choose ≤ N := Finset.le_sup (f := fun z => (run z).choose) (Finset.mem_univ z)
  exact ⟨widen ((run z).choose_spec i (hn.trans hR) E elig p q dx dy).some hn⟩

/-- Fraction, list bounds and direct budget independent of the selected window.
Request the low packet at `ρ*τ` so its strict costs are compatible with **parent** mass. -/
def limits (N next slots : ℕ) (ρ A : ℝ) (hρ : 0 < ρ) (hA : 0 ≤ A) : Limits where
  M := N
  strictMax := N
  wallMax := slots
  nextFmt := next
  Rmin := N
  frac := (3/4)*ρ
  frac_pos := by positivity
  A := A
  A_nonneg := hA

open Polar24.SplitScreen

/-- The selected proper chart, FULL/debit budget outside the chart, two high
masks and two exact native walls. The two wall callbacks are called only on
the low mask and the genuine nonzero polynomial from that shore of the packet.
Use `Exit.one` for a single native child and `Exit.ofCover` for a bounded list.
Uniform `Menu` / format / finite list budgets are determined *before* the parent. -/
def captureReady {H J h j u v d DX DY N C R X Y : ℕ} {m : Polar24.SplitScreen.Mode} {ρ τ A₀ Ac Ar Ax Ay A : ℝ}
    {L : FoldedForest.Mask F} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hA₀ : 0 ≤ A₀) (budget : A₀ + (Ac+Ar) + (Ax+Ay) ≤ A)
    (menu : Menu F H J DX DY N ε (ρ*τ)) (shape : Shape a b h j m) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hh : h ≤ H) (hj : j ≤ J) (hhp : 0 < h) (hjp : 0 < j) (hR : N ≤ F.R i)
    {E : Finset (F.Pair i)} (S : Polar24.SplitScreen.Mask (F.Left i) (F.Right i) m (a+b) h j u v)
    (sub : S.E ⊆ F.flags i) (kept : ρ * (E.card : ℝ) ≤ A₀ * price a b (F.R i) ε + S.E.card)
    (p : F.Left i → Pt h) (q : F.Right i → Pt j) 
    (sx : ∀ y ∈ F.Y i, Relations (probe S.low Prod.fst Prod.snd p y) (cap m (a+b) h j v) DX)
    (sy : ∀ x ∈ F.X i, Relations (probe S.low Prod.snd Prod.fst q x) (cap m.rev (a+b) j h u) DY)
    (col : Exit L ε i d C Ac S.highCol.card) (row : Exit L ε i d R Ar S.highRow.card)
    (wx : ∀ g : Poly h, g ≠ 0 → g.totalDegree ≤ N →
      Exit L ε i d X Ax (wallMask S.low Prod.fst p g).card)
    (wy : ∀ g : Poly j, g ≠ 0 → g.totalDegree ≤ N →
      Exit L ε i d Y Ay (wallMask S.low Prod.snd q g).card) :
    Capture F ε τ L (limits N d ((C+R)+(X+Y)) ρ A hρ hA) E := by
  let σ := schedule shape ha hb hhp hjp u v
  let packet := (menu hh hj (Nat.sub_le ..) (Nat.sub_le ..) ⟨σ⟩ i hR S.low
    ((filter_subset ..).trans sub) p q
    (by simpa only [sub_width] using sx)
    (by simpa only [sub_width] using sy)).some
  let x := wx packet.rx packet.rx_ne packet.rx_deg
  let y := wy packet.ry packet.ry_ne packet.ry_deg
  let c := (col.add row).add (x.add y)
  refine { ns := packet.ns, strict := packet.strict, ns_le := packet.fan, nw := c.count,
           lower := c.chunk, nw_le := c.bound, eligible := c.sub, routed := c.route,
           cover := ?_, packing := ?_ }
  · have parts : (S.highCol.card : ℝ) + S.highRow.card + S.low.card = S.E.card := by exact_mod_cast S.card_split
    let P := price a b (F.R i) ε
    have hp : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
    change (3/4*ρ) * E.card ≤ A * P + (∑ k, ((packet.strict k).E.card : ℝ)) + ∑ k, ((c.chunk k).card : ℝ)
    have paid : (↑S.highCol.card + ↑S.highRow.card : ℝ) +
        ((wallMask S.low Prod.fst p packet.rx).card + (wallMask S.low Prod.snd q packet.ry).card : ℝ) ≤
        ((Ac + Ar) + (Ax + Ay)) * P + ∑ k, ((c.chunk k).card : ℝ) := c.cover
    have mass := packet.cover
    change ρ * E.card ≤ A₀ * P + S.E.card at kept
    have hcost : (A₀ + (Ac+Ar) + (Ax+Ay)) * P ≤ A * P := mul_le_mul_of_nonneg_right budget hp
    have hhcol : (0:ℝ) ≤ S.highCol.card := Nat.cast_nonneg _
    have hhrow : (0:ℝ) ≤ S.highRow.card := Nat.cast_nonneg _
    rw [add_mul,add_mul] at hcost
    linarith only [kept,parts,paid,mass,hcost,hhcol,hhrow,mul_nonneg hA₀ hp]
  · change _ ≤ ((3/4)*ρ)*τ*price a b (F.R i) ε
    simpa only [mul_assoc] using packet.pack

/-- Pre-screen fiber input version of `captureReady`. -/
def capture {H J h j u v d DX DY N C R X Y : ℕ} {m : Polar24.SplitScreen.Mode} {ρ τ A₀ Ac Ar Ax Ay A : ℝ}
    {L : FoldedForest.Mask F} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hA₀ : 0 ≤ A₀) (budget : A₀ + (Ac+Ar) + (Ax+Ay) ≤ A)
    (menu : Menu F H J DX DY N ε (ρ*τ)) (shape : Shape a b h j m) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hh : h ≤ H) (hj : j ≤ J) (hhp : 0 < h) (hjp : 0 < j) (hR : N ≤ F.R i)
    {E : Finset (F.Pair i)} (S : Polar24.SplitScreen.Mask (F.Left i) (F.Right i) m (a+b) h j u v)
    (sub : S.E ⊆ F.flags i) (kept : ρ * (E.card : ℝ) ≤ A₀ * price a b (F.R i) ε + S.E.card)
    (p : F.Left i → Pt h) (q : F.Right i → Pt j) (dx : lowX (D:=DX) S p) (dy : lowY (D:=DY) S q)
    (col : Exit L ε i d C Ac S.highCol.card) (row : Exit L ε i d R Ar S.highRow.card)
    (wx : ∀ g : Poly h, g ≠ 0 → g.totalDegree ≤ N →
      Exit L ε i d X Ax (wallMask S.low Prod.fst p g).card)
    (wy : ∀ g : Poly j, g ≠ 0 → g.totalDegree ≤ N →
      Exit L ε i d Y Ay (wallMask S.low Prod.snd q g).card) :
    Capture F ε τ L (limits N d ((C+R)+(X+Y)) ρ A hρ hA) E := by
  obtain ⟨sx,sy⟩ := S.low_relations p q dx dy
  exact captureReady hρ hA hA₀ budget menu shape ha hb hh hj hhp hjp hR S sub kept p q
    (fun y _ => sx y) (fun x _ => sy x) col row wx wy

end Erdos1083.PositiveScreenFold11
