import Submission.Canvas
import Submission.Sharp

/-! Ranks of projections after conditioning on the two carriers. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {W : World V} {L M x c y t u v : V}

private lemma adjacent_cost (h : W.G.Adj x y) (A : Finset V) (hx : x ∈ A) :
    W.d (insert y A) ≤ W.d A + 1 := by
  dcalc [W.poly.dr1 y (singleton_subset_iff.mpr hx), W.neighbor h]

private lemma wedge_cap (hx : W.G.Adj x t) (hy : W.G.Adj y t) :
    W.d {x,y,t} ≤ 4 := by
  dcalc [W.poly.sm {x} {y} {t}, W.neighbor hx.symm, W.neighbor hy.symm, W.vertex t]

/-- At full rank the middle vertex of a wedge is determined by the ends,
which remains true after conditioning on any set. -/
private lemma wedge_rel (A : Finset V) (hx : W.G.Adj x t) (hy : W.G.Adj y t)
    (h : 4 ≤ W.d {x,y,t}) : relD W.d A {x,y,t} = relD W.d A {x,y} := by
  have h4 := le_antisymm (wedge_cap hx hy) h
  dcalc [h4, W.sharp hx hy h4, W.poly.sm {t} A {x,y}, (W.poly.rel A).up {x,y} {t}]

/-- One end of the ray. The wedge on L,t determines x, while the wedge
on x,c determines t. -/
private lemma ray_end (hS : W.d {L,M} = 4) (hL : W.G.Adj L x)
    (ht : W.G.Adj t x) (hc : W.G.Adj t c) (dt : relD W.d {L,M} {t} = 2)
    (dtc : relD W.d {L,M} {t,c} = 3) :
    relD W.d {L,M} {x} ≤ 1 ∧ relD W.d {L,M} {t,x} = 2 ∧ relD W.d {L,M} {x,c} = 3 := by
  have D := W.poly.rel {L,M}
  have dtx : relD W.d {L,M} {t,x} = 2 := by
    dcalc [D.up {t} {x}, dt, hS, wedge_cap hL ht, W.poly.add1 M {L,t,x}, W.vertex M]
  have low : 4 ≤ W.d {x,c,t} := by
    dcalc [D.up {t,c} {x}, dtc, hS, adjacent_cost hL.symm {x,c,t} (by simp),
      W.poly.add1 M {L,x,c,t}, W.vertex M]
  refine ⟨by dcalc [adjacent_cost hL {L,M} (by simp)], dtx, ?_⟩
  dcalc [wedge_rel {L,M} ht.symm hc.symm low, D.sm {x} {c} {t}, D.up {t,c} {x}, dt, dtx, dtc]

theorem ray_data (hS : W.d {L,M} = 4)
    (H : Ray W.G (relD W.d {L,M}) L M x c y t) : RayData (relD W.d {L,M}) x c y t := by
  have D := W.poly.rel {L,M}
  obtain ⟨hx,dtx,dxc⟩ := ray_end hS H.onL H.tx H.tc H.dt H.dtc
  have hS' : W.d {M,L} = 4 := by rw [pair_comm, hS]
  have right := ray_end hS' H.onM H.ty H.tc (by dcalc [H.dt]) (by dcalc [H.dtc])
  rw [pair_comm M L] at right
  obtain ⟨hy,dty,dyc⟩ := right
  have dtxy : relD W.d {L,M} {t,x,y} = 2 := by
    dcalc [D.sm {x} {y} {t}, D.up {t} {x,y}, H.dt, dtx, dty]
  -- Dropping the carriers costs at most one each, so this wedge too is full.
  have low : 4 ≤ W.d {x,y,t} := by
    dcalc [dtxy, hS, adjacent_cost H.onL.symm {x,y,t} (by simp),
      adjacent_cost H.onM.symm {L,x,y,t} (by simp)]
  have dxy : relD W.d {L,M} {x,y} = 2 := by
    dcalc [dtxy, wedge_rel {L,M} H.tx.symm H.ty.symm low]
  refine ⟨⟨?_, ?_, ?_, dxy, dxc, dyc, ?_⟩, dtxy⟩
  · dcalc [D.sub {x} {y}, dxy, hx, hy]
  · dcalc [D.sub {x} {c}, dxc, hx, W.poly.rel_bound {L,M} {c}, W.vertex c]
  · dcalc [D.sub {x} {y}, dxy, hx, hy]
  · dcalc [D.up {x,c} {y}, D.up {x,c,y} {t}, D.sm {x,y} {c} {t}, dxc, dtxy, H.dt, H.dtc]

/-- Over any further parameters the transversal and the pair of endpoints
are interchangeable for computing rank. -/
private lemma ray_exchange {d : Finset V → ℝ} (D : IsDim d) (H : RayData d x c y t)
    (ht : d {t} = 2) (A : Finset V) : d (insert t A) = d ({x,y} ∪ A) := by
  dcalc [H.dtxy, H.dxy, ht, D.sm {x,y} A {t}, D.sm {t} A {x,y},
    D.up ({x,y} ∪ A) {t}, D.up (insert t A) {x,y}]

theorem draw_pair (hS : W.d {L,M} = 4) (H : Draw W.G (relD W.d {L,M}) L M x c y)
    (J : Draw W.G (relD W.d {L,M}) L M u c v)
    (h : relD W.d {L,M} {x,u,c} = 4) : relD W.d {L,M} {x,y,u,v} = 4 := by
  obtain ⟨t,H⟩ := H
  obtain ⟨s,J⟩ := J
  have D := W.poly.rel {L,M}
  have P := ray_data hS H
  have Q := ray_data hS J
  have Et := ray_exchange D P H.dt
  have Es := ray_exchange D Q J.dt
  have htsc : 4 ≤ relD W.d {L,M} {t,s,c} := by
    dcalc [h, D.up {x,u,c} {y,v}, Et {s,c}, Es {x,y,c}]
  -- The common label lies in the closure of the two transversals.
  have low := htsc.trans (W.poly.rel_bound {L,M} {t,s,c})
  have hts := wedge_rel {L,M} H.tc J.tc low
  dcalc [htsc, hts, Et {s}, Es {x,y}, D.sub {x,y} {u,v}, P.dxy, Q.dxy]

end EP713
