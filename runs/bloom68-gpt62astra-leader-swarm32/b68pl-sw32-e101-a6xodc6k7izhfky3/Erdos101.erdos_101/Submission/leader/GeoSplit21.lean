import FormalConjecturesUtil

/-! A geometric sign split for 2+2 marked lines in two narrow, separated slabs. -/

namespace Erdos101.GeoSplit

/-- A vertex may be a labeled copy of a point. `pt e k j` is vertex number `j`
    on side `k` of edge `e`, where `false` is the left side. -/
structure System (V E : Type*) where
  side : V → Bool
  x : V → ℝ
  y : V → ℝ
  pt : E → Bool → Bool → V
  slope : E → ℝ
  intercept : E → ℝ
  markSide : ∀ e k j, side (pt e k j) = k
  markY : ∀ e k j, y (pt e k j) = slope e * x (pt e k j) + intercept e
  markOrder : ∀ e k, x (pt e k false) < x (pt e k true)

namespace System

variable {V E : Type*} (S : System V E)

/-- The actual gap may be used for `g`; widths at most half the gap then imply
    the convenient factor-two upper bound on transverse separations. -/
structure Slabs (g width : ℝ) : Prop where
  pos : 0 < g
  nonneg : 0 ≤ width
  near : ∀ u v, S.side u = S.side v → |S.x u - S.x v| ≤ width
  far : ∀ u v, S.side u = false → S.side v = true →
    g ≤ S.x v - S.x u ∧ S.x v - S.x u ≤ 2 * g

/-- A walk uses the two vertices of one color on a marked line at each step. -/
inductive Walk : ℕ → V → V → Prop where
  | refl (v : V) : Walk 0 v v
  | append {u n} (e : E) (k j j' : Bool) : Walk n u (S.pt e k j) →
      Walk (n+1) u (S.pt e k j')























end System
end Erdos101.GeoSplit
