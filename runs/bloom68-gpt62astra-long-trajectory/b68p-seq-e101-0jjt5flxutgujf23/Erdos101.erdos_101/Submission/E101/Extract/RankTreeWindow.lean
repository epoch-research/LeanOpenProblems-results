import Submission.E101.Extract.RankTreeGeometry

/-! # Passing Jensen mesh tiles supply the local three-bank test

The local API addresses the southwest corner of `3S` in units of `h`,
whereas a `Node` addresses the southwest corner of `S` in units of `r`.
Here `q = 2^(m+2)` is divisible by four. We verify the origin, upper edges
and central half after scaling; in particular no clipped halo is used.
-/
namespace E101.RankTree
noncomputable section
open Finset RankBill RankLocal

def Placed (S : Node) : Prop := 0 < S.a.1 ∧ 0 < S.a.2

theorem placed_quarter (l : ℕ) (a : Addr) : Placed (Node.quarter l a) := by
  simp [Placed,Node.quarter]

theorem Placed.of_sub {Q S : Node} (hq : Placed Q) (hs : S.cells ⊆ Q.cells) : Placed S := by
  have f := Node.fits_of_cells hs
  exact ⟨Nat.pos_of_mul_pos_right ((Nat.mul_pos hq.1 Q.side_pos).trans_le f.xl),
    Nat.pos_of_mul_pos_right ((Nat.mul_pos hq.2 Q.side_pos).trans_le f.yl)⟩

def window (m : ℕ) (S : Node) : Window where
  a := ((S.a.1-1)*2^(m+2),(S.a.2-1)*2^(m+2))
  b := 2^m
  h := 2^(S.lev-(m+2))
  hb := Nat.two_pow_pos _
  hh := Nat.two_pow_pos _

theorem window_q (m : ℕ) (S : Node) : (window m S).q = 2^(m+2) := by
  simp [Window.q,window,pow_add,mul_comm]

private theorem window_origin {m : ℕ} {S : Node} (hp : Placed S) (room : m+2 ≤ S.lev) :
    let W := window m S
    W.q*W.h = S.side ∧ W.a.1*W.h+S.side = S.x ∧ W.a.2*W.h+S.side = S.y := by
  intro W
  have ep : 2^(m+2)*W.h = S.side := (side_mesh room (0,0)).symm
  have coord (i : ℕ) (hi : 0 < i) : (i-1)*2^(m+2)*W.h+S.side = i*S.side := by
    rw [mul_assoc,ep,← Nat.succ_mul,show (i-1).succ=i by omega]
  exact ⟨(congrArg (· * W.h) (window_q ..)).trans ep,coord _ hp.1,coord _ hp.2⟩

/-- All three windows agree in absolute *unit* coordinates. -/
theorem window_rects {m : ℕ} {S : Node} (hp : Placed S) (room : m+2 ≤ S.lev) :
    let W := window m S
    (W.S.scale W.h = S.rect) ∧ (W.triple.scale W.h = S.halo 1) ∧
      (W.central.scale W.h = central S (W.b*W.h)) ∧ S.side = 4*(W.b*W.h) := by
  intro W
  obtain ⟨eqr,ex,ey⟩ := window_origin hp room
  change W.q*W.h = S.side at eqr
  change W.a.1*W.h+S.side = S.x at ex
  change W.a.2*W.h+S.side = S.y at ey
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Window.S,Rect.center,Rect.scale,Rect.square,Node.rect,Rect.mk.injEq,add_mul,eqr]; omega
  · simp only [Window.triple,Rect.scale,Rect.square,Node.halo,Rect.mk.injEq,add_mul,mul_assoc,one_mul,eqr]; omega
  · simp only [Window.central,Window.S,Rect.center,Rect.scale,Rect.square,central,Rect.mk.injEq,add_mul,mul_assoc,eqr]; omega
  · rw [← eqr,Window.q,mul_assoc]

private theorem mesh_cells (m : ℕ) (S : Node) (a : Addr) :
    (mesh S (m+2) a).cells = (Rect.tile (window m S).h a).cells := by
  simp [Node.cells,Node.rect,Node.x,Node.y,Node.side,Rect.tile,Rect.scale,Rect.square,window,add_mul]

private theorem box_congr (G : Chart) {R T : Rect} {hx hy hx' hy'} (eqn : R = T) :
    G.box R hx hy = G.box T hx' hy' := by subst T; rfl

/-- No local witness, area or time bill is supplied here. They are derived
from the two Jensen tests, designated bit certificates, domination of the
forward-edge tariff, and RankLocal's uniform speed/mesh parameters. -/
theorem exposed_of_passes {G : Chart} {sites : Finset Addr} {w : Addr → ℝ} {m : ℕ} {S : Node}
    {d U V s : ℝ} (hs : ∀ z ∈ sites, G.Site z) (hp : Placed S) (room : m+2 ≤ S.lev)
    (pass : Passes (m+2) (siteBit sites) w d U S)
    (dom : ∀ z ∈ (S.halo 1).cells, (bill G.count z:ℝ) ≤ w z)
    (fine : Fine (window m S) d U) (speed : Speeds G V s) :
    let c := timeFraction V s (2^(m+2))
    Exposed G sites c (s*c^2/4) S := by
  intro c
  let W := window m S
  obtain ⟨square,triple,mid,side⟩ := window_rects hp room
  have hq : W.q = 2^(m+2) := window_q ..
  have test (a) (ha : a ∈ W.triple.cells) :
      d*(W.h:ℝ)^2 ≤ (Rect.tile W.h a).mass (siteBit sites) ∧ (Rect.tile W.h a).mass w ≤ U*(W.h:ℝ)^2 := by
    have hsub := Rect.tile_subset_scale ha W.h
    change (Rect.tile W.h a).cells ⊆ ((window m S).triple.scale (window m S).h).cells at hsub
    rw [triple,← mesh_cells m S a] at hsub
    have h := pass a hsub
    rw [mesh_cells] at h
    change d ≤ Jensen.mean (Rect.tile W.h a).cells (siteBit sites) ∧ Jensen.mean (Rect.tile W.h a).cells w ≤ U at h
    have hh : (0:ℝ) < W.h := Nat.cast_pos.mpr W.hh
    simpa only [Jensen.mean,Rect.card_tile,Nat.cast_pow,le_div_iff₀ (sq_pos_of_pos hh),
      div_le_iff₀ (sq_pos_of_pos hh),Rect.mass] using h
  have H : Pass G W sites d U := Pass.of_bills hs (fun a ha => (test a ha).1) (fun a ha => (test a ha).2)
    (fun z hz => dom z (triple ▸ hz))
  obtain ⟨p,z,u,h⟩ := H.local_witness fine speed
  have eqn : G.square W = box G S := box_congr G square
  have he := mem_occupied.mp h.early_mem
  have hl := mem_occupied.mp h.late_mem
  refine ⟨?_,W.b*W.h,side,p,he.2,z,hl.2,mid ▸ he.1,mid ▸ hl.1,h.forward,?_⟩
  · simpa only [hq,eqn,diam,c] using h.fatness speed
  · simpa only [hq,eqn,diam,c,time] using h.duration

end
end E101.RankTree
