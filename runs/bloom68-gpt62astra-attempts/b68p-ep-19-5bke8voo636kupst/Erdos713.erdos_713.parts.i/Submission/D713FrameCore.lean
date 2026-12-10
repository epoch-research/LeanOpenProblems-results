import Submission.D713FrameCount

/-! Extract the incidence geometry of a clean ordered quadrangle. The only
finite checks below concern the three perfect matchings of four indices. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open Finset SimpleGraph Function
set_option maxSynthPendingDepth 24
set_option synthInstance.maxSize 4096
noncomputable section

/-- Index the six sides in the order of `D713.side`. -/
def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
def wings : Fin 3 → Fin 6 × Fin 6 := ![(0,1),(2,3),(4,5)]
abbrev EndPt (j : Fin 6) (i : Fin 4) := i = (ends j).1 ∨ i = (ends j).2
abbrev Wing (z : Fin 3) (j : Fin 6) := j = (wings z).1 ∨ j = (wings z).2
abbrev Four (a b c d : Fin 4) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

variable {V : Type*} {G : SimpleGraph V} {q : Quad V}
structure Core (G : SimpleGraph V) (q : Quad V) where
  l : Fin 6 → V
  x : Fin 3 → V
  arm : ∀ {j i}, EndPt j i → G.Adj (q i) (l j)
  meet : ∀ {z j}, Wing z j → G.Adj (x z) (l j)
  inj : Injective l
  qq : ∀ {i k}, i ≠ k → OK G (q i) (q k)
  qx : ∀ i z, OK G (q i) (x z)
  xx : ∀ {z w}, z ≠ w → OK G (x z) (x w)

private theorem perm4 {a b c d : Fin 4} (h : Four a b c d) : Bijective ![a,b,c,d] := by
  apply Finite.injective_iff_bijective.mp
  intro i k; fin_cases i <;> fin_cases k <;> simp_all [Four,ne_comm]

theorem core_exists [Fintype V] {D : ℕ} (M : Lists G D) (sf : SquareFree G) (hq : q ∉ junk M) : Nonempty (Core G q) := by
  have rules {a b c d} (h : Four a b c d) : Rules G (q a) (q b) (q c) (q d) :=
    clean_rules M sf hq _ (perm4 h)
  have qq {i k : Fin 4} (ne : i ≠ k) : OK G (q i) (q k) := by
    obtain ⟨c,d,h⟩ := (show ∀ i k : Fin 4, i ≠ k → ∃ c d, Four i k c d by decide) i k ne
    exact (rules h).pair
  have off {i k t : Fin 4} (ne : i ≠ k) (ht : t ≠ i ∧ t ≠ k) {l} (hl : Join G (q i) (q k) l) : ¬G.Adj (q t) l := by
    obtain ⟨d,h⟩ := (show ∀ i k t : Fin 4, i ≠ k → t ≠ i ∧ t ≠ k → ∃ d, Four i k t d by decide) i k t ne ht
    exact (rules h).off hl
  let l (j : Fin 6) := J G (q (ends j).1) (q (ends j).2)
  have ene := (show ∀ j, (ends j).1 ≠ (ends j).2 by decide)
  have hl (j) : Join G (q (ends j).1) (q (ends j).2) (l j) := flags (qq (ene j))
  have arm {j i} (h : EndPt j i) : G.Adj (q i) (l j) := h.elim (fun e ↦ e ▸ (hl j).1) (fun e ↦ e ▸ (hl j).2)
  have away {j i} (h : ¬ EndPt j i) : ¬ G.Adj (q i) (l j) := off (ene j) (not_or.mp h) (hl j)
  have inj : Injective l := by
    intro j k e; by_contra ne
    obtain ⟨i,hi,hn⟩ := (show ∀ j k, j ≠ k → ∃ i, EndPt j i ∧ ¬ EndPt k i by decide) j k ne
    exact away hn (e ▸ arm hi)
  let x (z : Fin 3) := J G (l (wings z).1) (l (wings z).2)
  have opp (z) : OK G (l (wings z).1) (l (wings z).2) := by
    have p := (show ∀ z, Four (ends (wings z).1).1 (ends (wings z).1).2 (ends (wings z).2).1 (ends (wings z).2).2 by decide) z
    exact (rules p).opp (hl _) (hl _)
  have hx (z) : Join G (l (wings z).1) (l (wings z).2) (x z) := flags (opp z)
  have meet {z j} (h : Wing z j) : G.Adj (x z) (l j) := h.elim (fun e ↦ e ▸ (hx z).1.symm) (fun e ↦ e ▸ (hx z).2.symm)
  have mix (i z) : OK G (q i) (x z) := by
    obtain ⟨j,k,b,hj,hk,hi,hb,hn,p⟩ := (show ∀ i z, ∃ j k b, Wing z j ∧ Wing z k ∧
      EndPt j i ∧ EndPt j b ∧ ¬ EndPt k i ∧ Four i b (ends k).1 (ends k).2 by decide) i z
    exact (rules p).mix ⟨arm hi,arm hb⟩ (hl k) ⟨(meet hj).symm,(meet hk).symm⟩ (fun e ↦ away hn (e ▸ meet hk))
  refine ⟨⟨l,x,@arm,@meet,inj,@qq,mix,?_⟩⟩
  intro z w ne
  have part := (show ∀ z w, z ≠ w → ∃ a b c d, Four a b c d ∧ EndPt (wings z).1 a ∧ EndPt (wings z).1 b ∧
    EndPt (wings z).2 c ∧ EndPt (wings z).2 d ∧ EndPt (wings w).1 a ∧ EndPt (wings w).1 c ∧
    EndPt (wings w).2 b ∧ EndPt (wings w).2 d by decide) z w ne
  obtain ⟨a,b,c,d,p,ra,rb,uc,ud,sa,sc,vb,vd⟩ := part
  obtain ⟨h1,h2,h3,h4⟩ := (show ∀ z w, z ≠ w → (wings z).1 ≠ (wings w).1 ∧ (wings z).1 ≠ (wings w).2 ∧
      (wings z).2 ≠ (wings w).1 ∧ (wings z).2 ≠ (wings w).2 by decide) z w ne
  exact (rules p).cross ⟨arm ra,arm rb⟩ ⟨arm uc,arm ud⟩ ⟨arm sa,arm sc⟩ ⟨arm vb,arm vd⟩
    (hx z) (hx w) (inj.ne h1) (inj.ne h2) (inj.ne h3) (inj.ne h4)

variable (C : Core G q)
/-- A side contains only its designated diagonal point: otherwise a cross
intersection equals both that point and a corner. -/
theorem Core.off (sf : SquareFree G) {z j} (h : ¬ Wing z j) : ¬ G.Adj (C.x z) (C.l j) := by
  intro ha
  obtain ⟨k,i,hk,hi,hj,nk⟩ := (show ∀ z j, ¬ Wing z j → ∃ k i, Wing z k ∧ EndPt k i ∧ EndPt j i ∧ k ≠ j by decide) z j h
  exact (C.qx i z).1 (sf (C.inj.ne nk) (C.arm hi).symm (C.arm hj).symm (C.meet hk).symm ha.symm)

/-- Any join of two diagonal points is distinct from every side. -/
theorem Core.not_side (sf : SquareFree G) {z w : Fin 3} (ne : z ≠ w) {b : V} (hb : Join G (C.x z) (C.x w) b)
    (j : Fin 6) : C.l j ≠ b := by
  intro e
  rcases (show ∀ z w : Fin 3, z ≠ w → ∀ j, ¬Wing z j ∨ ¬Wing w j by decide) z w ne j with hz|hw
  · exact C.off sf hz (e ▸ hb.1)
  · exact C.off sf hw (e ▸ hb.2)

end
end D713.Frame
