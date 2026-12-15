import Submission.Balance

/-! A rank-four wedge either has independent outer vertices or produces a
balanced step after copying one side and conditioning on the carriers. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type}

def Sharp (W : World V) : Prop := ∀ {L t x : V}, W.G.Adj L x → W.G.Adj t x →
    W.d {L,t,x} = 4 → W.d {L,t} = 4

/-- The two incidences are tight. At the lower endpoint of the outer rank,
conditioning on L would make t and x independent with positive ranks. -/
private lemma wedge_bounds (W : World V) {L t x : V} (hL : W.G.Adj L x)
    (ht : W.G.Adj t x) (hr : W.d {L,t,x} = 4) :
    W.d {t} = 2 ∧ 3 < W.d {L,t} ∧ W.d {L,t} ≤ 4 := by
  have hs := W.poly.sm {L} {t} {x}
  have dx : W.d {x} = 2 := by
    dcalc [hs, hr, W.neighbor hL.symm, W.neighbor ht.symm, W.vertex x]
  have dLx : W.d {L,x} = 3 := by
    dcalc [hs, hr, dx, W.neighbor hL.symm, W.neighbor ht.symm]
  have dtx : W.d {t,x} = 3 := by
    dcalc [hs, hr, dx, W.neighbor hL.symm, W.neighbor ht.symm]
  have dL : W.d {L} = 2 := by dcalc [dLx, W.neighbor hL, W.vertex L]
  have dt : W.d {t} = 2 := by dcalc [dtx, W.neighbor ht, W.vertex t]
  have hlow : 3 ≤ W.d {L,t} := by dcalc [W.poly.sm {t} {x} {L}, hr, dL, dLx]
  refine ⟨dt, lt_of_le_of_ne hlow ?_, by dcalc [W.poly.sub {L} {t}, dL, dt]⟩
  intro he
  exact (W.room.relRoom {L}).avoid_rectangle ht (by dcalc [dLx,dL])
    (by dcalc [he,dL]) (by dcalc [hr,dLx,he,dL])

theorem wedge_reduction (W : World V)
    (hbal : ∀ {G : SimpleGraph V} {d : Finset V → ℝ} {L M x y t c : V} {P : Profile} {w : ℝ},
      Room G d → d {L,M} = 0 → L ≠ M → Balanced P w → CellStep G d L M P x y t c → False) :
    Sharp W := by
  intro L t x hL ht hr
  obtain ⟨dt,hlow,hupp⟩ := wedge_bounds W hL ht hr
  by_contra hbad
  obtain ⟨w,hLt⟩ : ∃ w : ℝ, W.d {L,t} = 4-w := ⟨4 - W.d {L,t}, by ring⟩
  have hw : 0 < w := by linarith only [lt_of_le_of_ne hupp hbad,hLt]
  have hsmall : w < 1 := by linarith only [hlow,hLt]

  -- Copy (L,x) over t. Freshness over {L,t} as well as over {L,t,x}
  -- ensures both branches have width w even with both carriers exposed.
  obtain ⟨f,hf⟩ := W.replicate {t} {L,x}
  have hM := hf.adj hL
  have hu : W.G.Adj t (f x) := hf.fix t (mem_singleton_self _) ▸ hf.adj ht
  have hMt : W.d {L,f L,t} = 6-2*w := by
    dcalc [hf.middle W.poly (C := {L,t}) {L} (by dsub) (by dsub),dt,hLt]
  have hMx : W.d {L,f L,t,x} = 6-w := by
    dcalc [hf.fresh1 L,dt,hLt,hr]
  have hMy : W.d {L,f L,t,f x} = 6-w := by
    dcalc [hf.middle W.poly (C := {L,t}) {L,x} (by dsub) (by dsub),dt,hLt,hr]
  have hne : L ≠ f L := by
    intro e
    rw [← e] at hMt
    dcalc [hMt,hLt,hsmall]

  let d := relD W.d {L,f L}
  have R : Room W.G d := W.room.relRoom {L,f L}
  have hz : d {L,f L} = 0 := by simp [d,relD]
  have ha : relD d {t} {x} = w := by unfold d; dcalc [hMx,hMt]
  have hb : relD d {t} {f x} = w := by unfold d; dcalc [hMy,hMt]
  have hm : 2-2*w ≤ d {t} := by
    unfold d
    dcalc [hMt,W.poly.add1 L {f L},W.vertex L,W.vertex (f L)]
  have hp : d {x} ≤ 1 := by
    unfold d
    dcalc [W.poly.dr1 x (A := {L}) (B := {L,f L}) (by dsub),W.neighbor hL]
  have hq : d {f x} ≤ 1 := by
    unfold d
    dcalc [W.poly.dr1 (f x) (A := {f L}) (B := {L,f L}) (by dsub),W.neighbor hM]

  -- The density inequality forces equality in all three bounds.
  have H := fork_density R hz hne hL hM ht hu ha hb hw hw
    (by linarith only [hp,hm,hsmall]) (by linarith only [hq,hm,hsmall])
  have px : d {x} = 1 := by linarith only [H,hp,hq,hm]
  have py : d {f x} = 1 := by linarith only [H,hp,hq,hm]
  have mt : d {t} = 2-2*w := by linarith only [H,hp,hq,hm]
  obtain ⟨u,c,l,r,S⟩ := fork_step R hz hL hM ht hu ha hb
  refine hbal (w := w) R hz hne ?_ S
  exact ⟨hw,hsmall,px,py,mt,px,rfl,rfl,rfl⟩

end EP713
