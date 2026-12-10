import Submission.WireTransfer.JPTrial
import Submission.WireTransfer.TrialSelect
import Submission.WireExpand.GeoRoute
import Submission.WireMacro.Rarity
import Submission.WireTrialBudget
import Submission.WireHAssembly

/-! # Many ordinary anti-Fano frames force the single detoured star-wire

The small error tolerance is chosen *before* the incidence relation. All bounding
and supplying networks use the same original vertex labels on both shores.
-/
namespace Erdos713.WireFinite
open WT WireRouteConcat WireExpand
variable {P : Type*} [Fintype P] {q K0 K1 : ℕ} (G : WT.Plane P q) (H : SimpleGraph P)

private def WitnessGood (K0 K1 : ℕ) {R : P → P → Prop} (m : WGeo.Macro R) : Prop :=
  ∃ hd : WireMacro.DGood K0 m.d, WireMacro.LGood K0 K1 ⟨m, hd⟩

-- This uses only the production f321 declarations, not any optional client.
private theorem anchors (a : G.Trial) (hi : ∀ p, ¬G.I p p) (sel : G.Selected (WireMacro.InputOK K0 K1) a)
    (hI : G.I ≤ H.Adj) :
    ∃ J : JP.Joint G a.1 a.2.1 a.2.2.1 a.2.2.2,
      J.lookup.h = WT.Plane.Trial.h G a ∧ J.lookup.tip = WT.Plane.Trial.tip G a ∧
      (∀ s, WitnessGood K0 K1 (J.family.sec s)) ∧ WitnessGood K0 K1 J.family.term ∧
      WireAssembly.EndSpokes H (WireAssembly.ep J.reserve) ∧
      WireAssembly.Spokes H (WireAssembly.tip J.reserve) ∧ WireAssembly.Tail H J.reserve := by
  obtain ⟨hg, _, _, hu, ht, hterm, hsecs⟩ := sel
  let T := JP.trialLookup G a hu ht
  let good : WGeo.Macro G.I → Prop := fun m =>
    ∃ hd : WireMacro.DGood K0 m.d, WireMacro.LGood K0 K1 ⟨m, hd⟩
  have realize (i : WGeo.Input G.I) (ok : WireMacro.InputOK K0 K1 i) :
      ∃ m : WGeo.Macro G.I, m.input = i ∧ good m := by
    obtain ⟨m, em, hl⟩ := ok
    exact ⟨m.val, em, m.property, hl⟩
  obtain ⟨J, hlookup, hs, hshort⟩ := JP.exists_joint T hi hg (fun _ => good) good
    (fun s => realize (G.secInput a s) (hsecs s)) (realize (G.tipInput a ht) hterm)
  obtain ⟨hsp, htipSp, hkept, hfirst, hmiddle, hlast⟩ := J.host_flags H hI
  have eqslot : ∀ k, JP.liftSlot WT.diag k = WireAssembly.slot WireAssembly.term k := by decide
  refine ⟨J, hlookup ▸ rfl, hlookup ▸ rfl, hs, hshort, hsp, htipSp, ?_⟩
  constructor
  · intro i hi'
    change H.Adj (J.terminal (some i)) (J.endpoints (true, WireAssembly.slot WireAssembly.term (some i)))
    rw [← eqslot]
    exact hkept i hi'
  · exact hfirst
  · exact hmiddle
  · change H.Adj (J.pin true) (J.endpoints (true, WireAssembly.slot WireAssembly.term (some (some 2))))
    rw [← eqslot]
    exact hlast


section Routes
variable {P : Type*} {R : P → P → Prop} {H : SimpleGraph P}

variable [Fintype P] {q : ℕ} {G : WT.Plane P q} {F : WT.Frame G.I} {r U V : P}

-- Only existing route-supply theorems are applied. No new route proof.
private theorem routeArguments (J : JP.Joint G F r U V) (hI : G.I ≤ H.Adj)
    (hs : ∀ s, ∃ hd : WireMacro.DGood microBudget (J.family.sec s).d,
      WireMacro.LGood microBudget macroBudget ⟨J.family.sec s, hd⟩)
    (hshort : WireMacro.DGood microBudget J.family.term.d) :
    (∀ j : Fin 6, Private (WireAssembly.Step H) (WireGraph.span j.castSucc + 2) 239840010
      (WireAssembly.sub (WireAssembly.ep J.reserve) false j.castSucc)
      (WireAssembly.sub (WireAssembly.ep J.reserve) true j.castSucc)) ∧
    Private (WireAssembly.Step H) (WireGraph.numInternal WireAssembly.term) 15
      (WireAssembly.sub (WireAssembly.ep J.reserve) false WireAssembly.term) (WireAssembly.tip J.reserve) := by
  have hh : ∀ ⦃x y⦄, G.I x y → H.Adj x y := fun {_ _} h => hI _ _ h
  have es : ∀ (j : Fin 6) k, JP.liftSlot (JP.secIndex j) k = WireAssembly.slot j.castSucc k := by decide
  have et : ∀ k, JP.liftSlot WT.diag k = WireAssembly.slot WireAssembly.term k := by decide
  have length_sec : ∀ j : Fin 6, WireGraph.span j.castSucc + 2 = 7994001 := by decide
  constructor
  · intro j
    obtain ⟨hd, hl⟩ := hs j
    have route : Private (WireAssembly.Step H) 7994001 239840010
        (J.family.sec j).d.A.lab (J.family.sec j).B.lab := macro_private hh ⟨J.family.sec j, hd⟩ hl
    have eA : J.left ∘ JP.liftSlot (JP.secIndex j) = WireAssembly.sub (WireAssembly.ep J.reserve) false j.castSucc := by
      funext k; change J.left (JP.liftSlot (JP.secIndex j) k) = J.left (WireAssembly.slot j.castSucc k); rw [es]
    have eB : J.right ∘ JP.liftSlot (JP.secIndex j) = WireAssembly.sub (WireAssembly.ep J.reserve) true j.castSucc := by
      funext k; change J.right (JP.liftSlot (JP.secIndex j) k) = J.right (WireAssembly.slot j.castSucc k); rw [es]
    simpa only [length_sec, J.sec_A, J.sec_B, eA, eB] using route
  · have route : Private (WireAssembly.Step H) 3998 15 J.family.term.d.A.lab J.family.term.d.C.lab :=
      double_private hh J.family.term.d hshort (K := 15) (by decide)
    have eA : J.left ∘ JP.liftSlot WT.diag = WireAssembly.sub (WireAssembly.ep J.reserve) false WireAssembly.term := by
      funext k; change J.left (JP.liftSlot WT.diag k) = J.left (WireAssembly.slot WireAssembly.term k); rw [et]
    have eC : ⇑J.terminal = WireAssembly.tip J.reserve := rfl
    have etLen : WireGraph.numInternal WireAssembly.term = 3998 := rfl
    simpa only [etLen, J.term_A, J.term_C, eA, eC] using route


end Routes
/-- The selected frame, its shared projection, and both levels of private walks give
one actual (ordinary injective and noninduced) graph copy, not seven separate flags. -/
theorem copy_of_selected {W : Type*} [Fintype W] {n : ℕ} (O : WT.Plane W n)
    (Γ : SimpleGraph W) (hI : O.I ≤ Γ.Adj) (a : O.Trial)
    (hs : O.Selected (WireMacro.InputOK microBudget macroBudget) a) :
    Nonempty (WireGraph.H.Copy Γ) := by
  obtain ⟨J,_,_,hl,hd,hs',_,ht⟩ := anchors O Γ a (fun v hv => (hI v v hv).ne rfl) hs hI
  obtain ⟨h,hpref⟩ := routeArguments J hI hl hd.choose
  exact WireAssembly.copyH_of_private J.reserve hs' h hpref ht

/-- At every large square order, an arbitrarily oriented incidence subrelation
of an ordinary graph with the specified order and near-complete pair coverage
forces a copy of `H` if it has positive normalized anti-Fano frame count. -/
theorem force_copy {c : ℝ} (hc : 0 < c) : ∃ δ > (0:ℝ), ∃ N : ℕ,
    ∀ {n : ℕ}, N ≤ n → ∀ {W : Type*} [Fintype W] (O : WT.Plane W n) (Γ : SimpleGraph W),
    O.I ≤ Γ.Adj → Fintype.card W = n^2 →
    c*(n:ℝ)^8 ≤ Nat.card (WT.Frame O.I) →
    (WT.Plane.missingPairs O.I : ℝ) + WT.Plane.missingPairs (WGeo.dual O.I) ≤ δ*(n:ℝ)^4 →
    Nonempty (WireGraph.H.Copy Γ) := by
  let C : ℝ := WireMacro.inputConstant microBudget macroBudget
  have hC : 0 ≤ C := Nat.cast_nonneg _
  obtain ⟨τ,hτ,N₀,gap⟩ := WT.Plane.tolerances hc
  obtain ⟨δ,hδ,_,N,hN₀,caps⟩ := WireTrialBudget.prior_choice hC 1 hτ N₀
  refine ⟨δ,hδ,N,?_⟩
  intro n hNq W inst O Γ hI hn hf hm
  obtain ⟨hq1,hgap⟩ := gap n (hN₀.trans hNq)
  have hN : Nat.card W ≤ n^2 := by simpa only [Nat.card_eq_fintype_card] using hn.le
  let R := O.I
  have hp : WGeo.DegreeBound R n := O.line_cap
  have hl : WGeo.DegreeBound (WGeo.dual R) n := O.point_cap
  have sf : WGeo.SquareFree R := by
    intro x y l k hxl hxk hyl hyk
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (O.line_unique hxy hxl hyl hxk hyk)
  have distinct_le (S : W → W → Prop) : WGeo.missingCount S ≤ WT.Plane.missingPairs S := by
    let A := {a : W × W | a.1 ≠ a.2 ∧ ¬ ∃ t, S a.1 t ∧ S a.2 t}
    let B := {a : W × W | ¬ ∃ t, S a.1 t ∧ S a.2 t}
    have hsub : A ⊆ B := fun _ ha => ha.2
    exact Nat.card_mono B.toFinite hsub
  have hratio := WireMacro.input_rare microBudget macroBudget hq1 hN hp hl sf
    (fun v hv => (hI v v hv).ne rfl)
  obtain ⟨_,hjp,hml,hbad⟩ := caps n hNq _ _ _ _
    (Nat.add_le_add (distinct_le R) (distinct_le (WGeo.dual R))) hm (by simpa only [one_div] using hratio)
  obtain ⟨a,ha⟩ := O.exists_selected_inputs hq1 hn (WireMacro.InputOK microBudget macroBudget) hf hτ.le hjp hml hbad hgap
  exact copy_of_selected O Γ hI a ha

end Erdos713.WireFinite
