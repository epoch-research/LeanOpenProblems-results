import Submission.Window
import Submission.BuildStage
import Submission.BuildTargets
import Submission.BuildGroups
import Submission.Wedges
import Submission.Pairs

/-!
# The two-child reduction

Compress pairs in the cleaned body, lift its partition through the remaining reserve,
and add back the wedge cycles. The band pays for both the bill and the vertices of the
upper child in the critical-graph score.
-/
namespace EG

private lemma common_after_use (R U : ES) (Z : VS) (x y : ℕ) :
    (Lift.common R Z x y).card ≤ (Lift.common (R \ U) Z x y).card + deg U x + deg U y := by
  let Fx := Z.filter fun z ↦ s(x,z) ∈ U
  let Fy := Z.filter fun z ↦ s(y,z) ∈ U
  have hs : Lift.common R Z x y ⊆ (Lift.common (R \ U) Z x y ∪ Fx) ∪ Fy := by
    intro z hz
    obtain ⟨hz,hx,hy⟩ := Finset.mem_filter.mp hz
    by_cases h₁ : s(x,z) ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h₁⟩))
    by_cases h₂ : s(y,z) ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h₂⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hz,Finset.mem_sdiff.mpr ⟨hx,h₁⟩,Finset.mem_sdiff.mpr ⟨hy,h₂⟩⟩))
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hi := Finset.card_union_le (Lift.common (R \ U) Z x y) Fx
  have hx : Fx.card ≤ deg U x := Lift.blocked_le ..
  have hy : Fy.card ≤ deg U y := Lift.blocked_le ..
  omega

/-- Wedge cleanup and partition lifting use disjoint parts of the same reserve. -/
private lemma restore {B B' R U V : ES} (hsub : B' ⊆ B) (hBR : Disjoint B R)
    (hu : U ⊆ R) (hv : V ⊆ R \ U) :
    cost (B ∪ (U ∪ V)) ≤ cost ((B \ B') ∪ U) + cost (B' ∪ V) := by
  have hd : Disjoint ((B \ B') ∪ U) (B' ∪ V) := by
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    rcases Finset.mem_union.mp he₁ with he | he <;> rcases Finset.mem_union.mp he₂ with hf | hf
    · exact (Finset.mem_sdiff.mp he).2 hf
    · exact Finset.disjoint_left.mp hBR (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp (hv hf)).1
    · exact Finset.disjoint_left.mp hBR (hsub hf) (hu he)
    · exact (Finset.mem_sdiff.mp (hv hf)).2 he
  have cover : ((B \ B') ∪ U) ∪ (B' ∪ V) = B ∪ (U ∪ V) := by
    ext e; have h := @hsub e
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  exact cover ▸ cost_union hd

private theorem group_contradiction {S : VS} {E : ES} {K q A : ℝ} (crit : Critical K S E)
    (W : Window S E q) (G : Grouped W A) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hq : max 1 (Real.exp 2) ≤ q) (hbig : 8*(A+5)*bandC ≤ K) : False := by
  let X := G.groups.biUnion id
  have hXB : X ⊆ W.B := G.locations.trans Finset.sdiff_subset
  have hXT := hXB.trans W.b_sub
  have hXZ : Disjoint X G.Z := Finset.disjoint_left.mpr fun _ hx ↦ (Finset.mem_sdiff.mp (G.locations hx)).2
  obtain ⟨B',U,c⟩ := G.wedge_cleanup
  have hb' := c.body.trans G.body_sub
  have v' := W.valid.edge_subset hb'
  have dc : ∀ x ∈ X, deg B' x ≤ G.D := fun x hx ↦ (deg_mono c.body x).trans (G.bounded x hx)
  obtain ⟨π,T,O,Pp,t,pc⟩ := pair_compression v' G.disjoint_groups rfl (hXT.trans W.t_sub) G.big dc c.thin
  let F := B'.image (Sym2.map π)
  have hload (x) (hx : x ∈ X) : deg U x ≤ G.D :=
    (c.load x hx).trans ((deg_mono Finset.sdiff_subset x).trans (G.bounded x hx))
  obtain ⟨V,hV,hlift⟩ := lift_cost (R := G.reserve \ U) (G.separated.mono c.body Finset.sdiff_subset)
    (G.cleared.mono_left (verts_mono c.body)) hXZ pc.edge_inj dc (by
      intro x hx y hy ne eq
      obtain ⟨g,hg,hxg,hyg⟩ := pc.collision x hx y hy ne eq
      have hgX : g ⊆ X := Finset.subset_biUnion_of_mem id hg
      refine ⟨hgX hxg,hgX hyg,?_⟩
      have h₁ := G.compatible g hg x hxg y hyg ne
      have h₂ := common_after_use G.reserve U G.Z x y
      have h₃ := hload x (hgX hxg); have h₄ := hload y (hgX hyg)
      omega)
  have hp := G.pay (U ∪ V) (Finset.union_subset c.reserve (hV.trans Finset.sdiff_subset))
  have hr := restore c.body G.separated c.reserve hV
  have hf : cost (G.body ∪ (U ∪ V)) ≤ cost F + 5*X.card := by
    have := c.price
    change cost (B' ∪ V) ≤ cost F + X.card at hlift
    change cost ((G.body \ B') ∪ U) ≤ 4*X.card at this
    omega
  have hf' : (cost (G.body ∪ (U ∪ V)) : ℝ) ≤ cost F + 5*(X.card:ℝ) := by exact_mod_cast hf
  have hsize : (X.card:ℝ) ≤ W.T.card := by exact_mod_cast Finset.card_le_card hXT
  have hcost : (cost E:ℝ) ≤ cost F + (cost W.upper:ℝ) + (A+5)*W.T.card := by
    linarith only [hp, hf', hsize]
  -- The cost bound of a critical graph is already available at both smaller orders.
  have hb : (W.B.card:ℝ) ≤ 6*t := by
    exact_mod_cast (show W.B.card ≤ 6*t by
      have h₁ : W.B.card ≤ 2*X.card := G.many; have h₂ : X.card ≤ 3*t := pc.compressed; omega)
  have hpos : (0:ℝ) < W.B.card := by exact_mod_cast W.b_pos
  have hbS : (W.B.card:ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (W.b_sub.trans W.t_sub)
  have hHt : (W.H.card:ℝ) ≤ t := by linarith only [W.high_small, hb, hpos]
  have ht : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith only [hpos, hb])
  have hltT : T.card < S.card := by have := pc.order; omega
  have hltH : W.H.card < S.card := by
    exact_mod_cast (show (W.H.card:ℝ) < S.card by linarith only [W.high_small,hpos,hbS])
  have hq₁ : 1 ≤ q := (le_max_left ..).trans hq
  have heq : Real.exp 2 - Real.exp 1 ≤ q^1000 := calc
    _ ≤ Real.exp 2 := sub_le_self _ (Real.exp_pos _).le
    _ ≤ q := (le_max_right ..).trans hq
    _ = q^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hq₁ (by decide)
  have hscore := P_shrink_pairs (E := E) (F := F) (G := W.upper) pc.order
    (Nat.cast_le.mp hHt) pc.ordinary_child pc.ordinary_parent
    (fun x hx ↦ (pc.ordinary_degree x hx).trans (deg_mono hb' x)) pc.proxies pc.paired_retired
    pc.paired_many (fun x hx ↦ half_le_h (heq.trans (W.high_deg x (hXB (pc.paired_sub hx)))))
  apply crit.no_paid_children (bill := (A+5)*W.T.card) (gap := (W.B.card:ℝ)/8) hK pc.valid W.high_valid hltT hltH hcost
  · linarith only [hscore,hb,W.high_small,hpos]
  · calc
      (A+5)*W.T.card ≤ (A+5)*(bandC*W.B.card) := mul_le_mul_of_nonneg_left W.tail (by linarith only [hA])
      _ = (8*(A+5)*bandC)*((W.B.card:ℝ)/8) := by ring
      _ ≤ K*((W.B.card:ℝ)/8) := mul_le_mul_of_nonneg_right hbig (by positivity)

/-- Uniform linear partition bound on concrete finite loopless edge sets. -/
theorem linear_bound : ∃ c : ℝ, ∀ S E, Valid S E → (cost E : ℝ) ≤ c * S.card := by
  classical
  by_contra fail
  obtain ⟨A₁,Q₁,hA₁,stage⟩ := buildStage
  obtain ⟨A,Q₂,hA,targets⟩ := buildTargets A₁ hA₁
  obtain ⟨Q₃,groups⟩ := buildGroups
  let Q := max (max Q₁ Q₂) (max Q₃ (max 1 (Real.exp 2)))
  obtain ⟨K₀,win⟩ := critical_window Q
  let K := max K₀ (max 0 (8*(A+5)*bandC))
  have hK : 0 ≤ K := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨S,E,hc⟩ := exists_critical_of_no_linear_bound fail K hK
  obtain ⟨q,hq,⟨W⟩⟩ := win (le_max_left ..) hc
  have hq₁ : Q₁ ≤ q := (le_max_left ..).trans ((le_max_left ..).trans hq)
  have hq₂ : Q₂ ≤ q := (le_max_right ..).trans ((le_max_left ..).trans hq)
  have hq₃ : Q₃ ≤ q := (le_max_left ..).trans ((le_max_right ..).trans hq)
  have hq₄ : max 1 (Real.exp 2) ≤ q := (le_max_right ..).trans ((le_max_right ..).trans hq)
  obtain ⟨st⟩ := stage hq₁ W
  obtain ⟨tg⟩ := targets hq₂ W st
  obtain ⟨G⟩ := groups hq₃ W tg
  exact group_contradiction hc W G hK hA hq₄ ((le_max_right ..).trans (le_max_right ..))

end EG
