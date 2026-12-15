import Submission.ZoneScene
/-! # Contradiction at an extremal edge -/
noncomputable section
namespace Erdos1083
open Module Filter

variable {I E : Type} [Fintype I] {Q : LinearMap.BilinForm ℝ (I → ℝ)}
    {α β : E → Plane I ℝ} {d a b : ℕ} {U : Ultrafilter ℕ} {s : ℕ → Finset E}
    {V : Ultrafilter (ℕ × E)} {L : ℕ → ℝ} {ε : ℝ} {g : ℕ → Plane I ℝ → I × I → ℝ}

theorem GenericEdge.turn (h : GenericEdge U s (pairFun α β g g) V) :
    GenericEdge U s (pairFun β α g g) V := by
  refine ⟨h.toWide,fun W hw => ?_⟩
  simp only [dg,vals_pairFun,Finset.union_comm (lab _ β g)]
  simpa only [dg,vals_pairFun] using h.minimal W hw

private lemma scene_false (r : Scene Q α β U s V d a b) (ex : Extremal α β U s L a b ε)
    (gen : GenericEdge U s (pairFun α β g g) V)
    (h : Trial (base V) (sform V Q) (up V α) (up V β) (lab V α g) (lab V β g) d a b)
    (hn : ¬up V β ≤ up V α)
    (n : Narrow (base V) (sform V Q) (up V α) (up V β) a b) : False := by
  obtain ⟨M,hM,hi,hd⟩ := r.space.fixed V
  by_cases hX : IsoPlane (sform V Q) (up V α)
  · exact h.null_conflict hM hi hd hn n hX
  obtain ⟨G,H,t⟩ := h.ridge n hX
  obtain ⟨W,hW,dH,eH,dG,eG,nd,v,hv,hv'⟩ := t.hard (euclid_star V) hM hi hd
  have stage : Stage (sform V Q) G H W (up V α) (up V β) d a b :=
    ⟨t.gx.2.1,t.hy.2.1,t.hg,t.gdim,t.hdim,hX,t.iso,dH,eH,dG,eG,nd⟩
  have ha := h.ha
  have hb := h.hb
  have m : Move α β U s V (a+b-1) 0 (a+b-2) := by
    rcases lt_or_gt_of_ne hv' with h'|h'
    · exact r.zone t.ab t.gx.1 t.hy.1 hW stage hv h'
    · apply r.neg.zone t.ab t.gx.1 t.hy.1 hW (by rw [sform_neg]; exact stage.neg) hv
      rw [sform_neg,LinearMap.neg_apply,LinearMap.neg_apply]; exact neg_neg_of_pos h'
  have hy := t.yrk
  have hcond := t.joint
  rw [rk_union,t.xrk] at hcond
  have m' := gen.move (lab V β g)
    (fun z hz => le_acl _ (mem_adj (Finset.mem_union_right _ hz)))
    (show rk (adj (base V) (lab V α g)) (lab V β g) ≤ a+b-2 by omega)
    ((rk_zero.mpr (fun _ hz => le_acl _ (mem_adj hz))).le)
  rw [show rk (base V) (lab V β g) = 1 + (a+b-2) by omega] at m'
  rw [show a+b-1 = 1 + (a+b-2) by omega] at m
  apply ex.ban_mix r.edge ha hb m m' (by decide) (by decide)
  rw [mul_one,mul_one,← add_mul,show a-1+(b-1) = a+b-2 by omega]

/-- The finite hypotheses required at a generic edge. -/
def Proper (Q : LinearMap.BilinForm ℝ (I → ℝ)) (d a b : ℕ) (X Y : Plane I ℝ) :=
  Label Q X (d-a) ∧ Label Q Y (d-b) ∧ Perp Q X Y ∧ ¬X ≤ Y ∧ ¬Y ≤ X

/-- No sequence with regular recursive estimates, proper edges and no
positive-density complete bipartite band can be extremal. -/
theorem defeat (sp : Split Q d) (ha : 2 ≤ a) (hb : 2 ≤ b) (had : a ≤ d) (hbd : b ≤ d)
    (ex : Extremal α β U s L a b ε)
    (ok : ∀ᶠ n in (U : Filter ℕ), ∀ e ∈ s n, Proper Q d a b (α e) (β e))
    (no : ∀ V, Wide U s V → ¬Perp (sform V Q) (hull (base V) (up V α))
      (hull (base V) (up V β))) : False := by
  obtain ⟨g,hg⟩ := ul_code I
  let f := fun _ : ℕ => g
  have hs := ex.size.mono fun _ h => h.1
  obtain ⟨V,gen⟩ := exists_generic U s hs (pairFun α β f f)
  have valid (W : Ultrafilter (ℕ × E)) (hw : Wide U s W) :
      ∀ᶠ j in (W : Filter (ℕ × E)), Proper Q d a b (α j.2) (β j.2) :=
    ((hw.eventually ok).and hw.support).mono fun _ hj => hj.1 _ hj.2
  have tr (W : Ultrafilter (ℕ × E)) (gw : GenericEdge U s (pairFun α β f f) W) :
      Trial (base W) (sform W Q) (up W α) (up W β) (lab W α f) (lab W β f) d a b := by
    have h := valid W gw.toWide
    exact ⟨sp.dim, sendB_nd (realEmb W) sp.nd,sendB_symm (realEmb W) sp.sym,
      sform_over W Q,base_acl W,base_uncountable W,ha,hb,had,hbd,
      ul_label (h.mono fun _ hj => hj.1),ul_label (h.mono fun _ hj => hj.2.1),
      (ul_perp ..).mpr (h.mono fun _ hj => hj.2.2.1),no W gw.toWide,
      (hg W α _).mpr (fun _ hz => mem_adj hz),(hg W β _).mpr (fun _ hz => mem_adj hz),
      (fun G _ => (hg W α G).mp),(fun G _ => (hg W β G).mp),gw.pressure ex ha hb⟩
  have scene : Scene Q α β U s V d a b := by
    obtain ⟨S,hS,h⟩ := gen.stable
    exact ⟨sp,hs,gen.toWide,S,hS,fun W hw he => ⟨_,_,tr W (h W hw he)⟩⟩
  have h := tr V gen
  have live := valid V gen.toWide
  rcases h.classify with n|n
  · exact scene_false scene ex gen h (mt (ul_le ..).mp (Ultrafilter.eventually_not.mp
      (live.mono fun _ hj => hj.2.2.2.2))) n
  · exact scene_false scene.swap ex.swap gen.turn h.swap (mt (ul_le ..).mp
      (Ultrafilter.eventually_not.mp (live.mono fun _ hj => hj.2.2.2.1))) n

end Erdos1083
