import Submission.Scratch.OccurrenceLayout12
import Submission.Palette18

/-! # From the grid law to the literal ordinary model
Uses the ordered physical palette (f639) and the actual `OrdinaryModel` record (f558).
All name, slot, edge and incidence statements hold strictly; the positive integral and the
finite replay certificate are for the very same layout and law. -/
noncomputable section
open Set Function MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid.Physical
variable {M : ℝ≥0} {N : Type*} {d : N → Stencil M} {h C : ℝ}

theorem palette_disjoint (P : Palette18.Palette) : Pairwise fun i j => Disjoint (P.B i) (P.B j) := by
  intro i j hij; apply Set.disjoint_left.mpr; intro m hi hj
  rcases lt_or_gt_of_ne hij with H|H
  · linarith [P.gap i j H m hi m hj,P.Δ_pos]
  · linarith [P.gap j i H m hj m hi,P.Δ_pos]

theorem edge_forth (hh : h ≠ 0) (v : Plane) {x : Space M} {c : Cell} (hc : c ∈ E d h x) (k : Fin 4) :
    edge (move h v x) (c - Phase.carry h v x.1) k = forth h v x (edge x c k) := by
  let c' := c - Phase.carry h v x.1
  have hbc : eventBack h v x c' = c := sub_add_cancel ..
  have hc' := (event_move_iff h v x c').mpr (hbc ▸ hc.2)
  have ha : edge x c k ∈ L d h x := ⟨hc.1,c,k,hc.2,rfl⟩
  let e := lineEquivalence h v x (equivalence_hull hc.1.1)
  have h₁ : line h (move h v x) (edge (move h v x) c' k) := ⟨c',k,hc',rfl⟩
  have h₂ := (forth_live hh v ha).2
  have H : lineBack h v x (edge (move h v x) c' k) = lineBack h v x (forth h v x (edge x c k)) := by
    rw [edge_move v x (equivalence_hull hc.1.1) hc' k,hbc,back_forth v ha]
  exact congrArg Subtype.val (e.injective (show e ⟨_,h₁⟩ = e ⟨_,h₂⟩ from Subtype.ext H))

section Bands
variable (P : Palette18.Palette) (hs : ∀ n e k, ((d n).line ((d n).edge e k)).1 ∈ P.B k)
include hs

theorem slope_band {x : Space M} {a : Occ} (ha : a ∈ L d h x) : (graph h x a).1 ∈ P.B a.2 :=
  bands_hull ha.1.1 P.B (fun k => (P.compact k).isClosed) hs a.1 a.2 (Bit.issued_rep (equivalence_hull ha.1.1) ha.2).1

theorem slot_of_edge (hh : h ≠ 0) {x : Space M} {c : Cell} (hc : c ∈ E d h x) (k : Fin 4) : (edge x c k).2 = k := by
  let a := edge x c k
  have ha : a ∈ L d h x := ⟨hc.1,c,k,hc.2,rfl⟩
  have hp := live_parent (equivalence_hull hc.1.1) (a := (c,k)) hc.2.1
  have H : slope x.2.1 (c,k) = (graph h x a).1 := congrArg Prod.fst (coeff_same hc.1.1 hh _ _ hc.2.1 hp.1 hp.2)
  have hk := bands_hull hc.1.1 P.B (fun j => (P.compact j).isClosed) hs c k hc.2.1
  exact not_ne_iff.mp fun hn => Set.disjoint_left.mp (palette_disjoint P hn) (slope_band P hs ha) (H ▸ hk)

theorem slot_forth (hh : h ≠ 0) (v : Plane) {x : Space M} {a : Occ} (ha : a ∈ L d h x) :
    (forth h v x a).2 = a.2 := by
  have hn := slope_band P hs (forth_live hh v ha); rw [graph_forth hh v ha] at hn
  exact not_ne_iff.mp fun he => Set.disjoint_left.mp (palette_disjoint P he) hn (slope_band P hs ha)
end Bands

theorem slab_number (hh : 0 < h) {x : Space M} (hx : Good d h x) (B : ℝ) :
    (((layout d hh).slab x B).card : ℝ≥0∞) = slabCount h B x := by
  have H : (↑((layout d hh).slab x B) : Set ℕ) = issue '' slab h B x := by
    ext i; rw [Finset.mem_coe,Ordinary29.Layout.mem_slab]
    constructor
    · rintro ⟨hi,hb⟩; exact ⟨readLine i,⟨(roster_mem.mp hi).1.2,hb⟩,live_recover hi⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨issue_mem.mpr ⟨hx,ha.1⟩,by change |(graph h x (readLine (issue a))).2| ≤ B; simpa using ha.2⟩
  rw [← Measure.count_apply_finset,H,Measure.count_injective_image issue_injective]; rfl

theorem cell_number (hh : 0 < h) {x : Space M} (hx : Good d h x) :
    (((layout d hh).cell x).card : ℝ≥0∞) = eventCount h x := by
  have H : (↑((layout d hh).cell x) : Set ℕ) = site '' unitEvents h x := by
    ext i; rw [Finset.mem_coe,Ordinary29.Layout.mem_cell]
    constructor
    · rintro ⟨he,hp⟩; exact ⟨site.symm i,⟨he.2,hp⟩,site.apply_symm_apply i⟩
    · rintro ⟨c,hc,rfl⟩; change site.symm (site c) ∈ E d h x ∧ point h x (site.symm (site c)) ∈ unitWindow
      rw [Equiv.symm_apply_apply]; exact ⟨⟨hx,hc.1⟩,hc.2⟩
  rw [← Measure.count_apply_finset,H,Measure.count_injective_image site.injective]; rfl

theorem layout_cap (hh : 0 < h) {x : Space M} (hc : (drawing h x).CapLift) : ((layout d hh).sample x).CapLift := by
  let f : (layout d hh).line x ↪ {a // line h x a} := ⟨fun i => ⟨readLine i,(roster_mem.mp i.prop).1.2⟩, by
    intro i j H; apply Subtype.ext
    exact (live_recover i.prop).symm.trans ((congrArg issue (congrArg Subtype.val H)).trans (live_recover j.prop))⟩
  let g : (layout d hh).event x ↪ {c // event h x c} := ⟨fun e => ⟨site.symm e,e.prop.2⟩,fun _ _ H => Subtype.ext (site.symm.injective (congrArg Subtype.val H))⟩
  apply hc.of_embedding f g (fun _ => rfl) (fun _ => rfl); intro e k; apply Subtype.ext; exact readLine_issue _

/-- No rank, ergodicity, tag-gaps or tangent assumption. The capped finite witnesses are not
cap constraints on the limiting (unperturbed) coefficients. -/
def ordinary (hh : 0 < h) {μ : Measure (Space M)} [IsProbabilityMeasure μ] (r : Result d h C μ)
    (P : Palette18.Palette) (hs : ∀ n e k, ((d n).line ((d n).edge e k)).1 ∈ P.B k)
    (sep : ∀ n, (d n).Separated h) : letI := action M hh.ne'; Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) μ := by
  letI := action M hh.ne'
  let D := layout d hh
  have gc := good_ae r
  have eqC : (fun x => (eventCount h x).toReal) =ᵐ[μ] fun x => ((D.cell x).card : ℝ) := by
    filter_upwards [gc] with x hx; rw [←cell_number hh hx,ENNReal.toReal_natCast]
  refine { layout := D, joint := measurable_move h, preserving := r.pmp, lineMove := lineNames d hh, eventMove := eventNames d hh,
           m_cov := ?_, b_cov := ?_, u_cov := fun _ _ _ _ => rfl, slot_cov := ?_, pos_cov := ?_, edge_cov := ?_,
           M := M, Δ := P.Δ, gap_pos := P.Δ_pos, bound := ?_, gap := ?_, simple := ?_, distinct_sites := ?_, types := ?_, meet := ?_,
           finite_first := ?_, integrable_cell := ?_, positive_cell := ?_, cap_liftable := r.cap_liftable.mono (fun _ => layout_cap hh) }
  · intro v x i hi; change (graph h (move h v x) (readLine (linePerm d hh.ne' v x i))).1 = _
    rw [readLine_move hh.ne' v hi,graph_forth hh.ne' v (roster_mem.mp hi).1]; rfl
  · intro v x i hi; change (graph h (move h v x) (readLine (linePerm d hh.ne' v x i))).2 = _
    rw [readLine_move hh.ne' v hi,graph_forth hh.ne' v (roster_mem.mp hi).1]; rfl
  · intro v x i hi; change (readLine (linePerm d hh.ne' v x i)).2 = _
    rw [readLine_move hh.ne' v hi]; exact slot_forth P hs hh.ne' v (roster_mem.mp hi).1
  · intro v x e _; change point h (move h v x) (site.symm (eventPerm h v x e)) = point h x (site.symm e) - v
    simp only [eventPerm_val,Equiv.symm_apply_apply,point_move hh.ne',Phase.observer_apply,eventBack,sub_add_cancel]
  · intro v x e he k; change issue (edge (move h v x) (site.symm (eventPerm h v x e)) k) = linePerm d hh.ne' v x (issue (edge x (site.symm e) k))
    have ha : edge x (site.symm e) k ∈ L d h x := ⟨he.1,site.symm e,k,he.2,rfl⟩
    rw [eventPerm_val,Equiv.symm_apply_apply,edge_forth hh.ne' v he k,linePerm_issue hh.ne' v ha]
  · intro x i _; exact abs_slope h x (readLine i)
  · intro x i hi j hj hij; exact P.gap _ _ hij _ (slope_band P hs (roster_mem.mp hi).1) _ (slope_band P hs (roster_mem.mp hj).1)
  · intro x i hi j hj H; have a := (roster_mem.mp hi).1; have b := (roster_mem.mp hj).1
    exact (live_recover hi).symm.trans ((congrArg issue (graph_injective hh.ne' a.1.1 a.2 b.2 H)).trans (live_recover hj))
  · intro x i hi j hj H; exact site.symm.injective (point_injective hh.ne' hh sep hi.1.1 hi.2 hj.2 H)
  · intro x e he k; change (readLine (issue (edge x (site.symm e) k))).2 = k; rw [readLine_issue]; exact slot_of_edge P hs hh.ne' he k
  · intro x e he k; change Ordinary29.OnLine (graph h x (readLine (issue (edge x (site.symm e) k)))) (point h x (site.symm e))
    rw [readLine_issue]; exact incident hh.ne' he.1.1 he.2 k
  · intro n; apply (integrable_toReal_of_lintegral_ne_top (measurable_slabCount h (n:ℝ)).aemeasurable ((r.first_moment n (Nat.cast_nonneg _)).trans_lt ENNReal.ofReal_lt_top).ne).congr
    filter_upwards [gc] with x hx; rw [←slab_number hh hx,ENNReal.toReal_natCast]
  · exact (integrable_toReal_of_lintegral_ne_top (measurable_eventCount h).aemeasurable r.finite_cell).congr eqC
  · rw [←integral_congr_ae eqC,integral_toReal (measurable_eventCount h).aemeasurable (ae_lt_top (measurable_eventCount h) r.finite_cell)]
    exact ENNReal.toReal_pos r.positive_cell.ne' r.finite_cell

end Erdos101.OccurrenceGrid.Physical
