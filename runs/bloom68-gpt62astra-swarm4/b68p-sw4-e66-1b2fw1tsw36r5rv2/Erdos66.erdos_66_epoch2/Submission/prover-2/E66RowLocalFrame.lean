import Submission.E66RowLocal

/-! # Supply the row-local frame from just the native width budget

The two wrapper checks are at the incoming and outgoing widths of the **right round**.
There is no wrapper cap at every natural width, no shape-search witness and no
comparison-count assumption. At different rounds only the incoming width is used.
-/
noncomputable section
namespace E66RowLocal
open E66Calendar E66Layout E66Incidence E66PhysicalGraph

private inductive Grid (L R : Layout) (w : ℕ) : Prop where
  | matched (pos : 0<w) (overlay : Overlay L R w)
  | above {d : ℕ} (incoming : Incoming R w d) (sep : 2*L.half ≤ R.half) (width : ∀ e ∈ L.links, e.bits ≤ w)

private theorem single_zero {w u : ℕ} (hu : u < Mode.single.promotions) :
    Mode.single.snapshot w u = uniform w 1 (.refl _) := by
  change u<1 at hu; rw [show u=0 by omega,Mode.snapshot_zero]; rfl

/-- Keep the reference width in the already-known local comparison constructors
rather than asking a physical caller to guess a witness after `epochs`. -/
private theorem within_grid (m : Mode) {w u v : ℕ} (hw : 0<w) (huv : u ≤ v) :
    Grid (m.snapshot w u) (m.snapshot w v) w ∨ Grid (m.snapshot w u) (m.snapshot w v) (m.outWidth w) := by
  by_cases hv : v < m.promotions
  · have hu := huv.trans_lt hv
    cases m with
    | single => rw [single_zero hu,single_zero hv]; exact .inl (.matched hw (uniformIncoming hw _ (Incoming.uniform ..)))
    | merge d => rw [Mode.snapshot_mix w hu.le,Mode.snapshot_mix w hv.le]; exact .inr (.matched (by change 0<2*w; omega) (mergePair huv hv.le))
    | grow d => rw [Mode.snapshot_mix w hu.le,Mode.snapshot_mix w hv.le]; exact .inl (.matched hw (growPair huv hv.le))
  · rw [Mode.snapshot_sort w (by omega : m.promotions ≤ v),Mode.sortLayout]
    cases m with
    | merge d =>
      obtain ⟨_,⟨F⟩⟩ := merge_output_form (d := d) (w := w) (u := u)
      exact .inr (.matched (by change 0 < 2*w; omega) (adjacent (by omega : 0 < 2*w) F (Incoming.uniform ..)))
    | grow d =>
      obtain ⟨_,⟨F⟩⟩ := grow_output_form (d := d) (w := w) (u := u)
      exact .inl (.matched hw (adjacent hw F (Incoming.uniform ..)))
    | single =>
      by_cases hu : u < Mode.single.promotions
      · rw [single_zero hu]; exact .inl (.above (Incoming.wideSort ..) (by simp [Mode.outWidth,Mode.output,uniform]) (fun _ h => (uniform_width h).le))
      · rw [Mode.snapshot_sort w (by omega : Mode.single.promotions ≤ u),Mode.sortLayout]
        exact .inr (.matched (by change 0 < 2*w; omega) (uniformIncoming (by omega : 0<2*w) _ (Incoming.uniform ..)))

/-- In particular the shape/cohort supplier does not need to reconstruct an overlay
for `Pair.frame`. `base` and `out` are a two-width numerical check. -/
theorem Frame.of_ordered {P : SitePlan} (C : Shape) {s t U : ℕ}
    (hs : P.layout s = C.layout s) (ht : P.layout t = C.layout t) (ord : s ≤ t)
    (base : wrappers P (C.w (C.roundOf t)) ≤ U) (out : wrappers P (C.w (C.roundOf t+1)) ≤ U) :
    Frame P s t U := by
  suffices h : ∃ w, Grid (C.layout s) (C.layout t) w ∧ wrappers P w ≤ U by
    rw [← hs,← ht] at h; obtain ⟨w,g,wrap⟩ := h
    cases g with
    | matched pos gr => exact .matched pos gr wrap
    | above inc sep cap => exact .above inc wrap (hs ▸ C.layout_regular s) (ht ▸ C.layout_regular t) sep cap
  have rounds : C.roundOf s ≤ C.roundOf t := by
    by_contra! bad
    have h := ((C.roundOf_eq_iff t _).1 rfl).2
    have j := ((C.roundOf_eq_iff s _).1 rfl).1
    have k : C.first (C.roundOf t+1) ≤ C.first (C.roundOf s) := C.first_strictMono.monotone bad; omega
  rcases rounds.eq_or_lt with eq | diff
  · have h := (C.coordinates s).2; rw [eq] at h
    have v := (C.coordinates t).2
    have gu := within_grid (C.mode (C.roundOf t)) (C.w_pos (C.roundOf t)) (by omega : C.stepOf s ≤ C.stepOf t)
    change ∃ w, Grid (C.snapshot (C.roundOf s) (C.stepOf s)) (C.snapshot (C.roundOf t) (C.stepOf t)) w ∧ _
    rw [eq]; rcases gu with gu | gu
    · exact ⟨_,gu,base⟩
    · exact ⟨_,gu,(C.mode_axes _).2.2 ▸ out⟩
  · have above (sep : 2*(C.layout s).half ≤ (C.layout t).half) : Grid (C.layout s) (C.layout t) (C.w (C.roundOf t)) := by
      obtain ⟨inc⟩ := incoming (C.mode (C.roundOf t)) (C.w (C.roundOf t)) (C.stepOf t)
      refine .above inc sep ?_; intro e he
      rcases C.layout_width he with eq | eq <;> rw [eq] <;> exact C.w_monotone (by omega)
    refine ⟨C.w (C.roundOf t),?_,base⟩
    by_cases next : C.roundOf t = C.roundOf s+1
    · have hg := seam_grid C (C.roundOf s) (C.stepOf s) (C.stepOf t)
      rw [← next] at hg
      rcases hg with ⟨gr,_⟩ | sep
      · exact .matched (C.w_pos _) gr
      · exact above sep
    · exact above (above_of_gap C (by omega))

end E66RowLocal
