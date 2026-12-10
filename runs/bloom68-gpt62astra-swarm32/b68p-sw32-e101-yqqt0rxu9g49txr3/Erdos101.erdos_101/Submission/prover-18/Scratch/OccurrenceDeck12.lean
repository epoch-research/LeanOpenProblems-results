import Submission.Scratch.OccurrenceOrdinary12
import Submission.PhysicalData18

/-! # Original normalized decks to one strict stationary ordinary layout
The finite pattern witness is an injection into ONE arbitrarily late true source on the
same convergent subsequence, with both directions of the edge/name test. Numerical
matching is simultaneous for all events and all (possibly extra) target line names. -/
noncomputable section
open Set Function MeasureTheory Filter Topology Classical
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid.Physical
variable {M : ℝ≥0} {d : ℕ → Stencil M} {h : ℝ}

/-- Does not identify labels by coefficient equality. In particular `S` may contain extra
seed lines not used in `F`; `F` need not be closed under incidence for the iff to hold. -/
def TrueReplay (D : Ordinary29.Layout (Space M)) (x : Space M) (d : ℕ → Stencil M) (φ : ℕ → ℕ) : Prop :=
  ∀ (t : ℕ) (S F : Finset ℕ), (∀ i ∈ S, i ∈ D.line x) → (∀ e ∈ F, e ∈ D.event x) → ∀ ε : ℝ, 0 < ε →
    ∃ j ≥ t, ∃ (v : Plane) (ls : S ↪ Fin (d (φ j)).n) (es : F ↪ Fin (d (φ j)).m),
      (∀ a, dist (rootLine v ((d (φ j)).line (ls a))) (D.m x a,D.b x a) < ε) ∧
      (∀ e, dist ((d (φ j)).point (es e)-v) (D.pos x e) < ε) ∧
      ∀ e k a, (d (φ j)).edge (es e) k = ls a ↔ D.edge x e k = a

theorem true_replay (hh : 0 < h) {φ : ℕ → ℕ} {x : Space M}
    (hx : ∀ t : ℕ, x.2.1 ∈ hull h (fun j => d (φ (j+t)))) : TrueReplay (layout d hh) x d φ := by
  intro t S F hS hF ε hε
  let S' := S.image readLine; let F' := F.image site.symm
  have hS' : ∀ a ∈ S', rep x.2.1 a := by
    rintro _ ha; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Bit.issued_rep (equivalence_hull (hx t)) (roster_mem.mp (hS i hi)).1.2
  have hF' : ∀ c ∈ F', live x.2.1 c := by
    rintro _ hc; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc; exact (hF i hi).2.1
  let u := Phase.originAt h x.1; let r := ε/(1+|u.1|)
  have hr : 0 < r := by dsimp [r]; positivity
  have hle : r ≤ ε := div_le_self hε.le (by linarith [abs_nonneg u.1])
  obtain ⟨j,v,ls,es,hl,he,hn⟩ := named_replay hh.ne' (hx t) S' F' hS' hF' hr
  let f : S ↪ S' := ⟨fun a => ⟨readLine a,Finset.mem_image_of_mem _ a.prop⟩, by
    intro i j H; apply Subtype.ext
    exact (live_recover (hS _ i.prop)).symm.trans ((congrArg issue (congrArg Subtype.val H)).trans (live_recover (hS _ j.prop)))⟩
  let g : F ↪ F' := ⟨fun a => ⟨site.symm a,Finset.mem_image_of_mem _ a.prop⟩,fun _ _ H => Subtype.ext (site.symm.injective (congrArg Subtype.val H))⟩
  refine ⟨j+t,Nat.le_add_left _ _,u+v,f.trans ls,g.trans es,?_,?_,?_⟩
  · intro a; have H := root_close u _ _ hr (hl (f a)); rw [rootLine_add] at H
    exact H.trans_le (by dsimp [r]; rw [mul_div_cancel₀ _ (by positivity)])
  · intro e; have H := (dist_sub_right ((d (φ (j+t))).point (es (g e))-v) (pos h x.2.1 (site.symm e)) u).trans_lt (he (g e))
    rw [sub_sub,add_comm v u] at H; exact H.trans_le hle
  · intro e k a
    apply (hn (g e) k (f a)).trans
    change edge x (site.symm e) k = readLine a ↔ issue (edge x (site.symm e) k) = a.val
    exact ⟨fun h => (congrArg issue h).trans (live_recover (hS _ a.prop)),fun h => (readLine_issue _).symm.trans (congrArg readLine h)⟩

/-- The output pins a full-plane f558 model, the class-preserving finite approximation,
its physical/readout law, the actual palette and the a.e. numerical source replay together. -/
def Delivered (d : ℕ → Stencil M) (R : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (C : ℝ) (P : Palette18.Palette) : Prop :=
  letI := action M hh.ne'
  ∃ (ν : ProbabilityMeasure (Book M)) (φ : ℕ → ℕ) (O : Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) (law (ν : Measure (Book M)))),
    StrictMono φ ∧ Tendsto (fun n => gridLaw (R (φ n)) h ((d (φ n)).pack h)) atTop (𝓝 ν) ∧
    O.layout = layout d hh ∧ O.M = M ∧ O.Δ = P.Δ ∧ Result d h C (law (ν : Measure (Book M))) ∧
    (∀ x i, i ∈ O.layout.line x ↔ ∃ e ∈ O.layout.event x, ∃ k, O.layout.edge x e k = i) ∧
    (∀ x i, i ∈ O.layout.line x → O.layout.m x i ∈ P.B (O.layout.slot x i)) ∧
    ∀ᵐ x ∂law (ν : Measure (Book M)), TrueReplay O.layout x d φ

theorem extract_ordinary {C κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hR : ∀ n, 0 < R n) (d : ℕ → Stencil M) (hN : ∀ n, ((d n).n:ℝ) ≤ C*R n) (hE : ∀ n, κ*(R n)^2 ≤ (d n).m)
    (sep : ∀ n, (d n).Separated h) (hin : ∀ n e, (d n).point e ∈ StationaryFiniteAPI9.ClassicRect.square (R n-h) 0)
    (P : Palette18.Palette) (hs : ∀ n e k, ((d n).line ((d n).edge e k)).1 ∈ P.B k)
    (hlin : ∀ n, Injective (d n).line) (hcap : ∀ n, Ordinary29.DualCap Finset.univ (d n).line) : Delivered d R hh C P := by
  obtain ⟨ν,φ,hφ,hl,ht,r⟩ := extract_simple_subsequence hh hκ hr hR d hN hE sep hin P.B (fun i => (P.compact i).isClosed) (palette_disjoint P) hs hlin hcap
  exact ⟨ν,φ,ordinary hh r P hs sep,hφ,hl,rfl,rfl,rfl,r,roster_iff_used hh,fun _ _ hi => slope_band P hs (roster_mem.mp hi).1,ht.mono fun _ => true_replay hh⟩

def slopeBound (P : Palette18.Palette) : ℝ≥0 := ⟨P.M,P.M_nonneg⟩

/-- Uses the actual f342 `FourEvent` constructor and the original f645 labels. -/
def ofDeck {P : Palette18.Palette} {R C κ s : ℝ} (D : PhysicalData18.Deck P R C κ s) : Stencil (slopeBound P) :=
  Stencil.ofFour D.line (fun e => ⟨D.pos e,D.slot e,D.slot_inj e,D.on_slot e⟩) (fun e k => P.bound k _ (D.bands e k))

/-- Consumer for the literal normalized physical finite decks; no limit/tagged-frame input,
extra cap transfer, enumeration, averaging, or thinning hypotheses. -/
theorem deck_to_ordinary {P : Palette18.Palette} {C κ s : ℝ} {R : ℕ → ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop) (D : ∀ n, PhysicalData18.Deck P (R n) C κ s) :
    Delivered (fun n => ofDeck (D n)) R (show 0 < s/3 by positivity) C P := by
  apply extract_ordinary _ hκ hr hR (fun n => ofDeck (D n)) (fun n => (D n).n_bound) (fun n => (D n).m_bound)
  · intro n _ _ h; exact (show s/3 ≤ s by linarith).trans ((D n).sep h)
  · intro n e; rw [StationaryFiniteAPI9.FiniteWindow.square_eq_closedBall]; exact (D n).interior e
  · exact fun n => (D n).bands
  · exact fun n => (D n).line_inj
  · exact fun n => (D n).dual

end Erdos101.OccurrenceGrid.Physical
