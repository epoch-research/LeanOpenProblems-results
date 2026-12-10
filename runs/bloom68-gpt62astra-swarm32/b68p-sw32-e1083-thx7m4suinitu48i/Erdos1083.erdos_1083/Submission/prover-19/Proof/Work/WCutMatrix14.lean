import Submission.Proof.Work.MatrixWallRank5
import Submission.Proof.Work.WCutScene14

/-! # Matrix witness walls: computed endpoint exits for the scene cut

`uniform_screen` chooses one format before the polynomial entries, wall parameters,
labels and thresholds. Its two supports are *the* `MatrixQE5.highLabels`, in the
original normalized endpoint coordinates. The two native low-trace certificates work
on arbitrary subsets of the actual matrix fibers. `menu` chooses the numerical cut
bounds before the scene. `Screen.dispatch` and `Screen.zero` consume these facts on
an eligible finite scene; neither constructs a projective chart or a polar forest.
-/

noncomputable section
namespace Erdos1083.WitnessCut14.Forest.Matrix14

open Finset MvPolynomial PolarForest32 PolarClaims5 RQE MatrixQE5
open scoped Classical

variable {κ α σ : Type} [Fintype κ] [Fintype α] [Fintype σ]

abbrev Entries (κ α σ : Type) := κ → α → MvPolynomial σ ℝ
abbrev height (a b : ℕ) := a+b-1
abbrev redOrder (a b z : ℕ) := z*(b-1)/height a b
abbrev blueOrder (a b z : ℕ) := z*(a-1)/height a b

abbrev redHigh (a b : ℕ) (M : Entries κ α σ) (W : Set (σ → ℝ)) (z : ℕ) :=
  highLabels (redTest M W) (MatrixWallRank5.highCut z (b-1) (height a b))
abbrev blueHigh (a b : ℕ) (M : Entries κ α σ) (W : Set (σ → ℝ)) (z : ℕ) :=
  highLabels (blueTest M W) (MatrixWallRank5.highCut z (a-1) (height a b))

/-- The set and order are not chosen by the consumer. `L` is common to both high
supports. Individual low-fiber polynomials may of course depend on the label. -/
structure Screen (a b : ℕ) (M : Entries κ α σ) (W : Set (σ → ℝ)) (z : ℕ)
    (L : Subfield ℝ) (d : ℕ) : Prop where
  red_dim : RealRank.dim (redHigh a b M W z) ≤ height a b
  blue_dim : RealRank.dim (blueHigh a b M W z) ≤ height a b - 1
  red_format : FiberFormat L (redHigh a b M W z) d
  blue_format : FiberFormat L (blueHigh a b M W z) d
  red_low : ∀ q, 1 ∈ Set.range q → q ∉ redHigh a b M W z →
    BareRankGlue.WallDep (fiberSet (redTest M W) q) (redOrder a b z) d
  blue_low : ∀ q, 1 ∈ Set.range q → q ∉ blueHigh a b M W z →
    BareRankGlue.WallDep (fiberSet (blueTest M W) q) (blueOrder a b z) d
  wall : ∃ K : Subfield ℝ, FiberRelations K W d

omit [Fintype κ] [Fintype σ] in
private theorem low_of_format {L : Subfield ℝ} {P : (κ ⊕ σ → ℝ) → Prop}
    {q : κ → ℝ} {j d : ℕ} (fmt : FiberFormat L (fiberSet P q) d) (hn : 1 ∈ Set.range q)
    (hl : q ∉ highLabels P (j+1)) : BareRankGlue.WallDep (fiberSet P q) j d :=
  BareRankGlue.wallDep_of_not_hasOpen (k := j+1) (fun ho ↦ hl ⟨hn,ho⟩) le_rfl
    (BareRankGlue.relations_of_finsets (F := L) fmt.relation)

/-- `hsize`, `hrank`, `ha`, `hb`, `dim W ≤ z ≤ a+b−1` are exactly the numeric
hypotheses of f802. In particular a wall in a larger coordinate space must still
satisfy the rank cap. Neither independence off the wall nor a countability or
projection-dictionary premise on the input coefficient ring is needed. -/
theorem uniform_screen {τ K : Type*} [CommRing K] (h : K →+* ℝ) (D : ℕ)
    {P : (τ ⊕ σ → ℝ) → Prop} (hP : Semialgebraic h P) {a b : ℕ}
    (hsize : Fintype.card κ = a+b+1) (hrank : Fintype.card α = a) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ d : ℕ, ∀ (M : Entries κ α σ), (∀ i j, (M i j).totalDegree ≤ D) → ∀ u : τ → ℝ,
      let W := fiberSet P u
      (∀ w ∈ W, LinearIndependent ℝ (fun j i ↦ eval w (M i j))) →
      ∀ z, RealRank.dim W ≤ z → z ≤ height a b →
        Screen a b M W z (parameterField h (parameters D M u)) d := by
  obtain ⟨d, fmt⟩ := uniform_format (κ := κ) (α := α) h D hP
  refine ⟨d, fun M hM u hi z hdim hz ↦ ?_⟩
  obtain ⟨lo, high⟩ := fmt M hM u
  obtain ⟨rx, by'⟩ := MatrixWallRank5.proper_high M (fiberSet P u) hsize hrank ha hb
    (show height a b + 1 = a+b by dsimp [height]; omega)
    (MatrixWallRank5.projectionDicts_of_wall h hP u) hi hdim hz
  refine ⟨rx, by', (high _).1, (high _).2, fun q ↦ low_of_format (lo q).1,
    fun q ↦ low_of_format (lo q).2, ?_⟩
  -- The zero row is a QE query, not a normalized original red label.
  have he : fiberSet (redTest M (fiberSet P u)) 0 = fiberSet P u := by
    ext w; simp [mem_redTest_fiber]
  exact ⟨_, he ▸ (lo 0).1.relation⟩

/-- In the `Fin (n−2)` charts of f778, with `n = a+b+1`, the required rank cap
follows just from the width. Other parameterizations may use a genuine support bound. -/
theorem dim_le_width (W : Set (σ → ℝ)) : RealRank.dim W ≤ Fintype.card σ :=
  Finset.sup_le fun J _ ↦ Finset.card_le_univ J

/-- The actual cutter, simultaneously for all positive support ranks. Both degree
arguments are the *before-input* degree of `uniform_screen`, not assumed trace powers. -/
abbrev Menu (a b d : ℕ) (ε η₀ : ℝ) (B : Bounds) : Prop := ∀ z, 0 < z → z ≤ height a b →
  Available a b z (redOrder a b z) (blueOrder a b z) d d ε η₀ B

theorem menu (a b d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {ε η₀ : ℝ}
    (hε : 0 < ε) (hη : 0 < η₀) : ∃ B : Bounds, Menu a b d ε η₀ B := by
  apply through (height a b) (redOrder a b) (blueOrder a b) (fun _ ↦ d) (fun _ ↦ d) ha hb
    _ _ hε hη
  · intro z _ _; rw [show a+b-1-a = b-1 by omega]; exact Nat.div_mul_le_self ..
  · intro z _ _; rw [show a+b-1-b = a-1 by omega]; exact Nat.div_mul_le_self ..

variable {a b z d : ℕ} {F : Family a b} {i : F.ι} {G : Strata F} {s : G.Node i}
    {A : Scene F i σ} {M : Entries κ α σ} {L : Subfield ℝ}

/-- A real chart readout on the two original shores. Values off the finite input
populations are irrelevant. Extra gates in `A.Sx` and `A.Sy` are allowed. -/
structure Labels (A : Scene F i σ) (M : Entries κ α σ) where
  red : F.Left i → κ → ℝ
  blue : F.Right i → κ → ℝ
  red_norm : ∀ x ∈ F.X i, 1 ∈ Set.range (red x)
  blue_norm : ∀ y ∈ F.Y i, 1 ∈ Set.range (blue y)
  red_sub : ∀ x ∈ F.X i, A.Sx x ⊆ fiberSet (redTest M A.W) (red x)
  blue_sub : ∀ y ∈ F.Y i, A.Sy y ⊆ fiberSet (blueTest M A.W) (blue y)

variable (T : Labels A M)

abbrev Labels.Xh (z : ℕ) (x : F.Left i) := T.red x ∈ redHigh a b M A.W z
abbrev Labels.Yh (z : ℕ) (y : F.Right i) := T.blue y ∈ blueHigh a b M A.W z

omit [Fintype σ] in
private theorem restrict_dep {V W : Set (σ → ℝ)} {j d : ℕ} (h : BareRankGlue.WallDep W j d)
    (hsub : V ⊆ W) : BareRankGlue.WallDep V j d := by
  intro f; obtain ⟨p,hp,hd,hv⟩ := h f
  exact ⟨p,hp,hd,fun x hx ↦ hv x (hsub hx)⟩

omit [Fintype σ] in
/-- These hold for **every** low original label, not just vertices of `A.low`. -/
theorem Labels.red_dep (S : Screen a b M A.W z L d) {x : F.Left i} (hx : x ∈ F.X i)
    (hl : ¬ T.Xh z x) : BareRankGlue.WallDep (A.Sx x) (redOrder a b z) d :=
  restrict_dep (S.red_low _ (T.red_norm x hx) hl) (T.red_sub x hx)

omit [Fintype σ] in
theorem Labels.blue_dep (S : Screen a b M A.W z L d) {y : F.Right i} (hy : y ∈ F.Y i)
    (hl : ¬ T.Yh z y) : BareRankGlue.WallDep (A.Sy y) (blueOrder a b z) d :=
  restrict_dep (S.blue_low _ (T.blue_norm y hy) hl) (T.blue_sub y hy)

/-- Only paid *high occurrences* of the original mask are ever charged directly. -/
def Labels.direct (z : ℕ) (pay : F.Pair i → Prop) : Finset (F.Pair i) :=
  A.E.filter fun e ↦ pay e ∧ (T.Xh z e.1 ∨ T.Yh z e.2)

/-- Build at most one proper-endpoint fallback on this concrete support. An empty
arm is legal, including when all its actual high occurrences are directly paid. -/
def Exit (A : Scene F i σ) (G : Strata F) (s : G.Node i) (fmt : ℕ)
    (label : F.Pair i → κ → ℝ) (Z : Set (κ → ℝ)) (pay : F.Pair i → Prop) : Prop :=
  ∃ l : Arms G s fmt, l.n ≤ 1 ∧ ∀ e ∈ A.E, label e ∈ Z → pay e ∨ ∃ k, e ∈ G.edges (l.node k)

/-- Positive-rank scene cut. The two callbacks see precisely the computed supports
and receive their proved dimension/format. All other unpaid high edges go to those
nodes. The third arm is the actual native wall from `Scene.dispatch`. -/
theorem Screen.dispatch (S : Screen a b M A.W (RealRank.dim A.W) L d)
    {B : Bounds} {ε η₀ η : ℝ} (cut : Menu a b d ε η₀ B)
    (hR : B.Rmin ≤ F.R i) (hz : 0 < RealRank.dim A.W) (hm : RealRank.dim A.W ≤ height a b)
    (Q : Limits) (ratio : B.ratio ≤ Q.M) (fan : B.fan ≤ Q.strictMax) (count : 3 ≤ Q.wallMax)
    (pay : F.Pair i → Prop)
    (bill : ((T.direct (RealRank.dim A.W) pay).card : ℝ) ≤ Q.A * price a b (F.R i) ε)
    (redExit : let Z := redHigh a b M A.W (RealRank.dim A.W)
      RealRank.dim Z ≤ height a b → FiberFormat L Z d → Exit A G s Q.nextFmt (T.red ∘ Prod.fst) Z pay)
    (blueExit : let Z := blueHigh a b M A.W (RealRank.dim A.W)
      RealRank.dim Z ≤ height a b - 1 → FiberFormat L Z d → Exit A G s Q.nextFmt (T.blue ∘ Prod.snd) Z pay)
    {θ : ℝ} (credit : Q.frac ≤ (3/4:ℝ)*θ) (seen : θ*(G.edges s).card ≤ A.E.card)
    (budget : η₀ ≤ Q.frac*η)
    (sink : A.Sink G s (A.low (T.Xh (RealRank.dim A.W)) (T.Yh (RealRank.dim A.W))) B.degree Q.nextFmt) :
    Nonempty (PolarForest32.Cut G ε η Q s) := by
  let z := RealRank.dim A.W
  obtain ⟨l, hl, rx⟩ := redExit S.red_dim S.red_format
  obtain ⟨r, hr, ry⟩ := blueExit S.blue_dim S.blue_format
  apply A.dispatch (T.Xh z) (T.Yh z) (Dx := fun _ ↦ d) (Dy := fun _ ↦ d) cut hR hz hm
    _ _ Q ratio fan (l.append r) (show l.n+r.n+1 ≤ Q.wallMax by omega) (T.direct z pay) bill
    (routed_of_both (l := l) (r := r) ?_ ?_) credit seen budget sink
  · rintro x hx; obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact T.red_dep S (mem_product.mp (F.flags_sub i (A.eligible he))).1
  · rintro y hy; obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact T.blue_dep S (mem_product.mp (F.flags_sub i (A.eligible he))).2
  · intro e he hh; exact (rx e he hh).imp_left fun hp ↦ mem_filter.mpr ⟨he,hp,Or.inl hh⟩
  · intro e he hh; exact (ry e he hh).imp_left fun hp ↦ mem_filter.mpr ⟨he,hp,Or.inr hh⟩

/-- The actual fixed-witness rectangle in original labels, without a multiplicity
or injectivity assumption on the chosen witness map. -/
def Labels.rectangle (w : σ → ℝ) : Finset (F.Pair i) :=
  ((F.X i).filter fun x ↦ w ∈ fiberSet (redTest M A.W) (T.red x)) ×ˢ
  ((F.Y i).filter fun y ↦ w ∈ fiberSet (blueTest M A.W) (T.blue y))

theorem Labels.fiber_subset_rectangle (w : σ → ℝ) :
    (A.E.filter fun e ↦ A.w e = w) ⊆ T.rectangle w := by
  intro e he
  obtain ⟨hE, hEq⟩ := mem_filter.mp he
  subst w
  obtain ⟨hx,hy⟩ := mem_product.mp (F.flags_sub i (A.eligible hE))
  obtain ⟨_,hr,hb⟩ := A.valid e hE
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,T.red_sub _ hx hr⟩, mem_filter.mpr ⟨hy,T.blue_sub _ hy hb⟩⟩

/-- Rank-zero scene cut: the only geometric price is for the genuine rectangles at
used witnesses. The bound on their number follows from QE on the wall, not from an
assumed bound on the number or multiplicity of assigned flags. -/
theorem Screen.zero (S : Screen a b M A.W z L d) {ε η : ℝ} (Q : Limits) (hη : 0 ≤ η)
    (h0 : RealRank.dim A.W = 0) (seen : Q.frac*(G.edges s).card ≤ A.E.card) {C : ℝ} (hC : 0 ≤ C)
    (rect : ∀ w ∈ A.E.image A.w, ((T.rectangle w).card : ℝ) ≤ C*price a b (F.R i) ε)
    (cost : ((d^Fintype.card σ : ℕ) : ℝ)*C ≤ Q.A) : Nonempty (PolarForest32.Cut G ε η Q s) := by
  obtain ⟨_,hrel⟩ := S.wall
  exact A.zero Q hη h0 hrel seen hC (fun w hw ↦
    (Nat.cast_le.mpr (card_le_card (T.fiber_subset_rectangle w))).trans (rect w hw)) cost

end Erdos1083.WitnessCut14.Forest.Matrix14
