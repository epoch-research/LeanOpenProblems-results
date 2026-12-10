import Submission.FrameChart713
import Submission.LatinInter713

/-!
# Averaging ordered clean Fano frames over rooted partial Latin charts

`clean_le_sum` counts **ordered** starting corner tuples, without dividing by
any automorphisms. `exists_chart_exact` averages them over at most `n*m^3`
rooted charts. `many_intercalates` is the finite near-design consequence.
-/

namespace Erdos713.FrameInter

open scoped Classical
open Finset LatinInter
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ} (D : DegreeBound G m)
variable {q : Quad V}

/-- Ordered row-pair and column-pair of the frame: `(ab,cd,ac,bd)`, using
its own root's two pencil encodings. The symbols do not enter the index. -/
def index (h : CleanFrame G q) : Quad (Fin m) :=
  let B := labels G q
  (encode G D B.X ⟨B.ab, h.flags.X.1⟩, encode G D B.X ⟨B.cd, h.flags.X.2⟩,
   encode G D B.Y ⟨B.ac, h.flags.Y.1⟩, encode G D B.Y ⟨B.bd, h.flags.Y.2⟩)

/-- Read the four original points **in order** from the two rows and two
columns of an ordered intercalate. This is total even on invalid indices. -/
def recover (u : Quad V) (w : Quad (Fin m)) : Quad V :=
  let r₀ := decode G D u.2.1 w.1
  let r₁ := decode G D u.2.1 w.2.1
  let c₀ := decode G D u.2.2.1 w.2.2.1
  let c₁ := decode G D u.2.2.1 w.2.2.2
  (join G r₀ c₀, join G r₀ c₁, join G r₁ c₀, join G r₁ c₁)

theorem recover_index (h : CleanFrame G q) : recover G D (frameRoot G q) (index G D h) = q := by
  obtain ⟨a,b,c,d⟩ := h.cells
  simp only [recover, index, frameRoot, decode_encode]
  exact Prod.ext (a.clean.rc.join_eq a.pr.symm a.pc.symm) (Prod.ext (b.clean.rc.join_eq b.pr.symm b.pc.symm)
    (Prod.ext (c.clean.rc.join_eq c.pr.symm c.pc.symm) (d.clean.rc.join_eq d.pr.symm d.pc.symm)))

/-- The ordered quadruple is an actual intercalate of the graph-defined table
with checkerboard `[ad,bc;bc,ad]`. -/
theorem index_mem_intercalates (h : CleanFrame G q) :
    index G D h ∈ intercalates (table G D (frameRoot G q)) := by
  let B := labels G q
  let u := frameRoot G q
  let r₀ : G.neighborSet B.X := ⟨B.ab, h.flags.X.1⟩
  let r₁ : G.neighborSet B.X := ⟨B.cd, h.flags.X.2⟩
  let c₀ : G.neighborSet B.Y := ⟨B.ac, h.flags.Y.1⟩
  let c₁ : G.neighborSet B.Y := ⟨B.bd, h.flags.Y.2⟩
  let s₀ : G.neighborSet B.Z := ⟨B.ad, h.flags.Z.1⟩
  let s₁ : G.neighborSet B.Z := ⟨B.bc, h.flags.Z.2⟩
  obtain ⟨a,b,c,d⟩ := h.cells
  change (encode G D _ r₀, encode G D _ r₁, encode G D _ c₀, encode G D _ c₁) ∈ intercalates (table G D u)
  refine mem_intercalates.mpr ⟨?_, ?_, encode G D _ s₀, encode G D _ s₁,
    table_of_cell G D (u := u) r₀ c₀ s₀ a, table_of_cell G D (u := u) r₀ c₁ s₁ b,
    table_of_cell G D (u := u) r₁ c₀ s₁ c, table_of_cell G D (u := u) r₁ c₁ s₀ d⟩
  · intro e
    exact h.ne_label (i := 4) (j := 5) (by decide) (congrArg Subtype.val ((encode G D B.X).injective e))
  · intro e
    exact h.ne_label (i := 6) (j := 7) (by decide) (congrArg Subtype.val ((encode G D B.Y).injective e))

/-- Each clean corner tuple is recovered from one of the intercalates in its
chart. In particular there is **no multiplicity factor**. -/
theorem clean_le_sum : (cleanFrames G).card ≤ ∑ u ∈ roots G, (intercalates (table G D u)).card := by
  rw [← card_sigma]
  apply card_le_card_of_surjOn (fun z : Sigma (fun _ : Quad V => Quad (Fin m)) => recover G D z.1 z.2)
  intro q hq
  have h := (mem_cleanFrames G).mp hq
  exact ⟨⟨frameRoot G q, index G D h⟩,
    mem_sigma.mpr ⟨(mem_roots G).mpr h.isRoot, index_mem_intercalates G D h⟩, recover_index G D h⟩

include D

/-- A line and three ordered indices of neighbors name every possible root. -/
theorem card_roots_le : (roots G).card ≤ Fintype.card V * m^3 := by
  let f (w : V × Fin m × Fin m × Fin m) : Quad V :=
    (w.1, decode G D w.1 w.2.1, decode G D w.1 w.2.2.1, decode G D w.1 w.2.2.2)
  have h : Set.SurjOn f (↑(univ : Finset (V × Fin m × Fin m × Fin m)) : Set _) ↑(roots G) := by
    rintro ⟨l,X,Y,Z⟩ hu
    obtain ⟨_, hx, hy, hz⟩ := (mem_roots G).mp hu
    refine ⟨(l, encode G D l ⟨X,hx⟩, encode G D l ⟨Y,hy⟩, encode G D l ⟨Z,hz⟩), mem_univ _, ?_⟩
    simp only [f, decode_encode]
  simpa [pow_succ, mul_assoc] using card_le_card_of_surjOn f h

/-- Per-chart bound by recovery of the fourth index from the first three. -/
theorem card_intercalates_table_le (u : Quad V) : (intercalates (table G D u)).card ≤ m^3 :=
  card_intercalates_le_cube (table_latin G D u)

/-- Total capacity, with no density or positivity hypotheses. -/
theorem clean_le_capacity : (cleanFrames G).card ≤ Fintype.card V * m^6 := by
  calc
    _ ≤ ∑ u ∈ roots G, (intercalates (table G D u)).card := clean_le_sum G D
    _ ≤ (roots G).card * m^3 := (roots G).sum_le_card_nsmul _ _ (fun u _ => card_intercalates_table_le G D u)
    _ ≤ (Fintype.card V * m^3) * m^3 := Nat.mul_le_mul_right _ (card_roots_le G D)
    _ = _ := by ring

/-- Exact finite averaging; `Nonempty` is needed only to return an actual
root. This form involves no divisions, rounding, or asymptotic notation. -/
theorem exists_chart_exact (hF : (cleanFrames G).Nonempty) :
    ∃ u ∈ roots G, Latin (table G D u) ∧
      (cleanFrames G).card ≤ (Fintype.card V * m^3) * (intercalates (table G D u)).card := by
  obtain ⟨q, hq⟩ := hF
  have hr : (roots G).Nonempty := ⟨frameRoot G q, (mem_roots G).mpr ((mem_cleanFrames G).mp hq).isRoot⟩
  let I := fun u => (intercalates (table G D u)).card
  obtain ⟨u, hu, hmax⟩ := (roots G).exists_max_image I hr
  refine ⟨u, hu, table_latin G D u, ?_⟩
  calc
    _ ≤ ∑ t ∈ roots G, I t := clean_le_sum G D
    _ ≤ (roots G).card * I u := (roots G).sum_le_card_nsmul I _ hmax
    _ ≤ _ := Nat.mul_le_mul_right _ (card_roots_le G D)

/-- Without even comparing `n` and `m²`, the largest chart satisfies
`(1-δ)n³ ≤ m³ I`. -/
theorem many_intercalates_weighted {δ : ℝ} (hn : 0 < Fintype.card V) (hδ : δ < 1)
    (hF : (1-δ)*(Fintype.card V : ℝ)^4 ≤ (cleanFrames G).card) :
    ∃ u ∈ roots G, Latin (table G D u) ∧
      (1-δ)*(Fintype.card V : ℝ)^3 ≤ (m : ℝ)^3 * (intercalates (table G D u)).card := by
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hpos := (mul_pos (sub_pos.mpr hδ) (pow_pos hn' 4)).trans_le hF
  obtain ⟨u, hu, hL, hI⟩ := exists_chart_exact G D (card_pos.mp (Nat.cast_pos.mp hpos))
  have H : ((cleanFrames G).card : ℝ) ≤ (Fintype.card V : ℝ) * (m : ℝ)^3 *
      (intercalates (table G D u)).card := by exact_mod_cast hI
  refine ⟨u, hu, hL, le_of_mul_le_mul_left ?_ hn'⟩
  calc
    _ = (1-δ)*(Fintype.card V : ℝ)^4 := by ring
    _ ≤ _ := hF.trans H
    _ = _ := mul_assoc ..

/-- **Many ordered clean frames give many ordered intercalates.** If `n` is
at least `(1-η)m²`, the retained fraction of `m³` is `(1-δ)(1-η)³`.
Only this one side of `n ~ m²` is needed. The witness is an actual rooted
chart of the given graph, not an abstract table unrelated to its geometry. -/
theorem many_intercalates {δ η : ℝ} (hn : 0 < Fintype.card V) (hδ : δ < 1) (hη : η ≤ 1)
    (hscale : (1-η)*(m : ℝ)^2 ≤ Fintype.card V)
    (hF : (1-δ)*(Fintype.card V : ℝ)^4 ≤ (cleanFrames G).card) :
    ∃ u ∈ roots G, Latin (table G D u) ∧
      (1-δ)*(1-η)^3*(m : ℝ)^3 ≤ (intercalates (table G D u)).card := by
  obtain ⟨u, hu, hL, hI⟩ := many_intercalates_weighted G D hn hδ hF
  refine ⟨u, hu, hL, ?_⟩
  rcases (Nat.cast_nonneg (α := ℝ) m).eq_or_lt with hm | hm
  · simp [← hm]
  apply le_of_mul_le_mul_left ?_ (pow_pos hm 3)
  calc
    _ = (1-δ)*((1-η)*(m : ℝ)^2)^3 := by ring
    _ ≤ (1-δ)*(Fintype.card V : ℝ)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hη) (sq_nonneg _)) hscale 3) (sub_pos.mpr hδ).le
    _ ≤ _ := hI

/-- Common-loss form: losing at most `δ` in each input costs at most `4δ`
in the output. In particular use `δ ≤ ε/4` for an `ε`-full chart. -/
theorem many_intercalates_common_loss {δ : ℝ} (hn : 0 < Fintype.card V) (hδ : δ < 1)
    (hscale : (1-δ)*(m : ℝ)^2 ≤ Fintype.card V)
    (hF : (1-δ)*(Fintype.card V : ℝ)^4 ≤ (cleanFrames G).card) :
    ∃ u ∈ roots G, Latin (table G D u) ∧
      (1-4*δ)*(m : ℝ)^3 ≤ (intercalates (table G D u)).card := by
  obtain ⟨u, hu, hL, hI⟩ := many_intercalates G D hn hδ hδ.le hscale hF
  have h4 := one_add_mul_le_pow (a := -δ) (by linarith : -2 ≤ -δ) 4
  have hcoef : 1-4*δ ≤ (1-δ)*(1-δ)^3 := by
    norm_num at h4
    linarith only [h4]
  exact ⟨u, hu, hL, (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hI⟩

/-- Direct connection to the checked LatinInter dyadic-gap package. -/
theorem power_two_of_many_frames {δ η : ℝ} (hm : 1 ≤ m) (hn : 0 < Fintype.card V)
    (hδ : δ < 1) (hη : η ≤ 1) (hscale : (1-η)*(m : ℝ)^2 ≤ Fintype.card V)
    (hF : (1-δ)*(Fintype.card V : ℝ)^4 ≤ (cleanFrames G).card)
    (htol : 1-LatinInter.tolerance ≤ (1-δ)*(1-η)^3) :
    ∃ k : ℕ, (0.999 : ℝ)*m ≤ (2 : ℝ)^k ∧ (2 : ℝ)^k ≤ 1.1*m := by
  obtain ⟨u, _, hL, hI⟩ := many_intercalates G D hn hδ hη hscale hF
  exact LatinInter.gap_explicit m hm _ hL ((mul_le_mul_of_nonneg_right htol (by positivity)).trans hI)

omit D

/-- Interface using mathlib's `maxDegree` and returning only the partial Latin
table on `Fin m`. Use `many_intercalates` to retain the witnessing graph root. -/
theorem exists_latin_of_many_frames [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ m)
    {δ η : ℝ} (hn : 0 < Fintype.card V) (hδ : δ < 1) (hη : η ≤ 1)
    (hscale : (1-η)*(m : ℝ)^2 ≤ Fintype.card V)
    (hF : (1-δ)*(Fintype.card V : ℝ)^4 ≤ (cleanFrames G).card) :
    ∃ L : Chart m, Latin L ∧ (1-δ)*(1-η)^3*(m : ℝ)^3 ≤ (intercalates L).card := by
  obtain ⟨u, _, hL, hI⟩ := many_intercalates G (degreeBound_of_maxDegree G hΔ) hn hδ hη hscale hF
  exact ⟨_, hL, hI⟩

end
end Erdos713.FrameInter
