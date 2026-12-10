import Submission.Trident.TrimMoment

/-!
# Isolating high-degree vertices on the original labels

The finite edge loss is bounded by the sum of the degrees in the isolated set. Under a
second-moment bound `W ≤ C n²`, cutting at `K √n` therefore costs at most `(C/K)n^{3/2}`.
-/

namespace Trident.Trim
open SimpleGraph Finset

variable {W V : Type*} [Fintype V]

/-- Retain exactly the edges avoiding `A`; in particular this does not remove vertex labels. -/
def isolate (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ A ∧ y ∉ A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem isolate_le (G : SimpleGraph V) (A : Finset V) : isolate G A ≤ G := fun _ _ h => h.1

open Classical in
noncomputable def high (G : SimpleGraph V) (K : ℕ) : Finset V :=
  univ.filter (fun v => (K:ℝ)*Real.sqrt (Fintype.card V) < G.degree v)

/-- The canonical degree trim at the real threshold `K √n` (no rounding convention needed). -/
noncomputable def degreeTrim (G : SimpleGraph V) (K : ℕ) := isolate G (high G K)

theorem degreeTrim_le (G : SimpleGraph V) (K : ℕ) : degreeTrim G K ≤ G := isolate_le ..

theorem free_degreeTrim (H : SimpleGraph W) (G : SimpleGraph V) (hg : H.Free G) (K : ℕ) :
    H.Free (degreeTrim G K) := fun h => hg (h.mono_right (degreeTrim_le ..))

open Classical in
theorem degreeTrim_bound (G : SimpleGraph V) (K : ℕ) (v : V) :
    ((degreeTrim G K).degree v : ℝ) ≤ K * Real.sqrt (Fintype.card V) := by
  classical
  by_cases hv : v ∈ high G K
  · have h : (degreeTrim G K).IsIsolated v := fun _ ha => ha.2.1 hv
    rw [h.degree_eq_zero,Nat.cast_zero]; positivity
  · have h := ((degreeTrim G K).degree_le_of_le (degreeTrim_le G K) :
        (degreeTrim G K).degree v ≤ G.degree v)
    apply (Nat.cast_le.mpr h).trans
    simpa [high] using hv

open Classical in
/-- An isolated edge is charged to an incident vertex in `A`, counting it only once in the loss. -/
theorem lost_le_degree_sum (G : SimpleGraph V) (A : Finset V) :
    G.edgeFinset.card - (isolate G A).edgeFinset.card ≤ ∑ v ∈ A, G.degree v := by
  classical
  let E := G.edgeFinset \ (isolate G A).edgeFinset
  have hs : E ⊆ A.biUnion (fun v => G.incidenceFinset v) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hm,hn⟩ := mem_sdiff.mp he
      have hxy := G.mem_edgeSet.mp (mem_edgeFinset.mp hm)
      have ha : x ∈ A ∨ y ∈ A := by
        by_contra! h
        exact hn (mem_edgeFinset.mpr ((isolate G A).mem_edgeSet.mpr ⟨hxy,h⟩))
      rcases ha with hx | hy
      · exact mem_biUnion.mpr ⟨x,hx,(G.mem_incidenceFinset ..).mpr
          (G.mk'_mem_incidenceSet_left_iff.mpr hxy)⟩
      · exact mem_biUnion.mpr ⟨y,hy,(G.mem_incidenceFinset ..).mpr
          (G.mk'_mem_incidenceSet_right_iff.mpr hxy)⟩
  rw [← card_sdiff_of_subset (edgeFinset_mono (isolate_le G A))]
  exact (card_le_card hs).trans (by simpa using (card_biUnion_le (s := A) (t := fun v => G.incidenceFinset v)))

open Classical in
/-- Normalized number of edited edges, for a subgraph on the original labels. -/
noncomputable def lossRatio (G G' : SimpleGraph V) : ℝ :=
  ((G.edgeFinset.card - G'.edgeFinset.card : ℕ) : ℝ) / edgeScale (Fintype.card V)

/-- Normalized ordered excess. -/
noncomputable def excessRatio (k : ℕ) (G : SimpleGraph V) : ℝ :=
  (excess k G : ℝ) / (Fintype.card V : ℝ)^2

open Classical in
/-- Normalized **twice** edge count. -/
noncomputable def edgeRatio (G : SimpleGraph V) : ℝ :=
  2*(G.edgeFinset.card : ℝ) / edgeScale (Fintype.card V)

theorem lossRatio_nonneg (G G' : SimpleGraph V) : 0 ≤ lossRatio G G' := by
  rw [lossRatio,edgeScale_eq]; positivity

theorem excessRatio_nonneg (k : ℕ) (G : SimpleGraph V) : 0 ≤ excessRatio k G := by
  rw [excessRatio]; positivity

theorem edgeRatio_nonneg (G : SimpleGraph V) : 0 ≤ edgeRatio G := by
  rw [edgeRatio,edgeScale_eq]; positivity

open Classical in
theorem lossRatio_le_of_moment (G : SimpleGraph V) (C K : ℕ) (hK : 0 < K)
    (hW : degreeMoment G ≤ C*Fintype.card V^2) :
    lossRatio G (degreeTrim G K) ≤ (C:ℝ) / K := by
  classical
  let n := Fintype.card V
  let A := high G K
  let L := G.edgeFinset.card - (degreeTrim G K).edgeFinset.card
  have cost : (K:ℝ)*Real.sqrt n * (L:ℝ) ≤ C*(n:ℝ)^2 := calc
    _ ≤ (K:ℝ)*Real.sqrt n * (∑ v ∈ A, (G.degree v:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast lost_le_degree_sum G A
    _ = ∑ v ∈ A, (K:ℝ)*Real.sqrt n * G.degree v := mul_sum ..
    _ ≤ ∑ v ∈ A, (G.degree v:ℝ)^2 := by
      apply sum_le_sum
      intro v hv
      have h : (K:ℝ)*Real.sqrt n < G.degree v := (mem_filter.mp hv).2
      simpa [sq] using mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)
    _ ≤ ∑ v, (G.degree v:ℝ)^2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ _ := by exact_mod_cast hW
  rw [lossRatio,edgeScale_eq]
  change (L:ℝ) / ((n:ℝ)*Real.sqrt n) ≤ (C:ℝ)/K
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]; simp; positivity
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs := Real.sqrt_pos.mpr hn'
    apply (div_le_div_iff₀ (mul_pos hn' hs) (Nat.cast_pos.mpr hK)).mpr
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      _ = (K:ℝ)*Real.sqrt n * L := by ring
      _ ≤ C*(n:ℝ)^2 := cost
      _ = (C:ℝ)*n*(Real.sqrt n)^2 := by rw [Real.sq_sqrt hn'.le]; ring
      _ = _ := by ring

/-- Fixed-degree thresholds can have uniformly small loss; the lower bound on the threshold
is useful when extracting an actual diverging sequence of thresholds. -/
def TailControl (H : SimpleGraph W) : Prop :=
  ∀ j : ℕ, ∃ K : ℕ, j+1 ≤ K ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G →
    lossRatio G (degreeTrim G K) ≤ ((j:ℝ)+1)⁻¹

theorem fan_tailControl {r b p : ℕ} (T : Fan r b p) : TailControl T.graph := by
  intro j
  let C := momentConst T
  let K := (C+1)*(j+1)
  have hj : j+1 ≤ K := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨K,hj,fun n G hg => (lossRatio_le_of_moment G C K (by omega) (degreeMoment_le T G hg)).trans ?_⟩
  rw [← one_div,div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < K)) (by positivity)]
  dsimp [K]
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) j]

end Trident.Trim
