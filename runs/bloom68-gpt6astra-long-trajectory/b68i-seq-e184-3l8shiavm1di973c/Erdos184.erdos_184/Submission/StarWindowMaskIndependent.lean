import Submission.StarWindowMaskTail
import Submission.StarWindowGraphMatrix
import Submission.StarWindowPunctureData

/-!
# Independent Bernoulli graph-mask law

The finite history experiment is identified with the already constructed
product law on the ORIGINAL vertex labels. Zero and unequal probabilities
are allowed. Spectral and scalar tests therefore concern the same sample,
not independently selected favorable masks.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open Matrix FiniteLaw StarWindowMatrix StarWindow StarWindowGraphMatrix StarWindowBernoulli
noncomputable section
namespace StarWindowMask
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

lemma independent_history_weight (mu : ℕ → Distribution Ω) (n : ℕ) (h : History Ω n) :
    (historyLaw (fun j _ => mu j) n).weight h = ∏ i : Fin n, (mu i).weight (h i) := by
  rw [← StarWindowFiniteKernel.historyLaw_eq_matrix_history]
  induction n with
  | zero => simp [StarWindowFiniteKernel.historyLaw, Distribution.pointMass, Subsingleton.elim h Fin.elim0]
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self h]
    rw [StarWindowFiniteKernel.historyLaw_weight_snoc, ih, Fin.prod_univ_castSucc]
    rfl

lemma independent_history_eq_pi (mu : ℕ → Distribution Ω) (n : ℕ) :
    historyLaw (fun j _ => mu j) n = StarWindowFiniteKernel.piLaw (fun i : Fin n => mu i) := by
  apply StarWindowFiniteKernel.distribution_ext
  exact independent_history_weight mu n

lemma piLaw_prob_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ V) (mu : V → Distribution Ω) (P : (V → Ω) → Prop) :
    (StarWindowFiniteKernel.piLaw (fun i => mu (e i))).prob
      (fun x => P (fun v => x (e.symm v))) = (StarWindowFiniteKernel.piLaw mu).prob P := by
  let E := Equiv.arrowCongr e (Equiv.refl Ω)
  have hw (x : ι → Ω) :
      (∏ i, (mu (e i)).weight (x i)) = ∏ v, (mu v).weight ((E x) v) := by
    have h := e.prod_comp (fun v => (mu v).weight ((E x) v))
    simpa [E] using h
  change (∑ x : ι → Ω, if P (fun v => x (e.symm v)) then ∏ i, (mu (e i)).weight (x i) else 0) = _
  simp_rw [hw]
  exact E.sum_comp (fun x => if P x then (StarWindowFiniteKernel.piLaw mu).weight x else 0)

lemma partialSum_time (X : ℕ → Ω → Matrix V V ℝ) (n : ℕ) (h : History Ω n) :
    partialSum (fun j _ x => X j x) n h = ∑ i : Fin n, X i (h i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [partialSum, ih, Fin.sum_univ_castSucc]; rfl

/-- Independent original-source indicators, with the exact rare-event M6 proxy. -/
theorem independent_matrix_tail
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (C : V → Matrix V V ℝ) {zeta R M tau : ℝ}
    (hzeta : 0 ≤ zeta) (hq : ∀ v, q v ≤ zeta) (hR : 0 ≤ R)
    (hC : ∀ v, (C v).PosSemidef) (hCR : ∀ v, Loewner (C v) (R • 1))
    (hTotal : Loewner (∑ v, C v) (M • 1)) (htau : 0 < tau) :
    (sample q hq0 hq1).prob (fun x => ¬ Loewner
      (∑ v, if x v = true then C v else 0) ((zeta * M + tau) • 1)) ≤
      (Fintype.card V : ℝ) * Psi (zeta * Fintype.card V) R tau := by
  classical
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let mu : ℕ → Distribution Bool := fun j =>
    if hj : j < n then bernoulli (q (e ⟨j, hj⟩)) (hq0 _) (hq1 _)
      else Distribution.pointMass false
  let B : ℕ → Matrix V V ℝ := fun j => if hj : j < n then C (e ⟨j, hj⟩) else 0
  have hB j (hj : j < n) : (B j).PosSemidef := by simpa only [B, dif_pos hj] using hC (e ⟨j, hj⟩)
  have hBR j (hj : j < n) : Loewner (B j) (R • 1) := by
    simpa only [B, dif_pos hj] using hCR (e ⟨j, hj⟩)
  have hp j (hj : j < n) (h : History Bool j) (_ : 0 < (historyLaw (fun j _ => mu j) j).weight h) :
      (mu j).prob (fun x => x = true) ≤ zeta := by
    simpa [mu, hj, Distribution.prob, StarWindowBernoulli.bernoulli] using hq (e ⟨j, hj⟩)
  have hsum : (∑ j ∈ Finset.range n, B j) = ∑ v, C v := by
    rw [← e.sum_comp C, Finset.sum_fin_eq_sum_range]
  have ht := fixed_indicator_upper_tail (fun j _ => mu j) B (fun _ _ x => x = true)
    hR hzeta n hB hBR hp (by simpa only [hsum] using hTotal) htau
  have hs (h : History Bool n) :
      partialSum (fun j (_ : History Bool j) x =>
        @ite (Matrix V V ℝ) (x = true) (Classical.propDecidable _) (B j) 0) n h =
        ∑ v, if h (e.symm v) = true then C v else 0 := by
    rw [partialSum_time, ← e.sum_comp (fun v => if h (e.symm v) = true then C v else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp [B, i.isLt]
  simp_rw [hs] at ht
  have hlaw : historyLaw (fun j _ => mu j) n =
      StarWindowFiniteKernel.piLaw (fun i : Fin n => bernoulli (q (e i)) (hq0 _) (hq1 _)) := by
    rw [independent_history_eq_pi]
    congr 1
    funext i
    simp [mu, i.isLt]
  rw [hlaw] at ht
  rw [piLaw_prob_reindex e (fun v => bernoulli (q v) (hq0 v) (hq1 v))
    (fun x => ¬ Loewner (∑ v, if x v = true then C v else 0) ((zeta * M + tau) • 1))] at ht
  exact ht

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual independent full graph-mask tail, with no whitening or concentration
existence premise. All vectors are original-space vectors of arbitrary mean. -/
theorem independent_graph_mask_tail
    {d gamma zeta tau : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hq : ∀ v, q v ≤ zeta) (htau : 0 < tau) :
    (sample q hq0 hq1).prob (fun x => ¬ ∀ f : V → ℝ,
      smoothedMask G (StarWindowPuncture.selected x) f ≤ (2 * zeta + tau) * energy G f) ≤
      (Fintype.card V : ℝ) * Psi (zeta * Fintype.card V) (2 / gamma + 4 / d) tau := by
  have ht := independent_matrix_tail q hq0 hq1 (whitenedStar G hgamma hgap) hzeta hq
    (by positivity) (whitenedStar_psd G hgamma hgap) (whitenedStar_le G hd hgamma hdegree hgap)
    (sum_whitenedStar_le G hgamma hgap (degrees_ne_zero G hd hdegree)) htau
  have he (x : V → Bool) :
      (∑ v, if x v = true then whitenedStar G hgamma hgap v else 0) =
        whitenedMask G hgamma hgap (StarWindowPuncture.selected x) := by
    simp only [whitenedMask, StarWindowPuncture.selected, Finset.sum_filter]
  simp_rw [he, mul_comm zeta 2,
    whitenedMask_le_iff G hgamma hgap (degrees_ne_zero G hd hdegree) _
      (show 0 ≤ 2 * zeta + tau by positivity)] at ht
  exact ht

/-- The audited conservative `N * Psi(N,Rsm,tau)` form. -/
theorem independent_graph_mask_tail_conservative
    {d gamma zeta tau : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hzeta1 : zeta ≤ 1) (hq : ∀ v, q v ≤ zeta) (htau : 0 < tau) :
    (sample q hq0 hq1).prob (fun x => ¬ ∀ f : V → ℝ,
      smoothedMask G (StarWindowPuncture.selected x) f ≤ (2 * zeta + tau) * energy G f) ≤
      (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) tau := by
  apply (independent_graph_mask_tail G hd hgamma hdegree hgap q hq0 hq1 hzeta hq htau).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Psi_mono_A (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

end StarWindowMask
