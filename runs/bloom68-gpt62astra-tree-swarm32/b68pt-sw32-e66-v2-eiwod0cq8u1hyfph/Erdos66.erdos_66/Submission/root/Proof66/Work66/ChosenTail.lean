import Submission.Proof66.Work66.Stats
import Submission.Proof66.Work66.RowCap
import Submission.Proof66.Work66.StagePairs
import Submission.Proof66.Work66.DemandTail

/-! Probability estimates for the random cell model on any eligible subset of a target's
representations. Only combinatorial bounds, specified by actual stage-local kernels and
masses, occur as inputs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout
open E66 Erdos66 MeasureTheory Finset Set Real
open scoped E66 BigOperators
noncomputable section
variable (L : Layout) (w : ℕ → ℝ) (i j n : ℕ) (T : Finset (ℕ × ℕ))

/-- No clipping of the categorical probabilities at the addressed cells of the family. -/
def NoClip : Prop := ∀ q ∈ T, L.cellMass w i (L.cell i q.1) * Fintype.card (L.State i) ≤ 1 ∧
  L.cellMass w j (L.cell j q.2) * Fintype.card (L.State j) ≤ 1

open scoped Classical in
/-- A deterministic upper bound on the expected contribution assigned to a specified state
of a single late cell, before testing its own state. -/
def ColCap (z : ℝ) : Prop := ∀ g (v : L.State j),
  ∑ q ∈ T with L.cell j q.2 = g ∧ L.want j q.2 = v, L.cellMass w i (L.cell i q.1) ≤ z

/-- Two groups of addresses are disjoint if each candidate respects the common midpoint
split in the same-stage case (and trivially otherwise). -/
lemma sides_disjoint (hs : ∀ q ∈ T, L.sides i j n (L.cell i q.1) (L.cell j q.2)) :
    Disjoint (L.pairDemands T i j).rows (L.pairDemands T i j).cols := by
  by_cases hij : i = j
  · subst j
    refine Finset.disjoint_left.2 ?_
    intro k h₁ h₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h₂
    have heq : L.cell i v.val.2 = L.cell i u.val.1 := congrArg Prod.snd hv
    have hu := hs u u.2
    have hv := hs v v.2
    simp only [sides, lt_irrefl, false_or, true_and] at hu hv
    omega
  · exact L.pairDemands_disjoint T hij

lemma pairCount_eq_chosen (ω : L.Sample) : (L.pairDemands T i j).count ω = L.chosen i j T ω := by
  classical
  rw [L.pairDemands_count, chosen, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [hit, stateBit]
  split_ifs <;> simp_all

abbrev θ (c : ℕ × ℕ) : ℝ := Demands.pointMass (S := fun z : ℕ × ℕ ↦ L.State z.1) (L.enable w) c

lemma theta_le (hw : ∀ a, 0 ≤ w a) (c : ℕ × ℕ) : L.θ w c ≤ L.cellMass w c.1 c.2 := by
  have h₀ : 0 ≤ L.cellMass w c.1 c.2 := mul_nonneg (hw _) (Nat.cast_nonneg _)
  have h₁ : 0 < (Fintype.card (L.State c.1) : ℝ) := by positivity
  change max 0 (min 1 _) / _ ≤ _
  apply (div_le_iff₀ h₁).2
  exact max_le (mul_nonneg h₀ h₁.le) (min_le_right _ _)

/-- Distinct summand cells under the correlation law. -/
lemma cell_ne_of_sides {a b : ℕ} (h : L.sides i j n (L.cell i a) (L.cell j b)) :
    (i,L.cell i a) ≠ (j,L.cell j b) := by
  intro heq
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  change i = j at h₁
  subst j
  simp [sides] at h
  exact (h.1.trans_le h.2).ne h₂

lemma integral_chosen (p : ℕ × ℕ → Set.Icc (0:ℝ) 1)
    (h : ∀ q ∈ T, (i,L.cell i q.1) ≠ (j,L.cell j q.2)) :
    ∫ ω, (L.chosen i j T ω : ℝ) ∂L.law p =
      (L.pairDemands T i j).mean (E66.Demands.pointMass (S := fun k : ℕ × ℕ ↦ L.State k.1) p) := by
  simp_rw [← L.pairCount_eq_chosen i j T, L.pairDemands_count]
  rw [L.pairDemands_mean, integral_finsetSum]
  · exact Finset.sum_congr rfl (fun q hq ↦ L.hit_pair_expect p (h q hq))
  · intro q hq
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
    · apply Measurable.mul <;> apply E66.measurable_stateBit
    · apply Filter.Eventually.of_forall
      intro ω
      simp only [hit, stateBit]
      split_ifs <;> norm_num

lemma mean_eq_nominal (hw : ∀ a, 0 ≤ w a) (hnc : L.NoClip w i j T) :
    (L.pairDemands T i j).mean (L.θ w) = L.nominal w i j T := by
  rw [L.pairDemands_mean, nominal]; apply Finset.sum_congr rfl; intro q hq
  exact congrArg₂ (· * ·)
    (L.enable_mass w (i, L.cell i q.1) (hw _) (hnc q hq).1)
    (L.enable_mass w (j, L.cell j q.2) (hw _) (hnc q hq).2)

lemma mean_le_nominal (hw : ∀ a, 0 ≤ w a) :
    (L.pairDemands T i j).mean (L.θ w) ≤ L.nominal w i j T := by
  rw [L.pairDemands_mean, nominal]; apply Finset.sum_le_sum; intro q hq
  refine mul_le_mul (L.theta_le w hw _) (L.theta_le w hw _) ?_ ?_
  · exact div_nonneg (L.enable w _).2.1 (Nat.cast_nonneg _)
  · exact mul_nonneg (hw _) (Nat.cast_nonneg _)

lemma rowCap_of_pairKernel {d : ℕ} (hij : i ≤ j) (hs : ∀ q ∈ T, q.1 + q.2 = n)
    (hk : ∀ h g u v, L.pairKernel i j T h g u v ≤ d) :
    ∀ k ∈ (L.pairDemands T i j).rows, ∀ u ω, (L.pairDemands T i j).rowCount k u ω ≤ (2:ℝ)*d := by
  classical
  intro k hku
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hku
  intro z ω
  change Option (L.State i) at z
  change (L.pairDemands T i j).rowCount (i,L.cell i a.val.1) z ω ≤ _
  rw [L.pairDemands_rowCount]
  unfold cell
  norm_cast
  convert! E66.row_card_cap T (L.want i) (L.want j) (L.M_pos i)
    (L.M_strictMono.monotone hij) hs (a.val.1 / L.M i) z (fun g ↦ ω (j,g)) (hk _) using 1
  congr 1; ext x; simp

lemma colWeight_le (hw : ∀ a, 0 ≤ w a) {c : ℝ} (hc₀ : 0 ≤ c) (hc : L.ColCap w i j T c) :
    ∀ k ∈ (L.pairDemands T i j).cols, ∀ v, (L.pairDemands T i j).colWeight (L.θ w) k v ≤ c := by
  classical
  intro k hv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
  intro v
  change Option (L.State j) at v
  change (L.pairDemands T i j).colWeight (L.θ w) (j,L.cell j a.val.2) v ≤ _
  rw [L.pairDemands_colWeight]
  cases v with
  | none => simpa using hc₀
  | some v =>
    simp only [Option.some.injEq]
    exact (Finset.sum_le_sum (fun q _ ↦ L.theta_le w hw _)).trans (hc _ v)
/-- All late cells compatible with tiny first summands lie in an interval of two cells. -/
lemma card_cols_le_two (hs : ∀ q ∈ T, q.1 + q.2 = n) (ha : ∀ q ∈ T, q.1 < L.M j) :
    (L.pairDemands T i j).cols.card ≤ 2 := by
  classical
  let R := n / L.M j
  let A := Finset.Icc (R-1) R
  have hsub : (L.pairDemands T i j).cols ⊆ A.image (fun v ↦ (j,v)) := by
    intro k hk
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hk
    apply Finset.mem_image_of_mem
    have he := hs q q.2
    have he' := ha q q.2
    have hlo : n ≤ q.val.2 + L.M j := by omega
    have hhi : q.val.2 ≤ n := by omega
    have h := Nat.div_le_div_right (c := L.M j) hlo
    rw [Nat.add_div_right _ (L.M_pos _)] at h
    exact Finset.mem_Icc.2 ⟨Nat.sub_le_of_le_add h, Nat.div_le_div_right hhi⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
    change (Finset.Icc (R-1) R).card ≤ _; rw [Nat.card_Icc]; omega))

/-- The exact local concentration estimate used for a family with uniformly small kernels.
Here the scale `t` only needs to dominate half the nominal mass. -/
theorem chosen_centered {t ε : ℝ} {K : ℕ} (hw : ∀ a, 0 ≤ w a) (hnc : L.NoClip w i j T)
    (hme : L.nominal w i j T ≤ 2*t) (he : 0 < ε) (he₁ : ε ≤ 1) (hK : 0 < K)
    (hij : i ≤ j) (hs : ∀ q ∈ T, q.1+q.2 = n)
    (hsep : ∀ q ∈ T, L.sides i j n (L.cell i q.1) (L.cell j q.2))
    (hk : ∀ h g u v, L.pairKernel i j T h g u v ≤ K) (hc : L.ColCap w i j T 1) :
    (L.law (L.enable w)).real {ω | ε*t ≤ |(L.chosen i j T ω : ℝ) - L.nominal w i j T|} ≤
      4 * exp (-(ε^2*t)/(128*K)) := by
  let A := L.pairDemands T i j
  have hmean := (L.mean_eq_nominal w i j T hw hnc)
  rw [← hmean]
  simp_rw [← L.pairCount_eq_chosen i j T]
  have hK' : (1:ℝ) ≤ 2*K := by exact_mod_cast (by omega : 1 ≤ 2*K)
  have h := A.centered (L.enable w) (L.sides_disjoint i j n T hsep) zero_lt_one hK' he he₁
    (hmean.le.trans hme) (L.rowCap_of_pairKernel i j n T hij hs hk)
    (L.colWeight_le w i j T hw zero_le_one hc)
  convert! h using 2
  ring_nf

/-- Local upper tail for the exceptional (noninjective) charts. -/
theorem chosen_sparse {t ε c β : ℝ} {K : ℕ} (hw : ∀ a, 0 ≤ w a)
    (ht : 1 ≤ t) (hme : L.nominal w i j T ≤ β^2*t) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hβ : 0 < β) (hsmall : β ≤ ε^2) (hl : 4 ≤ log (1/β)) (hc₀ : 0 < c) (hK : 0 < K)
    (hscale : ε*c ≤ β*(2*K)) (hgain : 80*K ≤ ε*log (ε/β^2))
    (hij : i ≤ j) (hs : ∀ q ∈ T, q.1+q.2 = n)
    (hsep : ∀ q ∈ T, L.sides i j n (L.cell i q.1) (L.cell j q.2))
    (hk : ∀ h g u v, L.pairKernel i j T h g u v ≤ K) (hc : L.ColCap w i j T c) :
    (L.law (L.enable w)).real {ω | ε*t ≤ (L.chosen i j T ω : ℝ)} ≤ exp (-(4*t)) := by
  simp_rw [← L.pairCount_eq_chosen i j T]
  apply (L.pairDemands T i j).sparse_exp_four (b := c) (d := 2*K) (β := β) (L.enable w)
    (L.sides_disjoint i j n T hsep) ht ((L.mean_le_nominal w i j T hw).trans hme)
    hβ he he₁ hsmall hl hc₀ (by positivity) hscale (by linarith)
    (L.rowCap_of_pairKernel i j n T hij hs hk) (L.colWeight_le w i j T hw hc₀.le hc)

/-- Local upper tail when the small summand is less than the late-cell length. No
per-event entropy reduction nor global expected value bound is used here. -/
theorem chosen_mid {z c t : ℝ} {K : ℕ} (hw : ∀ a, 0 ≤ w a) (hc₀ : 0 < c) (hK : 0 < K)
    (hz : 2*c < z) (hgain : 8*K*t ≤ z*(log (z/(2*c))-1))
    (hij : i < j) (hs : ∀ q ∈ T, q.1+q.2 = n) (ha : ∀ q ∈ T, q.1 < L.M j)
    (hk : ∀ h g u v, L.pairKernel i j T h g u v ≤ K) (hc : L.ColCap w i j T c) :
    (L.law (L.enable w)).real {ω | z ≤ (L.chosen i j T ω : ℝ)} ≤ exp (-(4*t)) := by
  let A := L.pairDemands T i j
  simp_rw [← L.pairCount_eq_chosen i j T]
  have hdet (ω : L.Sample) : (∑ k ∈ A.cols, A.colWeight (L.θ w) k (ω k)) ≤ 2*c := by
    calc ∑ k ∈ A.cols, A.colWeight (L.θ w) k (ω k) ≤ ∑ _ ∈ A.cols, c :=
           Finset.sum_le_sum (fun k h ↦ L.colWeight_le w i j T hw hc₀.le hc k h (ω k))
         _ = (A.cols.card:ℝ)*c := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast L.card_cols_le_two i j n T hs ha) hc₀.le
  refine (A.tiny (d := 2*K) (L.enable w) (L.pairDemands_disjoint T hij.ne) (by positivity)
    (by positivity : 0 < 2*c) hz (L.rowCap_of_pairKernel i j n T hij.le hs hk) hdet).trans ?_
  exact exp_le_exp.2 ((div_le_iff₀ (by positivity)).mpr (by linarith))
end
end E66.Layout
