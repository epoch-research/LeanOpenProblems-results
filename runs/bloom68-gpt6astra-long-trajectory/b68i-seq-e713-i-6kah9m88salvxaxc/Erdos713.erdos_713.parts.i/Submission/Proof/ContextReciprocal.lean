import Submission.Proof.ContextWeighted

/-! Reciprocal transport is derived from actual intersection incidences. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Each integer intersection has its OWN reciprocal, never the reciprocal
of an averaged intersection size. Truncated subtraction is in ℕ. -/
noncomputable def reciprocalKernel (τ : ℝ) (z : ℕ) : ℝ :=
  (1 - τ * (z - 3 : ℕ)) / (z : ℝ)

noncomputable def localNumerator (w : V → V → ℝ) (τ : ℝ) (x : V) : ℝ :=
  ∑ C ∈ through J H x, ∑ D ∈ through J H x,
    reciprocalKernel τ (overlap C D) * pairWeight J H w C D

/-- Zero at original isolates, without deleting them from the vertex type. -/
noncomputable def qW (w : V → V → ℝ) (τ : ℝ) (x : V) : ℝ :=
  localNumerator J H w τ x / (J.degree x : ℝ)^2

theorem through_empty_of_degree_zero (h : LocallyClustered J H) {x : V} (hd : J.degree x = 0) :
    through J H x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  have ht := t_pos ((mem_through _ _ _ _).mp hC).1
  have hle : t J H C ≤ ∑ D ∈ through J H x, t J H D :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
  rw [← degree_eq_sum_t J H h x, hd] at hle
  omega

theorem qW_isolate (w : V → V → ℝ) (τ : ℝ) {x : V} (hd : J.degree x = 0) :
    qW J H w τ x = 0 := by simp [qW, hd]

theorem degree_sq_mul_qW (h : LocallyClustered J H) (w : V → V → ℝ) (τ : ℝ) (x : V) :
    (J.degree x : ℝ)^2 * qW J H w τ x = localNumerator J H w τ x := by
  by_cases hd : J.degree x = 0
  · simp [qW, hd, localNumerator, through_empty_of_degree_zero J H h hd]
  · exact mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hd))

/-- Whole support/root incidences are precisely original neighbors, with the
actual whole context at the reverse endpoint. -/
theorem sum_through_roots {A : Type*} [AddCommMonoid A] (h : LocallyClustered J H)
    (x : V) (f : Finset V → V → A) :
    (∑ C ∈ through J H x, ∑ u ∈ rootPool J H C, f C u) =
      ∑ u ∈ J.neighborFinset x, f (cell J H u x) u := by
  rw [← rootPools_cover J H h x, Finset.sum_biUnion (rootPools_pairwise_disjoint J H h x)]
  apply Finset.sum_congr rfl
  intro C hC
  apply Finset.sum_congr rfl
  intro u hu
  rw [← part_eq_cell h ((mem_rootPool _ _ _ _).mp hu) ((mem_through _ _ _ _).mp hC).2]

theorem sum_through_pairs_roots {A : Type*} [AddCommMonoid A] (h : LocallyClustered J H)
    (x : V) (f : Finset V → Finset V → V → V → A) :
    (∑ C ∈ through J H x, ∑ D ∈ through J H x,
      ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D, f C D u v) =
    ∑ u ∈ J.neighborFinset x, ∑ v ∈ J.neighborFinset x,
      f (cell J H u x) (cell J H v x) u v := by
  calc
    _ = ∑ C ∈ through J H x, ∑ u ∈ rootPool J H C,
        ∑ D ∈ through J H x, ∑ v ∈ rootPool J H D, f C D u v := by
      apply Finset.sum_congr rfl
      intro C _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [sum_through_roots J H h]
      apply Finset.sum_congr rfl
      intro u _
      exact sum_through_roots J H h x _

/-- The local numerator really is the weighted sum over pairs of actual
neighbors. Its contexts are determined by those neighbors, not independent roles. -/
theorem localNumerator_eq_neighbors (h : LocallyClustered J H)
    (w : V → V → ℝ) (τ : ℝ) (x : V) :
    localNumerator J H w τ x =
      ∑ u ∈ J.neighborFinset x, ∑ v ∈ J.neighborFinset x,
        w u v * reciprocalKernel τ (overlap (cell J H u x) (cell J H v x)) := by
  calc
    _ = ∑ C ∈ through J H x, ∑ D ∈ through J H x,
        ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D,
          w u v * reciprocalKernel τ (overlap C D) := by
      simp only [localNumerator, pairWeight, Finset.mul_sum, mul_comm]
    _ = _ := sum_through_pairs_roots J H h x _

theorem qW_eq_neighbors (h : LocallyClustered J H) (w : V → V → ℝ) (τ : ℝ) (x : V) :
    qW J H w τ x =
      (∑ u ∈ J.neighborFinset x, ∑ v ∈ J.neighborFinset x,
        w u v * reciprocalKernel τ (overlap (cell J H u x) (cell J H v x))) /
          (J.degree x : ℝ)^2 := by
  rw [qW, localNumerator_eq_neighbors J H h]

theorem reciprocal_point_balance (τ zweight : ℝ) (z : ℕ) :
    (z : ℝ) * (reciprocalKernel τ z * zweight) =
      (if 0 < z then zweight else 0) - τ * (z - 3 : ℕ) * zweight := by
  by_cases hz : z = 0
  · subst z; simp [reciprocalKernel]
  · have hp : 0 < z := Nat.pos_of_ne_zero hz
    have hzr : (z : ℝ) ≠ 0 := by exact_mod_cast hz
    rw [if_pos hp, reciprocalKernel]
    field_simp

/-- Exact weighted reciprocal incidence identity BEFORE normalization. -/
theorem sum_localNumerator (w : V → V → ℝ) (τ : ℝ) :
    (∑ x : V, localNumerator J H w τ x) = Qw J H w - τ * Pw J H w := by
  have he (x : V) : localNumerator J H w τ x =
      ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
        if x ∈ C ∧ x ∈ D then reciprocalKernel τ (overlap C D) * pairWeight J H w C D else 0 := by
    simp only [localNumerator, through, Finset.sum_filter, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  simp_rw [he]
  rw [sum_intersection_points]
  simp only [nsmul_eq_mul, reciprocal_point_balance, Qw, Pw,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The desired weighted identity is a theorem of actual graphs, not a premise.
It holds for arbitrary real τ and real root weights; positivity is separate. -/
theorem weighted_reciprocal_identity (h : LocallyClustered J H) (w : V → V → ℝ) (τ : ℝ) :
    (∑ x : V, (J.degree x : ℝ)^2 * qW J H w τ x) = Qw J H w - τ * Pw J H w := by
  simp_rw [degree_sq_mul_qW J H h]
  exact sum_localNumerator J H w τ

/-- A sufficient pointwise kernel-positivity condition, isolated from the exact
identity. It can be discharged by a finite rank cap and the chosen τ. -/
theorem qW_nonneg (w : V → V → ℝ) (τ : ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (hf : ∀ C ∈ contexts J H, ∀ D ∈ contexts J H,
      0 ≤ reciprocalKernel τ (overlap C D)) (x : V) : 0 ≤ qW J H w τ x := by
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro C hC
  apply Finset.sum_nonneg
  intro D hD
  apply mul_nonneg (hf C ((mem_through _ _ _ _).mp hC).1 D ((mem_through _ _ _ _).mp hD).1)
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hw u v

/-- The usual small τ condition follows from the actual local cap. -/
theorem reciprocalKernel_nonneg_of_rank {R : ℕ} (hr : RankBound J H R) (τ : ℝ)
    (hτ : 0 ≤ τ) (hcap : τ * (R - 3 : ℕ) ≤ 1)
    {C D : Finset V} (hC : C ∈ contexts J H) :
    0 ≤ reciprocalKernel τ (overlap C D) := by
  have hc : overlap C D ≤ R :=
    (Finset.card_le_card Finset.inter_subset_left).trans (context_rank_le hr hC)
  have hs : (↑(overlap C D - 3) : ℝ) ≤ ↑(R - 3) := by
    exact_mod_cast Nat.sub_le_sub_right hc 3
  exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hs hτ).trans hcap)) (Nat.cast_nonneg _)

theorem qW_nonneg_of_rank {R : ℕ} (hr : RankBound J H R)
    (w : V → V → ℝ) (τ : ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (hτ : 0 ≤ τ) (hcap : τ * (R - 3 : ℕ) ≤ 1) (x : V) : 0 ≤ qW J H w τ x :=
  qW_nonneg J H w τ hw (fun _ hC _ _ => reciprocalKernel_nonneg_of_rank J H hr τ hτ hcap hC) x

/-- A weighted finite Cauchy inequality whose second factor is the PROVED
actual reciprocal moment, not a supplied moment variable. -/
theorem reciprocal_weighted_cauchy (h : LocallyClustered J H)
    (w : V → V → ℝ) (τ : ℝ) (hq : ∀ x, 0 ≤ qW J H w τ x) (α : V → ℝ) :
    (∑ x : V, α x * ((J.degree x : ℝ) * Real.sqrt (qW J H w τ x)))^2 ≤
      (∑ x : V, (α x)^2) * (Qw J H w - τ * Pw J H w) := by
  have he : (∑ x : V, ((J.degree x : ℝ) * Real.sqrt (qW J H w τ x))^2) =
      Qw J H w - τ * Pw J H w := by
    simp only [mul_pow]
    simp_rw [Real.sq_sqrt (hq _)]
    exact weighted_reciprocal_identity J H h w τ
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) α
    (fun x => (J.degree x : ℝ) * Real.sqrt (qW J H w τ x))
  rwa [he] at hc

theorem reciprocal_cauchy (h : LocallyClustered J H)
    (w : V → V → ℝ) (τ : ℝ) (hq : ∀ x, 0 ≤ qW J H w τ x) :
    (∑ x : V, (J.degree x : ℝ) * Real.sqrt (qW J H w τ x))^2 ≤
      (Fintype.card V : ℝ) * (Qw J H w - τ * Pw J H w) := by
  simpa using reciprocal_weighted_cauchy J H h w τ hq (fun _ => 1)

/-- Transfer API for a future finite color certificate. The local inequalities
must be PROVED on actual vertices; this theorem does not assert any certificate.
The potential is evaluated at actual oriented-edge endpoint orders and cancels
by ordinary reversal. All original isolates remain in every vertex sum. -/
theorem actual_certificate_transfer {Color : Type*} (h : LocallyClustered J H)
    (w : V → V → ℝ) (τ : ℝ) (hq : ∀ x, 0 ≤ qW J H w τ x)
    (color : V → Color) (θ : (Color × ℕ) → (Color × ℕ) → ℝ)
    (hθ : ∀ s t, θ s t = -θ t s) (α target : V → ℝ)
    (htarget : 0 ≤ ∑ x : V, target x)
    (hlocal : ∀ x, target x + (∑ y ∈ J.neighborFinset x,
      θ (color x, endpointOrder J H x y) (color y, endpointOrder J H y x)) ≤
        α x * ((J.degree x : ℝ) * Real.sqrt (qW J H w τ x))) :
    (∑ x : V, target x)^2 ≤ (∑ x : V, (α x)^2) * (Qw J H w - τ * Pw J H w) := by
  have hs := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => hlocal x)
  rw [Finset.sum_add_distrib, endpoint_potential_cancellation J H color θ hθ, add_zero] at hs
  have hsq := (sq_le_sq₀ htarget (htarget.trans hs)).mpr hs
  exact hsq.trans (reciprocal_weighted_cauchy J H h w τ hq α)

/-- The same transfer with the single actual root-pair error substituted.
No finite-cap-six certificate, local inequality, or full-three repair is assumed
implicitly: the still-required local inequality is explicit in the type. -/
theorem actual_certificate_budget_transfer {Color : Type*} (h : LocallyClustered J H)
    {R : ℕ} (hr : RankBound J H R) (w : V → V → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hq : ∀ x, 0 ≤ qW J H w τ x) (Wmin Wmax : ℝ) (hmax : 0 ≤ Wmax)
    (hw : ∀ u v, 0 ≤ w u v) (hmin : ∀ u v, Wmin ≤ w u v) (hwmax : ∀ u v, w u v ≤ Wmax)
    (color : V → Color) (θ : (Color × ℕ) → (Color × ℕ) → ℝ)
    (hθ : ∀ s t, θ s t = -θ t s) (α target : V → ℝ)
    (htarget : 0 ≤ ∑ x : V, target x)
    (hlocal : ∀ x, target x + (∑ y ∈ J.neighborFinset x,
      θ (color x, endpointOrder J H x y) (color y, endpointOrder J H y x)) ≤
        α x * ((J.degree x : ℝ) * Real.sqrt (qW J H w τ x))) :
    (∑ x : V, target x)^2 ≤ (∑ x : V, (α x)^2) *
      ((∑ u : V, ∑ v : V, w u v) +
        Wmax * (4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ)) -
          τ * Wmin * (P3 J H : ℝ)) := by
  have hb := Qw_budget J H h hr w Wmax hmax hw hwmax
  have hp := mul_le_mul_of_nonneg_left (Pw_lower J H w Wmin hmin) hτ
  have hbound : Qw J H w - τ * Pw J H w ≤
      (∑ u : V, ∑ v : V, w u v) +
        Wmax * (4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ)) -
          τ * Wmin * (P3 J H : ℝ) := by nlinarith
  exact (actual_certificate_transfer J H h w τ hq color θ hθ α target htarget hlocal).trans
    (mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end ActualContext
