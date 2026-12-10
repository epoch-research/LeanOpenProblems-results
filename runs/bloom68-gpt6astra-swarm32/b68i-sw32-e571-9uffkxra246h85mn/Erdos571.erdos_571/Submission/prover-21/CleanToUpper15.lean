import Submission.GoodPathSegments24
import Submission.UpperAlgebra9
import Submission.UpperThreshold26
import Submission.RegularizationFinal22

/-!
# From clean-path abundance and a light-path bound to the extremal upper bound

Both counting inputs concern precisely `locallyGoodSequences G f L n`, whose
members are maps `Fin (n + 1) → Fin N`.  A predicate on the threshold function
allows the light-path estimate to require positivity or monotonicity without
adding any graph-theoretic hypothesis.  The unrestricted corollary has exactly
the two counting hypotheses.
-/

namespace Erdos571.CleanToUpper15

open SimpleGraph GoodPaths24

variable {W : Type*}

open scoped Classical in
/-- Clean-path abundance, with any needed restrictions on the chosen thresholds. -/
def CleanPathAbundance (H : SimpleGraph W) (L n : ℕ)
    (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ f : ℕ → ℕ, ∃ δ₀ : ℕ, P f ∧ 1 ≤ δ₀ ∧
    ∀ (N δ : ℕ) (G : SimpleGraph (Fin N)), δ₀ ≤ δ →
      (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ K * δ) → H.Free G →
      (N : ℝ) * (δ : ℝ) ^ n ≤
        (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card

open scoped Classical in
/-- The light-path upper estimate is uniform over host order and maximum degree. -/
def LightPathBound (H : SimpleGraph W) (L n : ℕ) (r : ℝ)
    (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ f : ℕ → ℕ, P f → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N D : ℕ) (G : SimpleGraph (Fin N)),
      G.IsBipartite → H.Free G → (∀ v, G.degree v ≤ D) →
      ((locallyGoodSequences G f L n).card : ℝ) ≤
        C * (N : ℝ) ^ 2 * (D : ℝ) ^ r

open scoped Classical in
/-- The analytic integration for all balanced hosts, including the empty host.
The restriction `P` is shared by the two counting inputs; no other embedding
or counting hypothesis is used.  In fact nonnegativity of `r` is unnecessary. -/
theorem balanced_upper_of_clean_light_for
    (H : SimpleGraph W) (L n : ℕ) (r : ℝ) (P : (ℕ → ℕ) → Prop)
    (hr : r < (n : ℝ))
    (hclean : CleanPathAbundance H L n P)
    (hlight : LightPathBound H L n r P) :
    ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.IsBipartite → G.IsBalanced K → H.Free G →
        (G.edgeFinset.card : ℝ) ≤ C * (N : ℝ) ^ (1 + 1 / ((n : ℝ) - r)) := by
  classical
  intro K hK
  let k : ℕ := max 1 ⌈K⌉₊
  have hk : 1 ≤ k := le_max_left _ _
  have hKk : K ≤ (k : ℝ) :=
    (Nat.le_ceil K).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨f, δ₀, hf, hδ₀, hc⟩ := hclean k hk
  obtain ⟨A, hA, hl⟩ := hlight f hf
  let B : ℝ := ((2 : ℝ) ^ (n + 1) * A) * (k : ℝ) ^ r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : 0 < (n : ℝ) - r := sub_pos.mpr hr
  refine ⟨1 + K * (δ₀ : ℝ) + K * B ^ (1 / ((n : ℝ) - r)), by positivity, ?_⟩
  intro N G hbip hbal hfree
  have hbound := UpperThreshold26.card_edges_bound_of_eventual_degree_power G
    ((n : ℝ) - r) K (δ₀ : ℝ) B 1 ht hK.le (Nat.cast_nonneg _) hB hbal
  simp only [Fintype.card_fin, Nat.cast_one] at hbound
  apply hbound
  intro hN hδ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hδnat : δ₀ ≤ G.minDegree := by exact_mod_cast hδ
  have hδpos : (0 : ℝ) < G.minDegree := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hδ₀.trans hδnat))
  have hmax : ∀ v, G.degree v ≤ k * G.minDegree := by
    intro v
    have hv : (G.degree v : ℝ) ≤ (k : ℝ) * G.minDegree := calc
      (G.degree v : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree v
      _ ≤ K * G.minDegree := hbal
      _ ≤ (k : ℝ) * G.minDegree :=
        mul_le_mul_of_nonneg_right hKk (Nat.cast_nonneg _)
    exact_mod_cast hv
  have hcG := hc N G.minDegree G hδnat G.minDegree_le_degree hmax hfree
  have hlG := hl N (k * G.minDegree) G hbip hfree hmax
  have hcounts := hcG.trans (mul_le_mul_of_nonneg_left hlG
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)))
  have hcount : 1 * (G.minDegree : ℝ) ^ n ≤
      ((2 : ℝ) ^ (n + 1) * A) * (N : ℝ) * ((k : ℝ) * G.minDegree) ^ r := by
    apply (mul_le_mul_iff_right₀ hNpos).mp
    calc
      (N : ℝ) * (1 * (G.minDegree : ℝ) ^ n) =
          (N : ℝ) * (G.minDegree : ℝ) ^ n := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) *
          (A * (N : ℝ) ^ 2 * ((k * G.minDegree : ℕ) : ℝ) ^ r) := hcounts
      _ = (N : ℝ) * (((2 : ℝ) ^ (n + 1) * A) * (N : ℝ) *
          ((k : ℝ) * G.minDegree) ^ r) := by rw [Nat.cast_mul]; ring
  have hpower := Erdos571UpperAlgebra.rpow_le_of_count_bound
    (by norm_num : (0 : ℝ) < 1) hδpos (Nat.cast_nonneg k) hcount
  simpa only [div_one, B] using hpower

open scoped Classical in
/-- The unrestricted two-hypothesis version of the balanced-host upper bound. -/
theorem balanced_upper_of_clean_light
    (H : SimpleGraph W) (L n : ℕ) (r : ℝ) (hr : r < (n : ℝ))
    (hclean : ∀ K : ℕ, 1 ≤ K → ∃ f : ℕ → ℕ, ∃ δ₀ : ℕ, 1 ≤ δ₀ ∧
      ∀ (N δ : ℕ) (G : SimpleGraph (Fin N)), δ₀ ≤ δ →
        (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ K * δ) → H.Free G →
        (N : ℝ) * (δ : ℝ) ^ n ≤
          (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card)
    (hlight : ∀ f : ℕ → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N D : ℕ) (G : SimpleGraph (Fin N)),
        G.IsBipartite → H.Free G → (∀ v, G.degree v ≤ D) →
        ((locallyGoodSequences G f L n).card : ℝ) ≤
          C * (N : ℝ) ^ 2 * (D : ℝ) ^ r) :
    ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.IsBipartite → G.IsBalanced K → H.Free G →
        (G.edgeFinset.card : ℝ) ≤ C * (N : ℝ) ^ (1 + 1 / ((n : ℝ) - r)) := by
  apply balanced_upper_of_clean_light_for H L n r (fun _ => True) hr
  · intro K hK
    obtain ⟨f, δ₀, hδ₀, hc⟩ := hclean K hK
    exact ⟨f, δ₀, trivial, hδ₀, hc⟩
  · intro f _
    exact hlight f

open scoped Classical in
/-- Unconditional regularization turns the two path-counting inputs into the
global extremal-number upper bound.  Positivity/monotonicity requirements on
thresholds may be supplied through `P`. -/
theorem isBigO_extremalNumber_of_clean_light_for
    (H : SimpleGraph W) (L n : ℕ) (r : ℝ) (P : (ℕ → ℕ) → Prop)
    (hr : r < (n : ℝ))
    (hclean : CleanPathAbundance H L n P)
    (hlight : LightPathBound H L n r P) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (extremalNumber N H : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 + 1 / ((n : ℝ) - r))) := by
  have hα : (1 : ℝ) < 1 + 1 / ((n : ℝ) - r) :=
    lt_add_of_pos_right 1 (one_div_pos.mpr (sub_pos.mpr hr))
  exact Regularization.isBigO_extremalNumber_of_bipartite_regular_bound H
    (1 + 1 / ((n : ℝ) - r)) hα
    (balanced_upper_of_clean_light_for H L n r P hr hclean hlight)

open scoped Classical in
/-- Global upper integration conditional only on clean-path abundance and the
upper count for the same locally good family.  There is no regularization
hypothesis, no positive-order hypothesis, and no restriction on `f`. -/
theorem isBigO_extremalNumber_of_clean_light
    (H : SimpleGraph W) (L n : ℕ) (r : ℝ) (hr : r < (n : ℝ))
    (hclean : ∀ K : ℕ, 1 ≤ K → ∃ f : ℕ → ℕ, ∃ δ₀ : ℕ, 1 ≤ δ₀ ∧
      ∀ (N δ : ℕ) (G : SimpleGraph (Fin N)), δ₀ ≤ δ →
        (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ K * δ) → H.Free G →
        (N : ℝ) * (δ : ℝ) ^ n ≤
          (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card)
    (hlight : ∀ f : ℕ → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N D : ℕ) (G : SimpleGraph (Fin N)),
        G.IsBipartite → H.Free G → (∀ v, G.degree v ≤ D) →
        ((locallyGoodSequences G f L n).card : ℝ) ≤
          C * (N : ℝ) ^ 2 * (D : ℝ) ^ r) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (extremalNumber N H : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 + 1 / ((n : ℝ) - r))) := by
  have hα : (1 : ℝ) < 1 + 1 / ((n : ℝ) - r) :=
    lt_add_of_pos_right 1 (one_div_pos.mpr (sub_pos.mpr hr))
  exact Regularization.isBigO_extremalNumber_of_bipartite_regular_bound H
    (1 + 1 / ((n : ℝ) - r)) hα
    (balanced_upper_of_clean_light H L n r hr hclean hlight)

end Erdos571.CleanToUpper15
