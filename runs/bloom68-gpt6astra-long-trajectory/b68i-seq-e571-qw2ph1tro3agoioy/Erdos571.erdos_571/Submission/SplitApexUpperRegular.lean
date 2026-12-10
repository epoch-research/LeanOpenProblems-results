import Submission.SplitApexUpperFinite
import Submission.DensificationCut

/-!
# All-orders constants and unrestricted almost-regular hosts

Small parent orders are explicitly absorbed. The fixed-ratio bipartite bound
is obtained with all thresholds fixed before the host. A maximum cut retains
half of every degree and doubles the balance ratio; an integer ceiling pays
that ratio. Thus the existing unrestricted `BalancedMinDegreeBound` wrapper
applies, including empty and edgeless hosts.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset Filter Asymptotics

/-- Eventual Big-O implies a single all-orders coefficient, even for empty
links. The finitely many small positive orders are paid by a square bound. -/
theorem all_orders_of_upper {V : Type*} (B : SimpleGraph V) {β : ℚ}
    (hβ : 0 ≤ β) (hupper : Upper B β) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+(β:ℝ)) := by
  have hb : 0 < 1+(β:ℝ) := by
    have h : (0:ℝ) ≤ β := by exact_mod_cast hβ
    linarith
  obtain ⟨c,hc,hbound⟩ := hupper.exists_pos
  have he : ∀ᶠ N : ℕ in atTop, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+(β:ℝ)) := by
    filter_upwards [hbound.bound] with N hN
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hN
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let C : ℝ := c+(N:ℝ)^2+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro m
  by_cases hm : N ≤ m
  · exact (hN m hm).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; nlinarith [sq_nonneg (N:ℝ)]) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hsqN : extremalNumber m B ≤ m^2 := by
      rw [←Fintype.card_fin m,extremalNumber_le_iff]
      intro G _ _
      exact G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
    have hsq : (extremalNumber m B : ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hsqN
    by_cases hm0 : m = 0
    · subst m
      have hz : (extremalNumber 0 B : ℝ) ≤ 0 := by simpa using hsq
      exact hz.trans (by positivity)
    · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hmN : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
      have hp : 1 ≤ (m:ℝ)^(1+(β:ℝ)) := Real.one_le_rpow hm1 hb.le
      have hh : (m:ℝ)^2 ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact hsq.trans (hh.trans (by nlinarith))

/-- A single fixed coefficient controls all bipartite integer-ratio hosts.
The small minimum-degree case and the empty host are included literally. -/
theorem exists_bipartite_minDegree_bound (library : EnvelopeBadPathLibrary)
    {V : Type} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hB : B.Connected) (hedge : ∃ x y, B.Adj x y)
    (n K : ℕ) (hK : 1 ≤ K) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      (∀ v, G.degree v ≤ K*G.minDegree) → G.IsBipartite → (envelope σ n).Free G →
      (G.minDegree:ℝ) ≤ M*(Fintype.card W:ℝ)^(gamma n β) := by
  obtain ⟨F,D,hD,hF,_,hsource⟩ := clean_source library B σ hedge n K hK
  let A : ℝ := (2*linkCoefficient F n K c β)^(gamma n β)
  have hA : 0 ≤ A := Real.rpow_nonneg (mul_nonneg (by norm_num) (linkCoefficient_nonneg F n K hc)) _
  let M : ℝ := (D:ℝ)+A+1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro W _ G hmax hb hf
  cases isEmpty_or_nonempty W
  · rw [G.minDegree_of_subsingleton,Nat.cast_zero]
    exact mul_nonneg hM.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hN1 : (1:ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos
    have hNp : 1 ≤ (Fintype.card W:ℝ)^(gamma n β) := Real.one_le_rpow hN1 (gamma_pos n hβ1).le
    by_cases hd : D ≤ G.minDegree
    · have hlo := hsource W G G.minDegree hd G.minDegree_le_degree hmax hb hf
      have hbig := degree_bound_of_clean_count B σ G hB F (by omega) n K G.minDegree
        (by omega) hc hβ hβ1 hupper hmax hf hlo
      have hAM : A ≤ M := by dsimp [M]; nlinarith [Nat.cast_nonneg (α := ℝ) D]
      exact hbig.trans (mul_le_mul_of_nonneg_right hAM (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hdD : (G.minDegree:ℝ) ≤ D := by exact_mod_cast (show G.minDegree ≤ D by omega)
      have hDM : (D:ℝ) ≤ M := by dsimp [M]; linarith
      exact (hdD.trans hDM).trans (le_mul_of_one_le_right hM.le hNp)

/-- One integer ratio is chosen AFTER the real wrapper ratio and BEFORE all
bad-path thresholds. There is no host dependence in this ceiling. -/
def integerRatio (K : ℝ) : ℕ := ⌈2*K⌉₊+1

theorem integerRatio_ge_one (K : ℝ) : 1 ≤ integerRatio K := by unfold integerRatio; omega

theorem integerRatio_bound (K : ℝ) : 2*K ≤ (integerRatio K:ℝ) := by
  have h := Nat.le_ceil (2*K)
  unfold integerRatio
  push_cast
  linarith

/-- Maximum-cut reduction yields precisely the existing unrestricted wrapper
hypothesis, not a bespoke bipartite-only regularization assumption. -/
theorem exists_balanced_minDegree_bound (library : EnvelopeBadPathLibrary)
    {V : Type} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hB : B.Connected) (hedge : ∃ x y, B.Adj x y)
    (n : ℕ) (K : ℝ) (hK : 1 ≤ K) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      Regularization.BalancedMinDegreeBound (envelope σ n) K C (gamma n β) m := by
  obtain ⟨M,hM,hbound⟩ := exists_bipartite_minDegree_bound library B σ hB hedge n
    (integerRatio K) (integerRatio_ge_one K) hc hβ hβ1 hupper
  refine ⟨2*M,by positivity,?_⟩
  intro m G hAdj hf hbal
  have hinst : (fun x y => Classical.propDecidable (G.Adj x y)) = hAdj := Subsingleton.elim _ _
  subst hAdj
  obtain ⟨side,hJ,hmin⟩ := Densification.exists_balanced_cut G (by linarith) hbal
  let J := Densification.cutGraph G side
  have hmax : ∀ v, J.degree v ≤ integerRatio K*J.minDegree := by
    intro v
    have hm : (J.degree v:ℝ) ≤ (integerRatio K:ℝ)*(J.minDegree:ℝ) := by
      calc
        _ ≤ (J.maxDegree:ℝ) := by exact_mod_cast J.degree_le_maxDegree v
        _ ≤ 2*K*(J.minDegree:ℝ) := hJ
        _ ≤ _ := mul_le_mul_of_nonneg_right (integerRatio_bound K) (Nat.cast_nonneg _)
    exact_mod_cast hm
  have hb : J.IsBipartite := Densification.proper_isBipartite (Densification.cutGraph_proper G side)
  have hfree : (envelope σ n).Free J := Densification.cutGraph_free _ _ _ hf
  have hu := hbound (Fin m) J hmax hb hfree
  simp only [Fintype.card_fin] at hu
  change (G.minDegree:ℝ) ≤ 2*(J.minDegree:ℝ) at hmin
  nlinarith

/-- Full upper conversion from an all-orders ordinary parent estimate. The
only non-elementary combinatorial input is the explicit library parameter. -/
theorem envelope_upper_of_all_orders (library : EnvelopeBadPathLibrary)
    {V : Type} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hB : B.Connected) (hedge : ∃ x y, B.Adj x y)
    (n : ℕ) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β)) :
    IsBigO atTop (fun N : ℕ => (extremalNumber N (envelope σ n):ℝ))
      (fun N : ℕ => (N:ℝ)^(1+gamma n β)) := by
  obtain ⟨K,hK,hwrap⟩ := Regularization.almost_regular_upper_wrapper (gamma n β)
    (gamma_pos n hβ1) (gamma_lt_one n hβ1)
  obtain ⟨C,_,hC⟩ := exists_balanced_minDegree_bound library B σ hB hedge n K hK hc hβ hβ1 hupper
  exact hwrap _ (envelope σ n) C (Eventually.of_forall hC)

end Erdos571.SplitApex.Open
