import Submission.RateBlocks
import Submission.PredictionBlock

/-!
# Prediction implies arbitrarily small rate

Use the coarse observations from `blocks` to propagate the tracking
relation from `track_block`. The extra cost of starting it at time zero
need not be uniform in the block size: we pay it only once.
-/

open MeasureTheory Filter Set
noncomputable section
namespace HN.Harm
namespace Coding

private lemma Marks.propagate {K : Set X} {L k : ℕ} {χ ψ : X} (h : Marks K L k χ ψ)
    {P : ℕ → Prop} (hP : P k)
    (step : ∀ t, P t → dist (obs (rho^(t+1)) χ) (obs (rho^(t+1)) ψ) < 1/100 → P (t+1))
    (predict : ∀ t, P t → rot t χ ∈ K → rot t ψ ∈ K → ∀ i ≤ L, P (t+i)) :
    ∀ i ≤ L, P (k+i) := by
  obtain ⟨j,hj,hend⟩ := h
  have start (i : ℕ) (hi : i ≤ j) : P (k+i) := by
    induction i with
    | zero => exact hP
    | succ i ih => exact step (k+i) (ih (by omega)) (hj (i+1) hi)
  intro i hi
  rcases le_total i j with hij|hji
  · exact start i hij
  rcases hend with hL|⟨hχ,hψ⟩
  · exact start i (hi.trans hL)
  rw [show k+i = k+j+(i-j) by omega]
  exact predict _ (start j le_rfl) hχ hψ _ (by omega)

private lemma iterate {L n : ℕ} {P : ℕ → Prop} (start : P 0)
    (step : ∀ i : Fin n, P (i.val*L) → ∀ j ≤ L, P (i.val*L+j)) :
    ∀ t ≤ n*L, P t := by
  suffices ∀ m ≤ n, ∀ t ≤ m*L, P t from this n le_rfl
  intro m hm
  induction m with
  | zero => simpa
  | succ m ih =>
    intro t ht
    rw [Nat.succ_mul] at ht
    rcases le_total t (m*L) with h|h
    · exact ih (by omega) t h
    rw [← Nat.add_sub_of_le h]
    exact step ⟨m,hm⟩ (ih (by omega) _ le_rfl) _ (by omega)

def record (S : Book X) (W : ℕ → Book X) (L n : ℕ) :=
  S.pair (Book.many fun i : Fin n => W (i.val * L))

lemma shadow {K : Set X} (hk : IsCompact K) (hp : Predicts K) {δ : ℝ} (hδ : 0 < δ)
    (L : ℕ) (W : ℕ → Book X) (hW : ∀ k χ ψ, (W k).tag χ = (W k).tag ψ → Marks K L k χ ψ) :
    ∃ S : Book X, ∀ n N : ℕ, N ≤ n*L → (record S W L n).Shadows K id N δ := by
  obtain ⟨P,z,s,hs,hstart,hout,hstep,hpred⟩ := track_block hk hp L hδ
  obtain ⟨S,hS⟩ := net hk.measurableSet z hs
  refine ⟨S,?_⟩
  intro n N hn χ _ ψ _ he j hj
  obtain ⟨he₀,he₁⟩ := Book.pair_tag.mp he
  have h₀ := hstart χ ψ (hS χ ψ he₀).1
  apply hout
  refine iterate (P := fun i => P i χ ψ) h₀ ?_ j (hj.le.trans hn)
  intro i hi
  exact (hW _ χ ψ (Book.many_tag.mp he₁ i)).propagate hi
    (fun t => hstep t χ ψ) (fun t => hpred t χ ψ)

lemma price {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X} {a : ℝ}
    (S : Book X) {L : ℕ} {W : ℕ → Book X} (hW : ∀ k, (∫ χ in K, (W k).price χ ∂μ) ≤ a * L)
    (n : ℕ) : (∫ χ in K, (record S W L n).price χ ∂μ) ≤ (∫ χ in K, S.price χ ∂μ) + a * (n*L) := by
  unfold record
  simp_rw [Book.pair_price, Book.many_price]
  rw [integral_add (S.integrable _) (integrable_finsetSum _ fun i _ => (W _).integrable _),
    integral_finsetSum _ fun i _ => (W _).integrable _]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i : Fin n, a * L := Finset.sum_le_sum fun i _ => hW _
    _ = _ := by rw [Fin.sum_const,nsmul_eq_mul]; ring

end Coding

open Coding in
/-- A predictable compact set in a radial law has negligible description
cost per trajectory step. -/
theorem Predicts.cheap {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X}
    (hp : Predicts K) (hk : IsCompact K) (hr : Radial μ) : Cheap μ K id := by
  intro δ hδ a ha
  obtain ⟨L,hL,W,hW,hm⟩ := blocks hr hk.measurableSet (half_pos ha)
  obtain ⟨S,hS⟩ := shadow hk hp hδ L W hm
  have hl : ∀ᶠ N : ℕ in atTop,
      (∫ χ in K, S.price χ ∂μ) + (a/2)*L < (a/2)*N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ha)).eventually
      (eventually_gt_atTop _)
  filter_upwards [hl] with N hN
  let n := N / L + 1
  have h₁ : N ≤ n*L := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hL).le
  have h₂ : (n:ℝ)*L ≤ N+(L:ℝ) := by
    exact_mod_cast (show n * L ≤ N+L by
      rw [show n = N/L + 1 by rfl, Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self N L) _)
  refine ⟨_,hS n N h₁,(price S hW n).trans ?_⟩
  linarith only [hN, mul_le_mul_of_nonneg_left h₂ (half_pos ha).le]

end HN.Harm
