import Submission.CapFertileFinite

/-! Uniform order thresholds and little-o reductions. Every cutoff and every
auxiliary threshold is chosen before n, and the bounded-pool input is used only
at one such pair of thresholds for each requested error. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

/-- The fixed preparation bounds used by the wedge estimates; isolated vertices
remain in the order n and are not subject to the positive-degree lower bound. -/
structure Prepared {n : ℕ} (G : Graph n) (a b : ℝ) (C : ℝ → ℕ) : Prop where
  free : H.Free G
  lower : ∀ l, 0<G.degree l → a*Real.sqrt n ≤ G.degree l
  upper : ∀ l, G.degree l ≤ b*Real.sqrt n
  hot_bound : ∀ r : ℝ, 0<r → ∀ x, (hot G r x).card ≤ C r

lemma eventually_adj_sparse (b β : ℝ) (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, (∀ v, G.degree v ≤ b*Real.sqrt n) → pairCount G.Adj ≤ β*(n:ℝ)^2 := by
  filter_upwards [sqrt_eventually β b hβ] with n hn
  intro G hD; rw [pairCount_adj]
  have hd : b*Real.sqrt n ≤ β*n := by
    have h := mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg (n:ℝ))
    rwa [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at h
  calc
    _ ≤ ∑ _v : Fin n, β*n := sum_le_sum (fun v _ => (hD v).trans hd)
    _ = _ := by simp [sq]; ring

lemma total_rootWeight_le {n : ℕ} (G : Graph n) (b : ℝ) (hD : ∀ v, G.degree v ≤ b*Real.sqrt n) :
    rootWeight G (fun _ _ => True) ≤ b^2*(n:ℝ)^2 := by
  apply (all_rootWeight_le_sq G _ hD).trans_eq
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring

lemma choose_cutoff (k₁ k₂ : ℕ) (x : ℝ) : ∃ K : ℕ, 0<K ∧ k₁ ≤ K ∧ k₂ ≤ K ∧ x ≤ K := by
  obtain ⟨j,hj⟩ := exists_nat_ge x
  refine ⟨k₁+k₂+j+1,by omega,by omega,by omega,hj.trans ?_⟩
  exact_mod_cast (show j ≤ k₁+k₂+j+1 by omega)

/-- Finite-input version of the asymptotic barrier: after choosing K,η,β, it
suffices to check a *single* bounded-pool count in each host. -/
theorem eventually_high_reduction (a b ε : ℝ) (ha : 0<a) (hb : 0<b) (hε : 0<ε) (C : ℝ → ℕ) :
    ∃ K : ℕ, ∃ η β : ℝ, 0<η ∧ 0<β ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, Prepared G a b C →
      pairCount (manyAux G K η) ≤ β*(n:ℝ)^2 →
      rootWeight G (fun p q => t+2 ≤ code G p q) ≤ 16*rootWeight G (fun p q => code G p q ≤ 2) + ε*(n:ℝ)^2 := by
  let δ := ε/4; have hδ : 0<δ := by dsimp [δ]; positivity
  let η := a/4; have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL⟩ := eventually_nonrobust_few a ha C
  obtain ⟨k,hk⟩ := eventually_robust_tail δ b hδ hb
  obtain ⟨K,hK,hKc,hKr,hcost⟩ := choose_cutoff (graftSize+t+2) k ((L:ℝ)*b^2/δ)
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  let β := δ/K; have hβ : 0<β := div_pos hδ hK'
  have hrate : ((L:ℝ)/K)*b^2 ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hK']; linarith only [(div_le_iff₀ hδ).mp hcost]
  have hKβ : (K:ℝ)*β = δ := by dsimp only [β]; field_simp
  refine ⟨K,η,β,hη,hβ,?_⟩
  filter_upwards [hL,hk,sqrt_eventually η K hη,sqrt_eventually a 8 ha,eventually_adj_sparse b β hβ]
    with n hf ht hn hn' hadj
  intro G hprep hdense
  have hdeg (l : Fin n) (hl : 0<G.degree l) : 8 ≤ G.degree l := by
    have h : (8:ℝ) ≤ G.degree l := hn'.le.trans (hprep.lower l hl); exact_mod_cast h
  have hmargin (l : Fin n) (hl : 0<G.degree l) : η*Real.sqrt n + K ≤ (G.degree l : ℝ)/2 := by
    dsimp only [η] at hn ⊢; linarith only [hn,hprep.lower l hl]
  have htail := ht G hprep.free hprep.upper K hKr
  have hbound := finite_high_barrier G K L η hK hdeg hmargin
    (fun p q hc => hf G hprep.lower hprep.hot_bound p q (hKc.trans hc.le))
  have htotal := mul_le_mul_of_nonneg_left (total_rootWeight_le G b hprep.upper)
    (div_nonneg (Nat.cast_nonneg L) hK'.le)
  have htotal' := mul_le_mul_of_nonneg_right hrate (sq_nonneg (n:ℝ))
  have hpairs := mul_le_mul_of_nonneg_left (add_le_add (hadj G hprep.upper) hdense) hK'.le
  have hid : (K:ℝ)*(β*n^2+β*n^2) = 2*δ*n^2 := by rw [← hKβ]; ring
  rw [hid] at hpairs
  have h4 : 4*δ = ε := by dsimp only [δ]; ring
  rw [← mul_assoc] at htotal
  apply hbound.trans
  calc
    _ ≤ (16*rootWeight G (fun p q => code G p q ≤ 2) + 2*δ*n^2 + δ*n^2) + δ*n^2 :=
      add_le_add (add_le_add (add_le_add_right hpairs _) (htotal.trans htotal')) htail.le
    _ = _ := by rw [← h4]; ring

/-- Closure reduction without using freeness or upper bounds on hot lists: those
inputs are needed only to supply the bounded-pool count. -/
theorem eventually_open_reduction (a b ε : ℝ) (ha : 0<a) (hε : 0<ε) :
    ∃ η β : ℝ, 0<η ∧ 0<β ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n,
      (∀ l, 0<G.degree l → a*Real.sqrt n ≤ G.degree l) → (∀ l, G.degree l ≤ b*Real.sqrt n) →
      pairCount (manyAux G (t+1) η) ≤ β*(n:ℝ)^2 → openWeight G ≤ ε*(n:ℝ)^2 := by
  let K := t+1; have hK : 0<(K:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let β := ε/(3*K); have hβ : 0<β := div_pos hε (by positivity)
  let η := β*a/2; have hη : 0<η := by dsimp [η]; positivity
  refine ⟨η,β,hη,hβ,?_⟩
  filter_upwards [sqrt_eventually η K hη,eventually_adj_sparse b β hβ] with n hn hadj
  intro G hlo hD hdense
  have hmargin (l : Fin n) (hl : 0<G.degree l) : η*Real.sqrt n + K ≤ β*(G.degree l : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hlo l hl) hβ.le
    dsimp only [η] at hn ⊢; linarith only [hn,h]
  have hh := finite_open_bound G K η β le_rfl hβ.le hmargin
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add (hadj G hD) hdense) ((n:ℝ)^2*β)) hK.le
  have hid : 3*K*β = ε := by dsimp only [β]; field_simp
  change pairCount (manyAux G K η) ≤ _ at hdense
  calc
    _ ≤ _ := hh
    _ ≤ _ := h
    _ = (3*K*β)*(n:ℝ)^2 := by ring
    _ = _ := by rw [hid]

/-- The conditional bounded-pool hypothesis for an arbitrary graph net. -/
def SparsePools {ι : Type*} (F : Filter ι) {N : ι → ℕ} (G : (i : ι) → Graph (N i)) : Prop :=
  ∀ K : ℕ, ∀ η β : ℝ, 0<η → 0<β → ∀ᶠ i in F, pairCount (manyAux (G i) K η) ≤ β*(N i:ℝ)^2

/-- In this development the bounded-pool hypothesis is itself available, so the
conditional estimates below have unconditional prepared-host corollaries. -/
theorem eventually_prepared_sparse (a b : ℝ) (ha : 0<a) (hb : 0<b) (C : ℝ → ℕ)
    (K : ℕ) (η β : ℝ) (hη : 0<η) (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, Prepared G a b C → pairCount (manyAux G K η) ≤ β*(n:ℝ)^2 := by
  filter_upwards [eventually_sparse_many_aux η β a b hη hβ ha hb K C] with n h
  intro G hp; exact (h G (manyAux G K η) hp.free hp.lower hp.upper hp.hot_bound
    (fun _ _ he => ⟨he.1,he.2.1⟩) (fun _ _ he => by obtain ⟨l,_,hl⟩ := he.2.2; exact ⟨l,hl⟩)).le

theorem sparsePools_prepared {ι : Type*} {F : Filter ι} {N : ι → ℕ} (G : (i : ι) → Graph (N i))
    (hn : Tendsto N F atTop) (a b : ℝ) (ha : 0<a) (hb : 0<b) (C : ℝ → ℕ)
    (hp : ∀ᶠ i in F, Prepared (G i) a b C) : SparsePools F G := by
  intro K η β hη hβ
  filter_upwards [hn.eventually (eventually_prepared_sparse a b ha hb C K η β hη hβ),hp] with i hi hp'
  exact hi _ hp'

end
end Cap713.Sample
