import Submission.LocalLaw

/-!
# Upper tails when small sets of coordinates have bounded probabilities

A certificate for a large sum of indicators consists of the indices of
a prescribed number of successes.  Thus a bound for small marginals suffices,
even if there is no independence for larger families.
-/

noncomputable section
namespace Erdos181.Law
open Finset
variable {Ω X I : Type} [Fintype Ω] [Fintype X]

/-- Compose two draws, the second depending on the first. -/
def bind (μ : Law Ω) (p : Ω → Law X) : Law X where
  mass x := μ.E fun w ↦ (p w).mass x
  nonneg _ := E_nonneg (fun w ↦ nonneg _ _)
  total := by rw [← E_sum μ _ (fun x w ↦ (p w).mass x)]; simp [total]

lemma E_bind (μ : Law Ω) (p : Ω → Law X) (f : X → ℝ) :
    (μ.bind p).E f = μ.E (fun w ↦ (p w).E f) := by
  change ∑ x, μ.E (fun w ↦ (p w).mass x) * f x = μ.E (fun w ↦ ∑ x, (p w).mass x * f x)
  rw [E_sum μ _ (fun x w ↦ (p w).mass x * f x)]
  simp only [E_mul]

lemma P_bind (μ : Law Ω) (p : Ω → Law X) (f : X → Prop) :
    (μ.bind p).P f = μ.E (fun w ↦ (p w).P f) := E_bind μ p (fun x ↦ ind (f x))

lemma bind_support (μ : Law Ω) (p : Ω → Law X) (x) (hx : 0 < (μ.bind p).mass x) :
    ∃ w, 0 < μ.mass w ∧ 0 < (p w).mass x := by
  by_contra! h
  exact hx.not_ge ((E_le_on (μ := μ) (f := fun w ↦ (p w).mass x) (g := fun _ ↦ 0) h).trans_eq
    (E_const μ 0))

lemma markov (μ : Law Ω) (f : Ω → ℝ) (h : ∀ w, 0 ≤ f w) (u : ℝ) :
    u * μ.P (fun w ↦ u < f w) ≤ μ.E f := by
  rw [P, ← E_mul']
  refine E_le fun w ↦ ?_
  by_cases hw : u < f w
  · simpa [hw] using hw.le
  · simpa [hw] using h w

lemma card_tail (μ : Law Ω) (event : I → Ω → Prop) (s : Finset I) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (h : ∀ S ⊆ s, #S = k → μ.P (fun w ↦ ∀ i ∈ S, event i w) ≤ c * ∏ i ∈ S, p i)
    [∀ w, DecidablePred fun i ↦ event i w] :
    μ.P (fun w ↦ k ≤ #{i ∈ s | event i w}) ≤ c * Real.exp (2 * ∑ i ∈ s, p i) / 2^k := by
  apply (le_div_iff₀ (by positivity)).mpr
  let q (S : Finset I) w := ∀ i ∈ S, event i w
  calc
    _ ≤ μ.P (fun w ↦ ∃ S ∈ powersetCard k s, q S w) * 2^k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply P_mono
      intro w hw
      obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hw
      exact ⟨S, mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _),hs⟩,
        fun i hi ↦ (mem_filter.mp (hS hi)).2⟩
    _ ≤ (∑ S ∈ powersetCard k s, μ.P (q S)) * 2^k :=
      mul_le_mul_of_nonneg_right (P_exists μ _ q) (by positivity)
    _ ≤ c * ∑ S ∈ powersetCard k s, ∏ i ∈ S, 2 * p i := by
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro S hS
      obtain ⟨hS,hs⟩ := mem_powersetCard.mp hS
      rw [prod_mul_distrib,prod_const,hs]
      exact (mul_le_mul_of_nonneg_right (h _ hS hs) (by positivity : (0:ℝ) ≤ 2^k)).trans_eq
        (by ring)
    _ ≤ c * ∏ i ∈ s, (1 + 2 * p i) := by
      rw [prod_one_add]
      apply mul_le_mul_of_nonneg_left _ hc
      exact sum_le_sum_of_subset_of_nonneg
        (fun S hS ↦ mem_powerset.mpr (mem_powersetCard.mp hS).1)
        (fun S _ _ ↦ prod_nonneg fun i _ ↦ mul_nonneg (by norm_num) (hp i))
    _ ≤ _ := by
      rw [mul_sum, Real.exp_sum]
      exact mul_le_mul_of_nonneg_left (prod_le_prod
        (fun i _ ↦ by have := hp i; positivity)
        (fun i _ ↦ by rw [add_comm]; exact Real.add_one_le_exp _)) hc

variable [Fintype I] [DecidableEq I] {k d t : ℕ} {c : ℝ}

lemma P_all (r : I → Law X) (S : Finset I) (e : I → X → Prop) :
    (pi r).P (fun x ↦ ∀ i ∈ S, e i (x i)) = ∏ i ∈ S, (r i).P (e i) := by
  let f (i : I) (x : X) := if i ∈ S then ind (e i x) else 1
  have he (x : I → X) : (∏ i, f i (x i)) = ind (∀ i ∈ S, e i (x i)) := by
    rw [← prod_ind S (fun i ↦ e i (x i))]
    simp [f]
  have hh i : (r i).E (f i) = if i ∈ S then (r i).P (e i) else 1 := by
    by_cases hi : i ∈ S <;> simp [f,hi,P]
  simpa only [P,he,hh,prod_ite_mem,univ_inter] using E_prod r f

lemma Bounded.card_tail {μ : Law (I → X)} {r : I → Law X} (h : μ.Bounded r t c)
    (e : I → X → Prop) [∀ x : I → X, DecidablePred (fun i ↦ e i (x i))]
    {L : ℝ} (hl : ∑ i, (r i).P (e i) ≤ L) (hc : 0 ≤ c) (hk : k ≤ t) :
    μ.P (fun x ↦ k ≤ #{i | e i (x i)}) ≤ c * Real.exp (2*L) / 2^k := by
  refine (Law.card_tail μ (fun i x ↦ e i (x i)) univ (fun i ↦ (r i).P (e i))
    (fun i ↦ P_nonneg ..) hc k ?_).trans ?_
  · intro S _ hs
    rw [← P_all]
    exact h S (hs.le.trans hk) _ fun x y he ↦ forall_congr' fun i ↦ forall_congr'
      fun hi ↦ by rw [he _ hi]
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hc) (by positivity)

lemma Bounded.cond {μ : Law (I → X)} {r : I → Law X} (h : μ.Bounded r t c)
    {q : (I → X) → Prop} {c' : ℝ} (hc : 0 ≤ c') (hq : 1 ≤ c' * μ.P q) :
    (μ.restrict q).Bounded r t (c'*c) := by
  have hp : 0 < μ.P q := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<1).trans_le hq) hc
  intro S hs g hg
  calc
    _ ≤ (c' * μ.P q) * (μ.restrict q).P g := le_mul_of_one_le_left (P_nonneg ..) hq
    _ ≤ _ := by
      rw [mul_assoc,Scope.restricted_prob _ _ _ hp, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((P_mono (fun _ h ↦ h.1)).trans (h S hs g hg)) hc

lemma restrict_support (μ : Law Ω) (q : Ω → Prop) (hp : 0 < μ.P q) {x}
    (h : 0 < (μ.restrict q).mass x) : 0 < μ.mass x ∧ q x := by
  have hx := mul_pos hp h
  rw [restrict_mul] at hx
  by_cases hq : q x
  · exact ⟨by simpa [hq] using hx,hq⟩
  · simp [hq] at hx

/-- Condition product samples to avoid local events, preserving small marginals. -/
lemma Tests.condition {J : Type} [Fintype J] [DecidableEq J] (E : Tests J I X d)
    (r : I → Law X) {ε : ℝ} (hb : ∀ j, (pi r).P (E.bad j) ≤ ε) (he : 0 ≤ ε)
    (h₁ : (1 + (d:ℝ) * d) * ε ≤ 1/4)
    (hc : 0 ≤ c) (h₂ : 1 ≤ c * (1 - 2 * (t:ℝ) * d * ε)) :
    ∃ ν : Law (I → X), (∀ x, 0 < ν.mass x → ∀ j, ¬ E.bad j x) ∧ ν.Bounded r t c := by
  have hv : Scope.Controlled (pi r) (Cut.coord r) E.scope E.bad := by
    intro j a x y
    exact ⟨fun h ↦ propext (E.reads j _ _ (fun i hi ↦ by simp [h hi])),
           fun h ↦ propext (E.reads j _ _ (fun i hi ↦ by simp [disjoint_left.mp h hi]))⟩
  obtain ⟨ν,hν,hh⟩ := Scope.condition _ _ _ _ hv hb he h₁ hc h₂
  exact ⟨ν,fun x hx ↦ (hν x hx).2, fun S hS g hg ↦ hh S hS g
    (fun x y ↦ hg _ _ fun i hi ↦ by simp [hi])⟩

end Erdos181.Law
