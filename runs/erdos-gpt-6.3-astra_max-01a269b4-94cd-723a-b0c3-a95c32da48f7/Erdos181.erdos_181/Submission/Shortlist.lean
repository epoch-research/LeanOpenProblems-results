import Submission.Tail

/-!
# Sparsifying a diffuse system of choices

With independent lists of `M` candidates at each row, we can arrange that
no label is offered to too many rows and local failure probabilities remain
small, even for non-uniform selection probabilities on the list indices.
-/

noncomputable section
namespace Erdos181.Law
open Finset Function
variable {I J A B : Type} {k t R M : ℕ}

/-- Pull a system of local constraints back along a coordinate-wise map. -/
def Tests.pull (E : Tests J I B k) (f : I → A → B) : Tests J I A k where
  scope := E.scope
  bad j u := E.bad j (fun i ↦ f i (u i))
  reads j _ _ h := E.reads j _ _ fun i hi ↦ congrArg (f i) (h i hi)

variable [Fintype B]

lemma iid_repeat (μ : Law B) {a : ℝ} (ha : ∀ x, μ.mass x ≤ a) (M : ℕ) :
    (μ.iid M).P (fun u ↦ ¬ Injective u) ≤ M * (M * a) := by
  let q (i j : Fin M) (u : Fin M → B) := i ≠ j ∧ u i = u j
  have hp i j : (μ.iid M).P (q i j) ≤ a := by
    by_cases he : i = j
    · have ha' : 0 ≤ a := by
        obtain ⟨x, hx, _⟩ := exists_of_pos (by simp : 0 < μ.P (fun _ ↦ True))
        exact hx.le.trans (ha x)
      simpa [q,he] using ha'
    · refine (P_mono (q := fun u ↦ u j = u i) (fun _ h ↦ h.2.symm)).trans ?_
      rw [P_two (fun _ ↦ μ) i j he (fun x y ↦ y = x)]
      exact E_bound fun x ↦ by rw [P_eq]; exact ha x
  calc
    _ ≤ (μ.iid M).P (fun u ↦ ∃ i ∈ univ, ∃ j ∈ univ, q i j u) := by
      apply P_mono
      intro u hu
      exact by_contra fun he ↦ hu fun i j hij ↦ by_contra fun hn ↦
        he ⟨i, mem_univ _, j, mem_univ _, hn, hij⟩
    _ ≤ ∑ i, ∑ _ : Fin M, a := by
      refine (P_exists (μ.iid M) univ (fun i u ↦ ∃ j ∈ univ, q i j u)).trans ?_
      exact sum_le_sum fun i _ ↦ (P_exists (μ.iid M) univ (q i)).trans
        (sum_le_sum fun j _ ↦ hp i j)
    _ = _ := by simp

lemma iid_contains (μ : Law B) (M : ℕ) (x : B) :
    (μ.iid M).P (fun u ↦ ∃ i, u i = x) ≤ M * μ.mass x := by
  have h := P_exists (μ.iid M) univ (fun i u ↦ u i = x)
  simpa only [mem_univ, true_and, P_eval (fun _ ↦ μ) _ (fun y ↦ y = x),
    P_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

variable [Fintype I] [DecidableEq I]

open Classical in
/-- A physical label occurs in at most `R` row lists. -/
def Capped [DecidableEq B] (R : ℕ) (l : I → Fin M → B) := ∀ y, #{i | ∃ a, l i a = y} ≤ R

lemma capped_bound [DecidableEq B] {μ : Law (I → Fin M → B)} {q : I → Law B} {c L : ℝ}
    (h : μ.Bounded (fun i ↦ (q i).iid M) t c) (hR : R+1 ≤ t) (hc : 0 ≤ c)
    (hl : ∀ y, ∑ i, (q i).mass y ≤ L) :
    μ.P (fun l ↦ ¬Capped R l) ≤ Fintype.card B * (c * Real.exp (2*(M * L)) / 2^(R+1)) := by
  classical
  let e (y : B) (l : I → Fin M → B) := R+1 ≤ #{i | ∃ a, l i a = y}
  have he y : μ.P (e y) ≤ c * Real.exp (2*(M * L)) / 2^(R+1) := by
    refine h.card_tail (fun (_ : I) a ↦ ∃ j, a j = y) ?_ hc hR
    exact (sum_le_sum (fun i _ ↦ iid_contains (q i) M y)).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hl y) (by positivity))
  calc
    _ ≤ μ.P (fun l ↦ ∃ y ∈ univ, e y l) := by
      exact P_mono fun l hl ↦ by_contra fun hf ↦ hl fun y ↦
        le_of_not_gt fun h ↦ hf ⟨y,mem_univ _,h⟩
    _ ≤ _ := (P_exists μ _ e).trans ((sum_le_sum fun y _ ↦ he y).trans_eq (by simp))

/-- A mixed selection from independent lists has the originally prescribed law. -/
lemma E_select (q : I → Law B) (m : Law (I → Fin M)) (g : (I → B) → Prop) :
    (pi fun i ↦ (q i).iid M).E (fun l ↦ m.P fun x ↦ g (fun i ↦ l i (x i))) = (pi q).P g := by
  unfold P
  rw [commute]
  conv_rhs => rw [← m.E_const ((pi q).E _)]
  apply E_congr
  intro x
  exact E_queries (fun i (_ : Fin M) ↦ q i) x (fun y ↦ ind (g y))

lemma Bounded.E_select {μ : Law (I → Fin M → B)} {q : I → Law B} {c : ℝ}
    (h : μ.Bounded (fun i ↦ (q i).iid M) t c) (m : Law (I → Fin M))
    (S : Finset I) (hS : #S ≤ t) (g : (I → B) → Prop) (hg : Reads S g) :
    μ.E (fun l ↦ m.P fun x ↦ g (fun i ↦ l i (x i))) ≤ c * (pi q).P g := by
  rw [← Law.E_select q m]
  unfold P
  rw [commute μ m,commute _ m,← E_mul']
  exact E_le fun x ↦ h S hS _ (fun l r he ↦ hg _ _ fun i hi ↦ congrFun (he i hi) _)

variable (E : Tests J I B k) (m : Law (I → Fin M)) (δ : ℝ)

def Tests.requirements : Tests (I ⊕ J) I (Fin M → B) (1+k) where
  scope := (Scope.id I).either E.scope
  bad := Sum.elim (fun i l ↦ ¬ Injective (l i)) fun j l ↦ δ < m.P ((E.pull l).bad j)
  reads := by
    rintro (i|j) l r h
    · simp only [Sum.elim_inl,h i (mem_singleton_self _)]
    · have he : m.P ((E.pull l).bad j) = m.P ((E.pull r).bad j) :=
        P_congr fun _ ↦ E.reads j _ _ fun i hi ↦ congrFun (h i hi) _
      simp only [Sum.elim_inr,he]

variable [Fintype J] [DecidableEq J] (q : I → Law B)

theorem Tests.lists [DecidableEq B] {a c c' L ε : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hδ : 0 < δ) (he : 0 ≤ ε) (hR : R+1 ≤ t)
    (ha : ∀ i y, (q i).mass y ≤ a) (hl : ∀ y, ∑ i, (q i).mass y ≤ L)
    (hatom : M * (M * a) ≤ ε) (hb : ∀ j, (pi q).P (E.bad j) ≤ δ * ε)
    (h₁ : (1 + (↑(1+k:ℕ):ℝ) * ↑(1+k:ℕ)) * ε ≤ 1/4)
    (h₂ : 1 ≤ c * (1 - 2 * (t:ℝ) * ↑(1+k:ℕ) * ε))
    (h₃ : 1 ≤ c' * (1 - Fintype.card B * (c * Real.exp (2*(M*L)) / 2^(R+1)))) :
    ∃ μ : Law (I → Fin M → B), (∀ l, 0 < μ.mass l → (∀ i, Injective (l i)) ∧
      (∀ j, m.P ((E.pull l).bad j) ≤ δ) ∧ Capped R l) ∧
      μ.Bounded (fun i ↦ (q i).iid M) t (c'*c) := by
  have hu : ∀ z, (pi fun i ↦ (q i).iid M).P ((E.requirements m δ).bad z) ≤ ε := by
    rintro (i|j)
    · exact (P_eval (fun i ↦ (q i).iid M) i (fun u ↦ ¬ Injective u)).le.trans
        ((iid_repeat (q i) (ha i) M).trans hatom)
    · apply le_of_mul_le_mul_left _ hδ
      refine (markov _ (fun l : I → Fin M → B ↦ m.P ((E.pull l).bad j))
        (fun _ ↦ P_nonneg ..) δ).trans ?_
      exact (E_select q m (E.bad j)).le.trans (hb j)
  obtain ⟨ν,hν,hcmp⟩ := (E.requirements m δ).condition _ hu he h₁ hc h₂
  have hq : 1 ≤ c' * ν.P (Capped R) := by
    have hc₀ := capped_bound hcmp hR hc hl
    rw [P_not] at hc₀
    exact h₃.trans (mul_le_mul_of_nonneg_left (by linarith) hc')
  refine ⟨ν.restrict (Capped R), ?_, hcmp.cond hc' hq⟩
  intro l hl
  have hp := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<1).trans_le hq) hc'
  obtain ⟨hl,hcap⟩ := restrict_support ν _ hp hl
  exact ⟨fun i ↦ not_not.mp (hν l hl (.inl i)),fun j ↦ le_of_not_gt (hν l hl (.inr j)),hcap⟩

end Erdos181.Law
