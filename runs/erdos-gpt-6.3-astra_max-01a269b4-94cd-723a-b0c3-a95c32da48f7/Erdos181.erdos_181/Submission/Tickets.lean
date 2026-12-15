import Submission.Requests

/-!
# The first successful ticket

Comparison of the outcomes on small families of rows with independent
copies of a single-row experiment. The single-row price depends only on
the ticket number, not on the labels in the lists.
-/

noncomputable section
namespace Erdos181.Palette
open Law Finset Function

variable {K M : ℕ} (p : Palette K)

/-- At a given alternative ticket, which stages would beat the chosen one? -/
def earlier (a : Fin M) (s : Fin K) (b : Fin M) : Finset (Fin K) :=
  {t | t < s ∨ t = s ∧ b < a}

def want (a : Fin M) (s : Fin K) (b : Fin M) : Request K :=
  if a = b then .hit s else .skip (earlier a s b)

/-- Nominal price of winning at a ticket in a given stage. -/
def pr (a : Fin M) (s : Fin K) := ∏ b, p.price 1 (want a s b)

def nominal (a : Fin M) := ∑ s, p.pr a s

lemma pr_nn (a : Fin M) (s : Fin K) : 0 ≤ p.pr a s :=
  prod_nonneg fun _ _ ↦ price_nonneg p zero_le_one _

lemma nominal_nn (a : Fin M) : 0 ≤ p.nominal a := sum_nonneg fun _ _ ↦ pr_nn p _ _

lemma prod_price (a : Fin M) (s : Fin K) (c : ℝ) :
    ∏ b, p.price c (want a s b) = c * p.pr a s := by
  unfold pr
  conv_rhs => lhs; rw [← Fintype.prod_ite_eq a (fun _ ↦ c)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  by_cases e : a = b <;> simp [want, e, price]

def accepts (a : Fin M) (s : Fin K) (b : Fin M) (o : Option (Fin K)) :=
  if a = b then o = some s else ∀ t ∈ earlier a s b, o ≠ some t

def first (a : Fin M) (s : Fin K) (x : Fin M → Option (Fin K)) :=
  ∀ b, accepts a s b (x b)

lemma pr_eq (a : Fin M) (s : Fin K) :
    (Law.pi fun _ ↦ p.ticket).P (first a s) = p.pr a s := by
  unfold P first pr
  have he (x : Fin M → Option (Fin K)) :
      ind (∀ b, accepts a s b (x b)) = ∏ b, ind (accepts a s b (x b)) := by
    simp only [prod_ind, mem_univ, true_implies]
  simp only [he]
  rw [E_prod (fun _ ↦ p.ticket) (fun b t ↦ ind (accepts a s b t))]
  apply prod_congr rfl
  intro b _
  change p.ticket.P (accepts a s b) = _
  unfold accepts
  by_cases e : a = b
  · simp [want, e, price, P_eq, ticket_some]
  · simp only [want, if_neg e, P_skip, ticket_some, price]

lemma first_unique {a b : Fin M} {s t : Fin K} {x : Fin M → Option (Fin K)}
    (ha : first a s x) (hb : first b t x) : a = b ∧ s = t := by
  have hx : x a = some s := by simpa [accepts] using ha a
  have hy : x b = some t := by simpa [accepts] using hb b
  by_cases e : a = b
  · subst b; exact ⟨rfl, Option.some.inj (hx.symm.trans hy)⟩
  have h₁ : t ∉ earlier a s b := by
    intro h
    exact (show ∀ u ∈ earlier a s b, x b ≠ some u by simpa [accepts,e] using ha b) t h hy
  have h₂ : s ∉ earlier b t a := by
    intro h
    exact (show ∀ u ∈ earlier b t a, x a ≠ some u by simpa [accepts,Ne.symm e] using hb a) s h hx
  simp [earlier] at h₁ h₂
  omega

lemma nominal_sum (M : ℕ) : ∑ a : Fin M, p.nominal a ≤ 1 := by
  let μ := Law.pi fun _ : Fin M ↦ p.ticket
  let f (v : Fin M × Fin K) x := ind (first v.1 v.2 x)
  calc
    _ = ∑ v : Fin M × Fin K, μ.E (f v) := by
      simp only [Fintype.sum_prod_type, nominal, ← pr_eq, μ, f, P]
    _ ≤ _ := by
      rw [← E_sum]
      apply E_bound
      intro x
      by_cases h : ∃ v : Fin M × Fin K, first v.1 v.2 x
      · obtain ⟨v,hv⟩ := h
        rw [sum_eq_single_of_mem v (mem_univ _)]
        · exact ind_le_one _
        · intro w _ hw
          exact ind_of_false fun h ↦ hw (Prod.ext (first_unique h hv).1 (first_unique h hv).2)
      · exact (sum_eq_zero (fun v _ ↦ ind_of_false fun hv ↦ h ⟨v,hv⟩)).le.trans zero_le_one

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (l : I → Fin M ↪ J)

def fulfill (w : Seeds K I J) (i : I) (r : Fin M → Request K) :=
  ∀ a, p.obey i (w.1 (l i a)) (prev l w (l i a)) (offers l w K (l i a)) (r a)

lemma fulfill_bound (S : Finset I) (r : I → Fin M → Request K) {c : ℝ}
    (h : ∀ g : I → Request K, (∀ i ∈ S, g i = .skip ∅ ∨ ∃ a, g i = r i a) →
      p.stage.E (p.charge S g) ≤ ∏ i ∈ S, p.price c (g i)) :
    (p.law I J).P (fun w ↦ ∀ i ∈ S, p.fulfill l w i (r i)) ≤
      ∏ i ∈ S, ∏ a, p.price c (r i a) := by
  let g (y : J) (i : I) := extend (l i) (r i) (fun _ ↦ Request.skip ∅) y
  have gy i a : g (l i a) i = r i a := (l i).injective.extend_apply ..
  have gn i y (hn : ¬∃ a, l i a = y) : g y i = .skip ∅ := extend_apply' _ _ _ hn
  let e (y : J) (s : Fin K) (u : Finset I) (o : Option I) := ∀ i ∈ S, p.obey i s u o (g y i)
  refine le_trans ?_ ((p.test l e (fun y ↦ p.charge S (g y))
      (fun y s u ↦ p.charge_bound _ _ _ _)).trans ?_)
  · apply P_mono
    intro w hw y i hi
    by_cases he : ∃ a, l i a = y
    · obtain ⟨a,rfl⟩ := he
      rw [gy]
      exact hw i hi a
    · rw [gn i y he, obey]
      simp
  refine (prod_le_prod (fun y _ ↦ E_nonneg fun s ↦ (P_nonneg _ _).trans
      (p.charge_bound S (g y) s ∅)) (fun y _ ↦ h (g y) (fun i _ ↦ ?_))).trans_eq ?_
  · by_cases he : ∃ a, l i a = y
    · obtain ⟨a,rfl⟩ := he
      exact Or.inr ⟨a, gy _ _⟩
    · exact Or.inl (gn _ _ he)
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [← prod_subset (subset_univ (univ.map (l i))) (fun y _ hy ↦ ?_), prod_map]
  · simp only [gy]
  · rw [gn i y (by simpa using hy), price]
    simp

end Erdos181.Palette
