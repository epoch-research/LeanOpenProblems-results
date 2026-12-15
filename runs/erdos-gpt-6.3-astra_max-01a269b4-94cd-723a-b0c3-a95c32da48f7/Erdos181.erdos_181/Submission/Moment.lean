import Submission.Exchange

/-!
# Complete bipartite moments

Two ways of counting compatible tuples of independent draws, including an
identity with a test on the column tuple. The distributions need not be uniform.
-/

noncomputable section
namespace Erdos181.Law
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Conditional law, using the original probability law if the event is null. -/
def restrict (μ : Law X) (p : X → Prop) : Law X :=
  if h : 0 < μ.P p then
    { mass := fun x ↦ μ.mass x * ind (p x) / μ.P p
      nonneg := fun x ↦ div_nonneg (mul_nonneg (μ.nonneg x) (ind_nonneg _)) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else μ

lemma restrict_mul (μ : Law X) (p : X → Prop) (x : X) :
    μ.P p * (μ.restrict p).mass x = μ.mass x * ind (p x) := by
  by_cases h : 0 < μ.P p
  · simp [restrict, h, mul_div_cancel₀ _ h.ne']
  · have he := le_antisymm (le_of_not_gt h) (μ.P_nonneg p)
    have hh : μ.mass x * ind (p x) ≤ μ.P p :=
      single_le_sum (f := fun i ↦ μ.mass i * ind (p i))
        (fun i _ ↦ mul_nonneg (μ.nonneg i) (ind_nonneg _)) (mem_univ x)
    rw [he, zero_mul]
    exact le_antisymm (mul_nonneg (μ.nonneg x) (ind_nonneg _)) (hh.trans he.le)

lemma restrict_upper {μ : Law X} {p : X → Prop} {q : ℝ} (h : q ≤ μ.P p) (x : X) :
    q * (μ.restrict p).mass x ≤ μ.mass x := by
  refine (mul_le_mul_of_nonneg_right h (nonneg _ _)).trans ?_
  rw [restrict_mul]
  exact mul_le_of_le_one_right (μ.nonneg _) (ind_le_one _)

lemma jensen_pow (μ : Law X) (d : ℕ) (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    (μ.E f)^d ≤ μ.E fun x ↦ f x ^ d := by
  simpa only [E, smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) d).map_sum_le
    (fun x _ ↦ μ.nonneg x) μ.total (p := f) (fun x _ ↦ h x)

/-- A tuple of independent samples. -/
abbrev iid (μ : Law X) (d : ℕ) : Law (Fin d → X) := pi fun _ ↦ μ

lemma iid_P (μ : Law X) {d : ℕ} (p : X → Prop) :
    (μ.iid d).P (fun x ↦ ∀ j, p (x j)) = (μ.P p)^d := by
  have h := E_prod (fun _ : Fin d ↦ μ) (fun _ x ↦ ind (p x))
  simpa only [P, prod_ind, mem_univ, true_implies, prod_const, card_univ,
    Fintype.card_fin] using h

lemma iid_P_partial (μ : Law X) {d : ℕ} (p : X → Prop) (s : Finset (Fin d)) :
    (μ.iid d).P (fun x ↦ ∀ j ∈ s, p (x j)) = (μ.P p)^#s := by
  let f (i : Fin d) (x : X) := if i ∈ s then ind (p x) else 1
  have he (x : Fin d → X) : (∏ j, f j (x j)) = ind (∀ j ∈ s, p (x j)) := by
    rw [← prod_ind s (fun j ↦ p (x j))]
    simp [f]
  have hh (j : Fin d) : μ.E (f j) = if j ∈ s then μ.P p else 1 := by
    by_cases hj : j ∈ s <;> simp [f, hj, P]
  have h := E_prod (fun _ : Fin d ↦ μ) f
  simp only [he, hh, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const] at h
  exact h

lemma iid_restrict (μ : Law X) (d : ℕ) (p : X → Prop) (f : (Fin d → X) → ℝ) :
    (μ.P p)^d * ((μ.restrict p).iid d).E f =
    (μ.iid d).E fun x ↦ ind (∀ i, p (x i)) * f x := by
  unfold E
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have he := prod_congr (s₁ := (univ : Finset (Fin d))) (s₂ := univ) rfl
    (fun i _ ↦ restrict_mul μ p (x i))
  simp only [prod_mul_distrib, prod_const, prod_ind, mem_univ, true_implies,
    card_univ, Fintype.card_fin] at he
  exact he

variable (μ : Law X) (ν : Law Y) (R : X → Y → Prop)

/-- Probability that a row sees all columns in the indicated positions. -/
def rowFrac {d : ℕ} (z : Fin d → Y) (s : Finset (Fin d)) : ℝ :=
  μ.P fun x ↦ ∀ j ∈ s, R x (z j)

/-- Common column neighbourhood of the sampled rows. -/
def accepts {t : ℕ} (a : Fin t → X) (y : Y) := ∀ i, R (a i) y

lemma moment (t : ℕ) {d : ℕ} (s : Finset (Fin d)) :
    (ν.iid d).E (fun z ↦ (rowFrac μ R z s)^t) =
      (μ.iid t).E (fun a ↦ (ν.P (accepts R a))^#s) := by
  let g (z : Fin d → Y) (a : Fin t → X) := ind (∀ i, ∀ j ∈ s, R (a i) (z j))
  calc
    _ = (ν.iid d).E (fun z ↦ (μ.iid t).E (g z)) := E_congr fun z ↦
      (iid_P μ (d := t) (fun x ↦ ∀ j ∈ s, R x (z j))).symm
    _ = _ := by
      rw [commute _ _ g]
      refine E_congr fun a ↦ ?_
      rw [← iid_P_partial ν (accepts R a) s]
      refine E_congr fun z ↦ ?_
      dsimp only [g]
      congr 1
      exact propext ⟨fun h j hj i ↦ h i j hj, fun h i j hj ↦ h j hj i⟩

/-- A test on the column tuple can be transferred across the moment identity. -/
lemma tilt (t d : ℕ) (f : (Fin d → Y) → ℝ) :
    (ν.iid d).E (fun z ↦ (rowFrac μ R z univ)^t * f z) =
      (μ.iid t).E (fun a ↦ (ν.P (accepts R a))^d *
        ((ν.restrict (accepts R a)).iid d).E f) := by
  let g (z : Fin d → Y) (a : Fin t → X) := ind (∀ i, ∀ j ∈ univ, R (a i) (z j)) * f z
  calc
    _ = (ν.iid d).E (fun z ↦ (μ.iid t).E (g z)) := by
      refine E_congr fun z ↦ ?_
      rw [rowFrac, ← iid_P μ (d := t), P, ← E_mul]
    _ = _ := by
      rw [commute _ _ g]
      refine E_congr fun a ↦ ?_
      rw [iid_restrict]
      refine E_congr fun z ↦ ?_
      dsimp only [g]
      congr 2
      exact propext ⟨fun h j i ↦ h i j (mem_univ j), fun h i j _ ↦ h j i⟩

lemma avg_neighbourhood (t : ℕ) :
    (μ.iid t).E (fun a ↦ ν.P (accepts R a)) =
    ν.E (fun y ↦ (μ.P fun x ↦ R x y) ^ t) := by
  unfold P
  rw [commute (μ.iid t) ν (fun a y ↦ ind (accepts R a y))]
  exact E_congr fun y ↦ iid_P μ (fun x ↦ R x y)

end Erdos181.Law
