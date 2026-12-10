import Mathlib

/-! Weighted upper and lower Chernoff bounds for independent Bernoulli variables,
and an iterated bound for a sparse weighted bipartite graph with sampled vertices. -/
noncomputable section
open scoped BigOperators
open Finset
namespace Erdos66.Bern

variable {I J : Type*} [Fintype I] [Fintype J]
/-- Weight attached to a Bernoulli outcome. -/
def bit (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
/-- The product measure's point mass. -/
def mass (p : I → ℝ) (x : I → Bool) : ℝ := ∏ i, bit (p i) (x i)
/-- Finite product expectation. -/
def ave (p : I → ℝ) (F : (I → Bool) → ℝ) : ℝ := by
  classical exact ∑ x, mass p x * F x
/-- Probability of an event under the independent vertex model. -/
def prob (p : I → ℝ) (P : (I → Bool) → Prop) : ℝ := by
  classical exact ave p (fun x => if P x then 1 else 0)
/-- Weighted sum of the active entries. -/
def score (w : I → ℝ) (x : I → Bool) : ℝ := ∑ i, if x i then w i else 0
/-- Its mean. -/
def mean (p w : I → ℝ) : ℝ := ∑ i, p i * w i
/-- Admissible probabilities. -/
def Valid (p : I → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1
/-- The secant slope of the exponential as a function of the input weight. -/
def psi (L s : ℝ) : ℝ := (Real.exp (s*L) - 1) / L

theorem mass_nonneg {p : I → ℝ} (hp : Valid p) (x : I → Bool) : 0 ≤ mass p x := by
  refine prod_nonneg (fun i _ => ?_)
  dsimp [bit]
  split <;> obtain ⟨h,h'⟩ := hp i <;> linarith

theorem ave_mono {p : I → ℝ} (hp : Valid p) {f g : (I → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : ave p f ≤ ave p g := by
  classical
  unfold ave
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_nonneg hp x))

theorem ave_add (p : I → ℝ) (f g : (I → Bool) → ℝ) :
    ave p (fun x => f x + g x) = ave p f + ave p g := by simp [ave, mul_add, sum_add_distrib]

theorem ave_scale (p : I → ℝ) (c : ℝ) (f : (I → Bool) → ℝ) :
    ave p (fun x => c*f x) = c * ave p f := by
  dsimp [ave]; rw [mul_sum]; congr 1; ext x; ring

theorem ave_sum {A : Type*} [Fintype A] (p : I → ℝ) (f : A → (I → Bool) → ℝ) :
    ave p (fun x => ∑ a, f a x) = ∑ a, ave p (f a) := by
  simp only [ave, mul_sum]; exact sum_comm

theorem ave_prod (p : I → ℝ) (F : I → Bool → ℝ) :
    ave p (fun x => ∏ i, F i (x i)) = ∏ i, (p i * F i true + (1-p i) * F i false) := by
  classical
  dsimp [ave,mass]; simp_rw [← prod_mul_distrib]; rw [← Fintype.prod_sum (fun i b => bit (p i) b * F i b)]
  simp [bit]

theorem ave_one (p : I → ℝ) : ave p (fun _ => 1) = 1 := by
  simpa using ave_prod p (fun _ _ => 1)

theorem prob_le_one {p : I → ℝ} (hp : Valid p) (P : (I → Bool) → Prop) : prob p P ≤ 1 := by
  rw [← ave_one p]; classical exact ave_mono hp (fun x => by split <;> norm_num)

theorem prob_nonneg {p : I → ℝ} (hp : Valid p) (P : (I → Bool) → Prop) : 0 ≤ prob p P := by
  classical
  unfold prob ave
  apply sum_nonneg
  intro x hx; apply mul_nonneg (mass_nonneg hp x); by_cases h:P x <;> simp [h]

theorem prob_mono {p : I → ℝ} (hp : Valid p) {P Q : (I → Bool) → Prop}
    (h : ∀ x, P x → Q x) : prob p P ≤ prob p Q := by
  classical exact ave_mono hp (fun x => by by_cases H : P x <;> by_cases H' : Q x <;> simp_all)

/-- Finite union bound, including the empty indexing type. -/
theorem prob_exists_le_sum {A : Type*} [Fintype A] {p : I → ℝ} (hp : Valid p)
    (P : A → (I → Bool) → Prop) :
    prob p (fun x => ∃ a, P a x) ≤ ∑ a, prob p (P a) := by
  classical
  unfold prob; rw [← ave_sum]; apply ave_mono hp; intro x
  by_cases hx : ∃ a, P a x
  · rcases hx with ⟨a, ha⟩; simp only [show ∃ a, P a x from ⟨a,ha⟩, if_true]
    exact le_trans (by simp [ha] : 1 ≤ if P a x then (1:ℝ) else 0)
      (single_le_sum (f:=fun b => if P b x then (1:ℝ) else 0) (fun b _ => by split <;> norm_num) (mem_univ a))
  · simp only [hx, if_false]; exact sum_nonneg (fun a _ => by split <;> norm_num)

theorem exp_secant {L a s : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (ha' : a ≤ L) :
    Real.exp (s*a) ≤ 1 + psi L s * a := by
  have hx : a/L ≤ 1 := (div_le_one hL).2 ha'
  have hh := convexOn_exp.2 (Set.mem_univ (s*L)) (Set.mem_univ (0:ℝ))
    (div_nonneg ha hL.le) (sub_nonneg.2 hx) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hh
  rw [show a/L*(s*L)=s*a by field_simp] at hh
  calc
    _ ≤ _ := hh
    _ = _ := by unfold psi; ring

theorem mgf_eq (p w : I → ℝ) (s : ℝ) :
    ave p (fun x => Real.exp (s*score w x)) = ∏ i, (p i*Real.exp (s*w i) + (1-p i)) := by
  have h (x : I → Bool) : Real.exp (s*score w x) =
      ∏ i, (if x i then Real.exp (s*w i) else 1) := by
    simp only [score, mul_sum, Real.exp_sum]; apply prod_congr rfl; intro i _; split <;> simp_all
  simp_rw [h]; simpa using ave_prod p (fun i b => if b then Real.exp (s*w i) else 1)

/-- Bennett's elementary Poissonian mgf majorant for finite weighted Bernoullis. -/
theorem mgf_le {p w : I → ℝ} (hp : Valid p) {L : ℝ} (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L) (s : ℝ) :
    ave p (fun x => Real.exp (s*score w x)) ≤ Real.exp (psi L s * mean p w) := by
  rw [mgf_eq, mean, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro i _; exact add_nonneg (mul_nonneg (hp i).1 (Real.exp_nonneg _)) (sub_nonneg.2 (hp i).2)
  · intro i _; have := mul_le_mul_of_nonneg_left (exp_secant hL (hw i).1 (hw i).2 (s:=s)) (hp i).1
    exact le_trans (by linarith : _ ≤ (psi L s*(p i*w i))+1) (Real.add_one_le_exp _)

/-- Signed Chernoff inequality. Use `s<0` for lower tails, `s>0` for upper tails. -/
theorem tail {p w : I → ℝ} (hp : Valid p) {L : ℝ} (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L) (s t : ℝ) :
    prob p (fun x => s*t ≤ s*score w x) ≤ Real.exp (psi L s * mean p w - s*t) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm, prob, ← ave_scale]
  refine le_trans (ave_mono hp (fun x => ?_)) (mgf_le hp hL hw s)
  classical
  split
  next h => simpa using Real.exp_le_exp.2 h
  next h => simp [Real.exp_nonneg]

/-- Row score at a fixed choice of the right-hand vertices. -/
def row (w : I → J → ℝ) (y : J → Bool) (i : I) : ℝ := score (w i) y
/-- Expected incident weighted edges from the left vertices. -/
def col (p : I → ℝ) (w : I → J → ℝ) (j : J) : ℝ := ∑ i, p i * w i j
/-- Sum of the edge weights having both endpoints active. -/
def edgeScore (w : I → J → ℝ) (x : I → Bool) (y : J → Bool) : ℝ := score (row w y) x
/-- Finite independent product probability on the two parts of the graph. -/
def biprob (p : I → ℝ) (q : J → ℝ) (P : (I → Bool) → (J → Bool) → Prop) : ℝ :=
  ave q fun y => prob p (fun x => P x y)

theorem score_nonneg {w : I → ℝ} (h : ∀ i, 0 ≤ w i) (x : I → Bool) : 0 ≤ score w x := by
  unfold score; apply sum_nonneg; intro i _; split <;> simp [h]

theorem mean_row (p : I → ℝ) (w : I → J → ℝ) (y : J → Bool) :
    mean p (row w y) = score (col p w) y := by
  simp only [mean, row, score, col, mul_sum]; rw [sum_comm]; apply sum_congr rfl
  intro j _; cases y j <;> simp

theorem psi_nonneg {L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) : 0 ≤ psi L s :=
  div_nonneg (sub_nonneg.2 <| Real.one_le_exp <| mul_nonneg hs hL) hL

/-- Conditional Chernoff bound for weighted bipartite graphs, with cutoff `L` on the
sampled row weights. `s` may be negative or positive. `R` bounds the expected row
weight; `C` the expected column weight. More explicitly, the last term in the bound
uses the total mean `mean q (col p w)` and the two nested Poissonian mgfs. -/
theorem bipartite_tail {p : I → ℝ} {q : J → ℝ} {w : I → J → ℝ}
    (hp : Valid p) (hq : Valid q) {W C L R : ℝ} (hW : 0 < W) (hC : 0 < C)
    (hL : 0 < L) (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ W)
    (hc : ∀ j, col p w j ≤ C) (hr : ∀ i, mean q (w i) ≤ R)
    {u : ℝ} (hu : 0 < u) (s t : ℝ) :
    biprob p q (fun x y => s*t ≤ s*edgeScore w x y) ≤
      (Fintype.card I : ℝ) * Real.exp (psi W u * R - u*L) +
        Real.exp (psi C (psi L s) * mean q (col p w) - s*t) := by
  classical
  let E (y : J → Bool) : Prop := ∃ i, L < row w y i
  have bad : prob q E ≤ (Fintype.card I : ℝ) * Real.exp (psi W u * R-u*L) := by
    calc
      _ ≤ ∑ i, prob q (fun y => L < row w y i) := prob_exists_le_sum hq _
      _ ≤ ∑ _i : I, Real.exp (psi W u*R-u*L) := by
        refine sum_le_sum (fun i _ => ?_)
        calc
          _ ≤ prob q (fun y => u*L ≤ u * score (w i) y) :=
            prob_mono hq (fun y h => mul_le_mul_of_nonneg_left h.le hu.le)
          _ ≤ _ := tail hq hW (hw i) u L
          _ ≤ _ := Real.exp_le_exp.2 <| sub_le_sub_right
            (mul_le_mul_of_nonneg_left (hr i) (psi_nonneg hW.le hu.le)) _
      _ = _ := by simp
  have cond (y : J → Bool) : prob p (fun x => s*t ≤ s*edgeScore w x y) ≤
      (if E y then (1:ℝ) else 0) + Real.exp (-s*t) * Real.exp (psi L s * score (col p w) y) := by
    by_cases he:E y
    · simp only [he, ↓reduceIte]; exact (prob_le_one hp _).trans (le_add_of_nonneg_right (by positivity))
    · simp only [he, ↓reduceIte, zero_add]; rw [← Real.exp_add]
      have hy (i : I) : 0 ≤ row w y i ∧ row w y i ≤ L :=
        ⟨score_nonneg (fun j => (hw i j).1) y, le_of_not_gt fun hi => he ⟨i,hi⟩⟩
      simpa only [edgeScore, mean_row, sub_eq_add_neg, neg_mul, add_comm] using tail hp hL hy s t
  have cn (j : J) : 0 ≤ col p w j ∧ col p w j ≤ C :=
    ⟨sum_nonneg (fun i _ => mul_nonneg (hp i).1 (hw i j).1), hc j⟩
  calc
    _ ≤ _ := ave_mono hq cond
    _ = prob q E + Real.exp (-s*t) * ave q
        (fun y => Real.exp (psi L s * score (col p w) y)) := by
          rw [ave_add, ave_scale]; unfold prob; congr 1; congr 1; ext y; by_cases he : E y <;> simp [he]
    _ ≤ _ := add_le_add bad (mul_le_mul_of_nonneg_left (mgf_le hq hC cn (psi L s)) (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end Erdos66.Bern
