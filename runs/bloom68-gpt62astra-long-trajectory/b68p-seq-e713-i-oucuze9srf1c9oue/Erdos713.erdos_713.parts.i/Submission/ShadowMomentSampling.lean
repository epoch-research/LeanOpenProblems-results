import Mathlib

/-! Uniform finite sampling with replacement. Two applications of the power-mean
inequality count an explicit complete bipartite template; no clique-counting
or regularity hypothesis on the relation is involved. -/

set_option backward.isDefEq.respectTransparency false

namespace Shadow713.Moment
open Finset
noncomputable section
open scoped Classical

variable {X Y I K : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype K]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

def bit (p : Prop) : ℝ := if p then 1 else 0

def prob (P : X → Prop) : ℝ := avg fun x ↦ bit (P x)

theorem prob_eq (P : X → Prop) : prob P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  simp [prob, avg, bit]

theorem prob_nonneg (P : X → Prop) : 0 ≤ prob P := by rw [prob_eq]; positivity

theorem prob_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  rw [prob_eq, prob_eq]; gcongr; exact h _

omit [Fintype I] in
theorem prob_union_bound {P : X → Prop} (S : Finset I) (Q : I → X → Prop)
    (h : ∀ x, P x → ∃ i ∈ S, Q i x) : prob P ≤ ∑ i ∈ S, prob (Q i) := by
  simp only [prob_eq, ← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (calc
    (univ.filter P).card ≤ (S.biUnion fun i ↦ univ.filter (Q i)).card := by
      apply card_le_card; intro x hx
      obtain ⟨i, hi, hix⟩ := h x (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hix⟩⟩
    _ ≤ _ := card_biUnion_le)

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  simp_rw [funext h]

theorem avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun x ↦ f (e x)) = avg f := by
  rw [avg, avg, Fintype.card_congr e, Fintype.sum_equiv e _ f fun _ ↦ rfl]

theorem avg_prod (f : X → Y → ℝ) : avg (fun xy : X × Y ↦ f xy.1 xy.2) = avg (fun x ↦ avg (f x)) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm]

theorem avg_comm (f : X → Y → ℝ) : avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg (fun x ↦ f x y)) := by
  simp only [avg, ← sum_div, div_div]; rw [sum_comm, mul_comm]

theorem avg_pow_le (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) : (avg f)^(n+1) ≤ avg (fun x ↦ f x ^ (n+1)) := by
  by_cases h : Fintype.card X = 0
  · simp [avg, h]
  have hp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hj := pow_sum_le_card_mul_sum_pow (s := univ) (f := f) (fun x _ ↦ hf x) n
  simp only [card_univ] at hj
  rw [avg, avg, div_pow, pow_succ (Fintype.card X : ℝ), ← div_div, div_le_div_iff_of_pos_right hp,
    div_le_iff₀ (pow_pos hp n), mul_comm]
  exact hj

theorem prob_forall [DecidableEq I] (P : I → X → Prop) : prob (fun f : I → X ↦ ∀ i, P i (f i)) = ∏ i, prob (P i) := by
  have he : univ.filter (fun f : I → X ↦ ∀ i, P i (f i)) = Fintype.piFinset (fun i ↦ univ.filter (P i)) := by
    ext f; simp [Fintype.mem_piFinset]
  simp only [prob_eq, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) (he.symm ▸ Fintype.card_piFinset (fun i ↦ univ.filter (P i))) using 1 <;> simp
  congr 2

theorem prob_restrict [DecidableEq I] [Nonempty X] (s : Finset I) (P : I → X → Prop) :
    prob (fun f : I → X ↦ ∀ i ∈ s, P i (f i)) = ∏ i ∈ s, prob (P i) := by
  have ht : prob (fun _ : X ↦ True) = 1 := by simp [prob_eq, Fintype.card_ne_zero]
  calc
    _ = ∏ i, prob (fun x ↦ i ∈ s → P i x) := prob_forall _
    _ = ∏ i, if i ∈ s then prob (P i) else 1 := by
      apply prod_congr rfl; intro i _; by_cases h : i ∈ s <;> simp [h,ht]
    _ = _ := by rw [prod_ite_mem]; simp

theorem prob_two [DecidableEq I] [Nonempty X] {i j : I} (hij : i ≠ j) (P Q : X → Prop) :
    prob (fun f : I → X ↦ P (f i) ∧ Q (f j)) = prob P * prob Q := by
  let A (k : I) := if k = i then P else Q
  convert prob_restrict ({i,j} : Finset I) A using 1
  · congr 1; ext f; simp [A,hij.symm]
  · simp [A,hij,hij.symm]

theorem prob_three [DecidableEq I] [Nonempty X] (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (P Q R : X → Prop) : prob (fun f : I → X ↦ P (f i) ∧ Q (f j) ∧ R (f k)) = prob P * prob Q * prob R := by
  let A (l : I) := if l = i then P else if l = j then Q else R
  convert prob_restrict ({i,j,k} : Finset I) A using 1
  · congr 1; ext f; simp [A,hij.symm,hik.symm,hjk.symm]
  · simp [A,hij,hik,hjk,hij.symm,hik.symm,hjk.symm,mul_assoc]

theorem prob_eq_value [Nonempty X] (x : X) : prob (· = x) = 1 / (Fintype.card X : ℝ) := by
  rw [prob_eq]; have h : univ.filter (· = x) = {x} := by ext; simp
  rw [h]; simp

theorem collision [DecidableEq I] [Nonempty X] {Z : Type*} (u v : X → Z) (b : ℝ)
    (hv : ∀ z, prob (fun x ↦ v x = z) ≤ b) (i j : I) (hij : i ≠ j) :
    prob (fun f : I → X ↦ u (f i) = v (f j)) ≤ b := by
  calc
    _ ≤ ∑ x : X, prob (fun f : I → X ↦ f i = x ∧ v (f j) = u x) :=
      prob_union_bound _ _ fun f hf ↦ ⟨_,mem_univ _,rfl,hf.symm⟩
    _ ≤ ∑ _ : X, 1 / (Fintype.card X : ℝ) * b := by
      apply sum_le_sum; intro x _; rw [prob_two hij (· = x) (fun t ↦ v t = u x), prob_eq_value]; gcongr; exact hv _
    _ = _ := by simp [Fintype.card_ne_zero]

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by simp [bit]; split <;> norm_num

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (by positivity)

theorem avg_add (f g : X → ℝ) : avg (fun x ↦ f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_const [Nonempty X] (b : ℝ) : avg (fun _ : X ↦ b) = b := by simp [avg,Fintype.card_ne_zero]

theorem prob_split {P Q R : X → Prop} (h : ∀ x, P x → Q x ∨ R x) : prob P ≤ prob Q + prob R := by
  refine (avg_mono (g := fun x ↦ bit (Q x) + bit (R x)) ?_).trans_eq (avg_add ..)
  intro x; by_cases hp : P x
  · rcases h x hp with hq|hr <;> unfold bit <;> split_ifs <;> norm_num
  · exact (show bit (P x) = 0 by simp [bit,hp]).le.trans (add_nonneg (bit_nonneg _) (bit_nonneg _))

theorem prob_compl [Nonempty X] (P : X → Prop) : prob (fun x ↦ ¬ P x) + prob P = 1 := by
  rw [prob,prob,← avg_add,← avg_const (X := X) 1]; apply avg_congr; intro x; by_cases h : P x <;> simp [bit,h]

/-- Ordered edge sample in the square of `X`. -/
def edgeProb (R : X → X → Prop) : ℝ := prob (fun x : X × X ↦ R x.1 x.2)

def Box {a b : ℕ} (R : X → X → Prop) (f : Fin a ⊕ Fin b → X) : Prop :=
  ∀ i j, R (f (.inl i)) (f (.inr j))

theorem edgeProb_eq (R : X → X → Prop) : edgeProb R = avg (fun y ↦ prob (fun x ↦ R x y)) := by
  exact (avg_prod (fun x y ↦ bit (R x y))).trans (avg_comm _)

/-- Sidorenko for the required complete bipartite graph (with replacement). -/
theorem box_lower (a b : ℕ) (R : X → X → Prop) :
    (edgeProb R ^ (a+1)) ^ (b+1) ≤ prob (Box (a := a+1) (b := b+1) R) := by
  let N (f : Fin (a+1) → X) (y : X) := ∀ i, R (f i) y
  let e := Equiv.sumArrowEquivProdArrow (Fin (a+1)) (Fin (b+1)) X
  have hb : prob (Box (a := a+1) (b := b+1) R) = avg (fun f ↦ prob (N f) ^ (b+1)) := by
    calc
      _ = avg (fun fg : (Fin (a+1) → X) × (Fin (b+1) → X) ↦ bit (∀ j, N fg.1 (fg.2 j))) := by
        rw [← avg_equiv e]; apply avg_congr; intro f
        have hi : Box R f ↔ ∀ j, N (e f).1 ((e f).2 j) := forall_comm
        exact congrArg bit (propext hi)
      _ = avg (fun f ↦ prob (fun g : Fin (b+1) → X ↦ ∀ j, N f (g j))) :=
        avg_prod (fun f (g : Fin (b+1) → X) ↦ bit (∀ j, N f (g j)))
      _ = _ := by apply avg_congr; intro f; exact (prob_forall (fun _ : Fin (b+1) ↦ N f)).trans (by simp)
  have ha : avg (fun f ↦ prob (N f)) = avg (fun y ↦ prob (fun x ↦ R x y) ^ (a+1)) := by
    rw [show avg (fun f ↦ prob (N f)) = avg (fun y ↦ prob (fun f ↦ N f y)) from
      avg_comm (fun (f : Fin (a+1) → X) (y : X) ↦ bit (N f y))]
    apply avg_congr; intro y; exact (prob_forall (fun _ : Fin (a+1) ↦ (fun x ↦ R x y))).trans (by simp)
  rw [hb]; refine le_trans ?_ (avg_pow_le _ (fun f ↦ prob_nonneg (N f)) b)
  apply pow_le_pow_left₀ (pow_nonneg (show 0 ≤ edgeProb R from prob_nonneg _) _); rw [ha,edgeProb_eq]; exact avg_pow_le _ (fun _ ↦ prob_nonneg _) a

end
end Shadow713.Moment
