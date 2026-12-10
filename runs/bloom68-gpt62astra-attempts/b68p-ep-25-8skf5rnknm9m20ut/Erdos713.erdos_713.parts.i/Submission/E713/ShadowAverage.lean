import Submission.E713.Interface

/-! # Uniform finite averages for the row-reservoir argument -/
namespace E713.Shadow
open Finset
open scoped Classical
noncomputable section
variable {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U]

abbrev size (X : Type*) [Fintype X] : ℝ := Fintype.card X
def av (f : X → ℝ) : ℝ := (∑ x, f x) / size X
def bit (p : Prop) : ℝ := if p then 1 else 0

lemma size_pos (X : Type*) [Fintype X] [Nonempty X] : 0 < size X := by
  exact_mod_cast Fintype.card_pos
lemma bit_nn (p : Prop) : 0 ≤ bit p := by simp [bit]; split <;> norm_num
lemma bit_le (p : Prop) : bit p ≤ 1 := by simp [bit]; split <;> norm_num
lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by unfold bit; split_ifs <;> norm_num <;> tauto
lemma bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by by_cases hp : p <;> simp [bit,hp]
lemma bit_or (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq]
lemma bit_ex (p : X → Prop) : bit (∃ x, p x) ≤ ∑ x, bit (p x) := by
  by_cases h : ∃ x, p x
  · obtain ⟨x,hx⟩ := h
    simpa [bit, hx, show ∃ x, p x from ⟨x,hx⟩] using single_le_sum (f := fun x ↦ bit (p x)) (fun x _ ↦ bit_nn _) (mem_univ x)
  · simpa [bit,h] using sum_nonneg (s := univ) (f := fun x ↦ bit (p x)) (fun x _ ↦ bit_nn _)
lemma av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g := by
  unfold av; gcongr; apply h
lemma av_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f := div_nonneg (sum_nonneg fun i _ ↦ h i) (Nat.cast_nonneg _)
lemma av_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)
@[simp] lemma av_const [Nonempty X] (c : ℝ) : av (fun _ : X ↦ c) = c := by simp [av,nsmul_eq_mul,size,(size_pos X).ne',mul_div_cancel_left₀]
lemma av_bound [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : av f ≤ a := (av_mono h).trans_eq (av_const _)
lemma av_lower [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ av f := (av_const _).symm.le.trans (av_mono h)
lemma av_add (f g : X → ℝ) : av (fun x ↦ f x + g x) = av f + av g := by simp [av,sum_add_distrib,add_div]
lemma av_mul (f : X → ℝ) (c : ℝ) : av (fun x ↦ f x * c) = av f * c := by simp [av,← sum_mul]; ring
lemma av_cmul (c : ℝ) (f : X → ℝ) : av (fun x ↦ c * f x) = c * av f := by simp [av,← mul_sum]; ring
lemma av_sum (s : Finset Y) (f : Y → X → ℝ) : av (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  simp only [av,← sum_div]; rw [sum_comm]
lemma av_swap (f : X → Y → ℝ) : av (fun x ↦ av (f x)) = av (fun y ↦ av fun x ↦ f x y) := by
  simp only [av, ← sum_div]; rw [sum_comm]; ring
lemma av_prod (f : X × Y → ℝ) : av f = av (fun x ↦ av fun y ↦ f (x,y)) := by
  simp only [av,size,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← sum_div]; ring
lemma av_prod_mul (f : X → ℝ) (g : Y → ℝ) : av (fun p : X × Y ↦ f p.1 * g p.2) = av f * av g := by
  rw [av_prod]; simp only [av_cmul,av_mul]
lemma av_equiv (e : X ≃ Y) (f : Y → ℝ) : av (fun x ↦ f (e x)) = av f := by simp [av,size,e.sum_comp,Fintype.card_congr e]
lemma av_set (p : X → Prop) : av (fun x ↦ bit (p x)) = (univ.filter p).card / size X := by simp [av,bit,sum_boole]
lemma av_mem (s : Finset X) : av (fun x ↦ bit (x ∈ s)) = s.card / size X := by rw [av_set]; simp
lemma av_sq [Nonempty X] (f : X → ℝ) : av f ^ 2 ≤ av (fun x ↦ f x ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have hp := size_pos X
  rw [card_univ] at h; unfold av; rw [div_pow]; apply (div_le_div_iff₀ (by positivity) hp).2
  change _ ≤ size X * _ at h
  nlinarith only [mul_le_mul_of_nonneg_right h hp.le]

/-- Expose coordinates of a root triple or a state quadruple. -/
lemma av_three (f : (Fin 3 → X) → ℝ) : av f = av (fun a ↦ av fun b ↦ av fun c ↦ f ![a,b,c]) := by
  let e : (X × X × X) ≃ (Fin 3 → X) := ⟨fun p ↦ ![p.1,p.2.1,p.2.2], fun x ↦ (x 0,x 1,x 2),
    fun _ ↦ rfl,fun x ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← av_equiv e f,av_prod]; apply av_congr; intro a; rw [av_prod]; rfl
lemma av_four (f : (Fin 4 → X) → ℝ) : av f = av (fun a ↦ av fun b ↦ av fun c ↦ av fun d ↦ f ![a,b,c,d]) := by
  let e : (X × X × X × X) ≃ (Fin 4 → X) := ⟨fun p ↦ ![p.1,p.2.1,p.2.2.1,p.2.2.2], fun x ↦ (x 0,x 1,x 2,x 3),
    fun _ ↦ rfl,fun x ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← av_equiv e f,av_prod]; apply av_congr; intro a; rw [av_prod]; apply av_congr; intro b; rw [av_prod]; rfl

/-- If a test confines a fresh coordinate to a small set, charge only its density. -/
lemma fresh_coord [Nonempty X] {k : ℕ} (j : Fin (k+1)) (p : (Fin (k+1) → X) → Prop)
    (s : (Fin (k+1) → X) → Finset X) {c : ℝ} (cap : ∀ x, ((s x).card : ℝ) ≤ c)
    (dep : ∀ x y, (∀ i, i ≠ j → x i = y i) → s x = s y) (hit : ∀ x, p x → x j ∈ s x) :
    av (fun x ↦ bit (p x)) ≤ c / size X := by
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ X) j
  rw [← av_equiv e (fun x ↦ bit (p x)),av_prod,av_swap]
  apply av_bound; intro rest
  let s₀ := s (e (Classical.arbitrary X, rest))
  have hs (v : X) : s (e (v,rest)) = s₀ := by
    apply dep; intro i hij; obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hij
    simp [e,Fin.insertNthEquiv]
  calc
    _ ≤ av (fun v ↦ bit (v ∈ s₀)) := by
      apply av_mono; intro v; apply bit_mono; intro h
      have hh := hit _ h; rwa [hs,show e (v,rest) j = v by simp [e,Fin.insertNthEquiv]] at hh
    _ = _ := av_mem _
    _ ≤ _ := by gcongr; apply cap

end
end E713.Shadow
