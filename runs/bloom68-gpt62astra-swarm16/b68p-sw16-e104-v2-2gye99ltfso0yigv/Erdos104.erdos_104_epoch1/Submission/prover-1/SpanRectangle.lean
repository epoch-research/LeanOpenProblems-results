import Mathlib

/-! # Dense rectangles for congruence tests of bounded rank -/

open Finset
namespace Erdos104.SpanRectangle

variable {A B : Type*}

/-- All tests at the specified samples succeed. -/
def Common {r : ℕ} (R : A → B → Prop) (s : Fin r → A) (b : B) : Prop :=
  ∀ j, R (s j) b

/-- A test inherited from all samples. -/
def Closed {r : ℕ} (R : A → B → Prop) (s : Fin r → A) (a : A) : Prop :=
  ∀ b, Common R s b → R a b

/-- In any list of `r+1` left inputs one test is implied by the other tests. -/
def Breadth (r : ℕ) (R : A → B → Prop) : Prop :=
  ∀ s : Fin (r+1) → A, ∃ i : Fin (r+1), Closed R (s ∘ i.succAbove) (s i)

noncomputable def bit (p : Prop) : ℕ := by classical exact if p then 1 else 0
@[simp] lemma bit_true : bit True = 1 := by simp [bit]
@[simp] lemma bit_false : bit False = 0 := by simp [bit]

private lemma sum_bit_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ x, bit (P x)) = (univ.filter P).card := by
  rw [card_filter]; apply sum_congr rfl; intro x _; by_cases hx : P x <;> simp [bit,hx]

variable [Fintype A] [Fintype B]

noncomputable def deg (E : A → B → Prop) (b : B) : ℕ := ∑ a, bit (E a b)

noncomputable def edges (E : A → B → Prop) (X : Finset A) (Y : Finset B) : ℕ :=
  ∑ a ∈ X, ∑ b ∈ Y, bit (E a b)

private noncomputable def score {r : ℕ} (E R : A → B → Prop) (s : Fin r → A) : ℕ :=
  ∑ a, ∑ b, bit (E a b ∧ Common R s b ∧ Closed R s a)

omit [Fintype B] in
private lemma deg_pow (E : A → B → Prop) (b : B) (k : ℕ) :
    (deg E b)^k = ∑ s : Fin k → A, bit (∀ i, E (s i) b) := by
  classical
  simp only [deg, sum_bit_eq]
  let e : {f : Fin k → A // ∀ i, E (f i) b} ≃ (Fin k → {a : A // E a b}) :=
    { toFun := fun f i => ⟨f.val i,f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl }
  simpa only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] using
    (Fintype.card_congr e).symm

private lemma breadth_count {r : ℕ} {E R : A → B → Prop} (hr : Breadth r R)
    (hER : ∀ a b, E a b → R a b) :
    ∑ b, (deg E b)^(r+1) ≤ (r+1) * ∑ t : Fin r → A, score E R t := by
  classical
  let F (i : Fin (r+1)) (s : Fin (r+1) → A) (b : B) : ℕ :=
    bit (E (s i) b ∧ Common R (s ∘ i.succAbove) b ∧ Closed R (s ∘ i.succAbove) (s i))
  have hi (i : Fin (r+1)) : (∑ s, ∑ b, F i s b) = ∑ t : Fin r → A, score E R t := by
    rw [← (Fin.insertNthEquiv (fun _ => A) i).sum_comp (fun s => ∑ b, F i s b),
      Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl; intro t _
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    have h : ((Fin.insertNthEquiv (fun _ => A) i) (a,t)) ∘ i.succAbove = t := by
      funext j; exact Fin.insertNth_apply_succAbove (α := fun _ => A) i a t j
    simp only [F, h, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  calc
    _ = ∑ s : Fin (r+1) → A, ∑ b, bit (∀ i, E (s i) b) := by
      simp_rw [deg_pow]; exact sum_comm
    _ ≤ ∑ s : Fin (r+1) → A, ∑ b, ∑ i, F i s b := by
      apply sum_le_sum; intro s _; apply sum_le_sum; intro b _
      by_cases h : ∀ i, E (s i) b
      · obtain ⟨i, hi⟩ := hr s
        have h' : Common R (s ∘ i.succAbove) b := fun j => hER _ _ (h (i.succAbove j))
        calc
          _ = F i s b := by simp [bit, F, h, h', hi]
          _ ≤ _ := single_le_sum (f := fun j => F j s b) (fun _ _ => Nat.zero_le _) (mem_univ i)
      · simp [bit, h]
    _ = ∑ i, ∑ s, ∑ b, F i s b := by simp_rw [sum_comm (f := fun b i => F i _ b)]; exact sum_comm
    _ = _ := by simp [hi]

/-- A relation of breadth `r` containing the distinguished edges `E` contains a complete
rectangle retaining a positive density of the distinguished edges. The estimate is over
nonempty left input only, with no positivity restriction on the degrees. -/
theorem exists_rectangle [Nonempty A] {r : ℕ} {E R : A → B → Prop} (hr : Breadth r R)
    (hER : ∀ a b, E a b → R a b) :
    ∃ X : Finset A, ∃ Y : Finset B, (∀ a ∈ X, ∀ b ∈ Y, R a b) ∧
      (∑ b, (deg E b)^(r+1)) ≤ (r+1) * Fintype.card A ^ r * edges E X Y := by
  classical
  obtain ⟨t, _, ht⟩ := exists_max_image univ (score (r := r) E R) univ_nonempty
  let X := univ.filter (Closed R t); let Y := univ.filter (Common R t)
  refine ⟨X,Y,fun a ha b hb => (mem_filter.mp ha).2 b (mem_filter.mp hb).2,?_⟩
  have heq : score E R t = edges E X Y := by
    simp only [score, edges, X, Y, sum_filter]; apply sum_congr rfl; intro a _
    by_cases h : Closed R t a
    · simp only [h, if_true, and_true]; apply sum_congr rfl; intro b _
      by_cases h' : Common R t b <;> simp [bit, h']
    · simp [h]
  calc
    _ ≤ (r+1) * ∑ s, score E R s := breadth_count hr hER
    _ ≤ (r+1) * ∑ _s : Fin r → A, score E R t :=
      Nat.mul_le_mul_left _ (sum_le_sum fun s _ => ht s (mem_univ _))
    _ = _ := by simp [heq, mul_assoc]

/-- A form using only the total distinguished-edge density. -/
theorem exists_rectangle_total [Nonempty A] {r : ℕ} {E R : A → B → Prop} (hr : Breadth r R)
    (hER : ∀ a b, E a b → R a b) :
    ∃ X : Finset A, ∃ Y : Finset B, (∀ a ∈ X, ∀ b ∈ Y, R a b) ∧
      (edges E univ univ)^(r+1) ≤ (r+1) * (Fintype.card A * Fintype.card B)^r * edges E X Y := by
  obtain ⟨X,Y,h,h'⟩ := exists_rectangle hr hER
  refine ⟨X,Y,h,?_⟩
  have he : edges E univ univ = ∑ b, deg E b := sum_comm
  rw [he]
  calc
    _ ≤ Fintype.card B^r * ∑ b, (deg E b)^(r+1) := by
      simpa using (pow_sum_le_card_mul_sum_pow (s := (univ : Finset B))
        (f := deg E) (fun _ _ => Nat.zero_le _) r)
    _ ≤ _ := by simpa [mul_pow, mul_comm, mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (Fintype.card B^r) h'

section Valued
variable {K Γ V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

omit [Fintype A] [Fintype B] in
/-- Nonarchimedean linear tests in at most `r` dimensions (arbitrary simultaneous
thresholds, depending only on the right input) have breadth at most `r`. -/
theorem valuation_breadth {r : ℕ} (hr : Module.finrank K V ≤ r) (v : Valuation K Γ)
    (x : A → V) {I : B → Type*} (L : (b : B) → I b → V →ₗ[K] K)
    (γ : (b : B) → I b → Γ) :
    Breadth r (fun a b => ∀ j, v (L b j (x a)) ≤ γ b j) := by
  classical
  intro s
  have hn : ¬ LinearIndependent K (x ∘ s) := by
    intro h; have := h.fintype_card_le_finrank.trans hr; simp at this
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨g,hg,j,hj⟩ := hn
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => v (g i)) univ_nonempty
  have hpos : 0 < v (g i) :=
    (zero_lt_iff.mpr <| (v.ne_zero_iff).mpr hj).trans_le <| hi j (mem_univ _)
  refine ⟨i,fun b hb k => (mul_le_mul_iff_right₀ hpos).mp ?_⟩
  let f (l : Fin (r+1)) := g l * L b k (x (s l))
  have hf : ∑ l, f l = 0 := by simpa [Function.comp_apply, f] using congrArg (L b k) hg
  have hfi := eq_neg_of_add_eq_zero_right ((sum_erase_add univ f (mem_univ i)).trans hf)
  calc
    _ = v (f i) := (v.map_mul _ _).symm
    _ = v (∑ l ∈ univ.erase i, f l) := by rw [hfi, v.map_neg]
    _ ≤ _ := v.map_sum_le fun l hl => by
      obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hl).1
      simpa only [f, v.map_mul, Function.comp_apply] using mul_le_mul' (hi _ (mem_univ _)) (hb l' k)

omit [Fintype A] [Fintype B] in
/-- Uniform congruence test in split coordinates. No integrality, transversality,
characteristic or valuation-discreteness assumptions. -/
theorem diameter_breadth (v : Valuation K Γ) (z w : A → K) (Z W D : B → K) (γ : B → Γ) :
    Breadth 4 (fun a b => v ((z a - Z b) * (w a - W b) - D b) ≤ γ b) := by
  let x (a : A) : Fin 4 → K := ![z a * w a, z a, w a, 1]
  let t (b : B) : Fin 4 → K := ![1,-W b,-Z b,Z b * W b - D b]
  let L (b : B) (_ : Unit) : (Fin 4 → K) →ₗ[K] K := {
    toFun := fun x => x ⬝ᵥ (t b)
    map_add' := fun x y => add_dotProduct x y _
    map_smul' := fun c x => smul_dotProduct c x _ }
  convert valuation_breadth (r := 4) (by rw [Module.finrank_fin_fun]) v x L
    (fun b _ => γ b) using 1
  funext a b; apply propext
  have h : (L b ()) (x a) = (z a - Z b) * (w a - W b) - D b := by
    change x a ⬝ᵥ t b = _
    simp [dotProduct, Fin.sum_univ_four, t, x]; ring
  constructor
  · intro h0 j; cases j; rwa [h]
  · intro h0; simpa [h] using h0 ()

end Valued
end Erdos104.SpanRectangle
