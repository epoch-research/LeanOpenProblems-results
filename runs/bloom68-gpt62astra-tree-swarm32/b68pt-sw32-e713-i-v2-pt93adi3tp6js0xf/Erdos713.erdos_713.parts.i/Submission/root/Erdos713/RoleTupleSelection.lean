import Submission.Erdos713.WeightedPattern

/-! # Selecting simultaneously good role tuples under endpoint budgets -/

/- # Uniform finite averages over a tuple of role vertices -/

namespace E713.RoleSelect

open Finset
open scoped Classical BigOperators

/-- The uniform average of a real-valued function on a finite type. -/
noncomputable def avg {A : Type*} [Fintype A] (F : A → ℝ) : ℝ :=
  (∑ a, F a) / Fintype.card A

theorem avg_eq_expect {A : Type*} [Fintype A] (F : A → ℝ) :
    avg F = 𝔼 a, F a := (Fintype.expect_eq_sum_div_card _).symm

@[simp] theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (b : ℝ) :
    avg (fun _ : A ↦ b) = b := by rw [avg_eq_expect, Fintype.expect_const]

theorem avg_mono {A : Type*} [Fintype A] {F G : A → ℝ} (h : ∀ a, F a ≤ G a) :
    avg F ≤ avg G := by
  rw [avg_eq_expect, avg_eq_expect]
  exact Finset.expect_le_expect fun x _ ↦ h x

theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (F : A × B → ℝ) :
    avg F = avg (fun a ↦ avg (fun b ↦ F (a,b))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card B : ℝ)]

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (F : B → ℝ) :
    avg (fun a ↦ F (e a)) = avg F := by simp only [avg, Equiv.sum_comp, Fintype.card_congr e]

variable {I V : Type*} [Fintype I] [Fintype V]

/-- Resampling a single coordinate does not change the uniform average. -/
theorem avg_resample [Nonempty V] (F : (I → V) → ℝ) (k : I) :
    avg F = avg (fun f ↦ avg (fun z ↦ F (Function.update f k z))) := by
  let e : ((I → V) × V) ≃ ((I → V) × V) :=
    { toFun := fun ⟨f,z⟩ ↦ (Function.update f k z, f k)
      invFun := fun ⟨f,z⟩ ↦ (Function.update f k z, f k)
      left_inv := by rintro ⟨f,z⟩; simp [Function.update_idem, Function.update_eq_self]
      right_inv := by rintro ⟨f,z⟩; simp [Function.update_idem, Function.update_eq_self] }
  let W : ((I → V) × V) → ℝ := fun p ↦ F p.1
  calc
    avg F = avg W := by rw [avg_prod]; simp [W]
    _ = avg (fun p ↦ W (e p)) := (avg_equiv e W).symm
    _ = _ := avg_prod _

variable [Nonempty V]

/-- A single role of a uniform tuple is uniform. -/
theorem avg_one (B : V → ℝ) (i : I) : avg (fun f : I → V ↦ B (f i)) = avg B := by
  rw [avg_resample (fun f : I → V ↦ B (f i)) i]
  simp

/-- Integrate the last argument of a three-role kernel. The first two roles may coincide. -/
theorem avg_three (B : V → V → V → ℝ) (i j k : I) (hki : k ≠ i) (hkj : k ≠ j) :
    avg (fun f : I → V ↦ B (f i) (f j) (f k)) = avg (fun f : I → V ↦ avg (B (f i) (f j))) := by
  rw [avg_resample (fun f : I → V ↦ B (f i) (f j) (f k)) k]
  simp only [Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm, Function.update_self]

theorem avg_three_le (B : V → V → V → ℝ) (i j k : I) (hki : k ≠ i) (hkj : k ≠ j)
    (b : ℝ) (h : ∀ x y, avg (B x y) ≤ b) :
    avg (fun f : I → V ↦ B (f i) (f j) (f k)) ≤ b := by
  rw [avg_three B i j k hki hkj, ← avg_const (A := I → V) b]
  exact avg_mono fun f ↦ h (f i) (f j)

/-- Distinct coordinates of a uniform tuple are independent and uniform. -/
theorem avg_two (B : V → V → ℝ) (i k : I) (hki : k ≠ i) :
    avg (fun f : I → V ↦ B (f i) (f k)) = avg (fun x ↦ avg (B x)) :=
  (avg_three (fun x _ ↦ B x) i i k hki hki).trans (avg_one (fun x ↦ avg (B x)) i)

theorem avg_two_le (B : V → V → ℝ) (i k : I) (hki : k ≠ i)
    (b : ℝ) (h : ∀ x, avg (B x) ≤ b) : avg (fun f : I → V ↦ B (f i) (f k)) ≤ b :=
  avg_three_le (fun x _ ↦ B x) i i k hki hki b fun x _ ↦ h x

theorem avg_collision (i j : I) (hij : i ≠ j) :
    avg (fun f : I → V ↦ if f i = f j then 1 else 0) = 1 / Fintype.card V := by
  rw [avg_two (fun x y : V ↦ if x = y then 1 else 0) i j hij.symm]
  simp only [avg, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  field_simp

end E713.RoleSelect

/- # The loss from noninjective role tuples -/

namespace E713.RoleSelect

open Finset Function
open scoped Classical

theorem avg_noninjective_le_of_pairs {I V X : Type*} [Fintype I] [Fintype X] (f : X → I → V)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ i j, i ≠ j → avg (fun x => if f x i = f x j then (1 : ℝ) else 0) ≤ δ) :
    avg (fun x => if ¬Injective (f x) then (1 : ℝ) else 0) ≤ (Fintype.card I : ℝ)^2 * δ := by
  classical
  let C (x : X) (z : I × I) : ℝ := if z.1 ≠ z.2 ∧ f x z.1 = f x z.2 then 1 else 0
  have hC (x : X) : (if ¬Injective (f x) then (1:ℝ) else 0) ≤ ∑ z, C x z := by
    split
    · rename_i hi; unfold Injective at hi; push Not at hi
      obtain ⟨i,j,heq,hij⟩ := hi
      have h := single_le_sum (s := univ) (f := C x) (fun z _ => by dsimp [C]; split <;> positivity) (mem_univ (i,j))
      simpa [C,hij,heq] using h
    · apply sum_nonneg; intro z _; dsimp [C]; split <;> positivity
  calc
    _ ≤ avg (fun x => ∑ z, C x z) := div_le_div_of_nonneg_right (sum_le_sum fun x _ => hC x) (by positivity)
    _ = ∑ z, avg (fun x => C x z) := by simp only [avg,← sum_div]; rw [sum_comm]
    _ ≤ ∑ _ : I × I, δ := by
      apply sum_le_sum; rintro ⟨i,j⟩ _
      by_cases h : i = j
      · subst j; simpa [avg,C] using hδ
      · simpa [C,h] using hp i j h
    _ = _ := by simp [sq,mul_assoc]

theorem avg_noninjective_le {I V : Type*} [Fintype I] [Fintype V] [Nonempty V] :
    avg (fun f : I → V => if ¬Injective f then (1:ℝ) else 0) ≤ (Fintype.card I : ℝ)^2 / (Fintype.card V : ℝ) := by
  simpa [div_eq_mul_inv] using avg_noninjective_le_of_pairs (fun f : I → V => f)
    (δ := 1 / (Fintype.card V : ℝ)) (by positivity) (fun i j h => (avg_collision (V:=V) i j h).le)

end E713.RoleSelect

/- # Choosing simultaneous role labels with terminal loss budgets -/

namespace E713.RoleSelect

open Finset
open scoped Classical

/-- Basic weighted existence principle. All good edge weights, all loss budgets and an
independent side condition can be enforced simultaneously. -/
lemma budget_select {A E B : Type*} [Fintype A] [Nonempty A] [Fintype E] [Fintype B]
    (w : A → E → ℝ) (loss : A → B → ℝ) (good : A → Prop)
    (γ δ p eps : ℝ) (β : B → ℝ)
    (hw0 : ∀ a i, 0 ≤ w a i) (hw1 : ∀ a i, w a i ≤ 1)
    (hl0 : ∀ a j, 0 ≤ loss a j) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hp : p ≤ (∑ a, ∏ i, w a i) / (Fintype.card A : ℝ))
    (hb : ∀ j, (∑ a, loss a j) / (Fintype.card A : ℝ) ≤ β j)
    (hg : (∑ a, (if good a then (0:ℝ) else 1)) / (Fintype.card A : ℝ) ≤ eps)
    (hroom : γ + eps + (∑ j, β j)/δ < p) :
    ∃ a, good a ∧ (∀ i, γ ≤ w a i) ∧ ∀ j, loss a j ≤ δ := by
  classical
  by_contra! hn
  have ht (a : A) : (∏ i, w a i) ≤ γ + (if good a then (0:ℝ) else 1) + (∑ j, loss a j)/δ := by
    have hw := prod_le_one (s:=univ) (fun i _ ↦ hw0 a i) (fun i _ ↦ hw1 a i)
    have hs : 0 ≤ (∑ j, loss a j)/δ :=
      div_nonneg (sum_nonneg fun i _ ↦ hl0 a i) hδ.le
    by_cases hG : good a
    · simp only [if_pos hG, add_zero]
      by_cases hh : ∀ i, γ ≤ w a i
      · obtain ⟨j,hj⟩ := hn a hG hh
        have hh := single_le_sum (f := loss a) (fun i _ ↦ hl0 a i) (mem_univ j)
        have hh' : 1 ≤ (∑ j, loss a j)/δ := (one_le_div hδ).mpr (hj.le.trans hh)
        linarith
      · push Not at hh
        obtain ⟨i,hi⟩ := hh
        have hwi := prod_le_prod_of_subset_of_le_one (singleton_subset_iff.mpr (mem_univ i))
          (fun i _ ↦ hw0 a i) (fun i _ _ ↦ hw1 a i)
        simp only [prod_singleton] at hwi
        linarith
    · rw [if_neg hG]
      linarith
  have hh := sum_le_sum (s := univ) (fun a _ ↦ ht a)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div] at hh
  have hA : 0 < (Fintype.card A : ℝ) := by positivity
  have hL (j : B) := (div_le_iff₀ hA).mp (hb j)
  have hsum := sum_le_sum (s:=univ) (fun j _ ↦ hL j)
  rw [← sum_mul, sum_comm] at hsum
  have hge := (div_le_iff₀ hA).mp hg
  have hpe := (le_div_iff₀ hA).mp hp
  have hroom' := mul_lt_mul_of_pos_right hroom hA
  rw [add_mul,add_mul,div_mul_eq_mul_div] at hroom'
  linarith [div_le_div_of_nonneg_right hsum hδ.le]

end E713.RoleSelect

/- # Finite role tuple selection from endpoint-marginal estimates -/

namespace E713.RoleSelect

open Finset Fintype
open scoped BigOperators Classical

/-- Select a single role tuple with all normalized native kernels at least `γ*C`,
all unrelated-role losses for each incidence at most `δ`, and all other-role losses
for each controller at most `δ`.  The marginal cost input uses assignments with
independent uniform labels; it does not require conditional independence under the
homomorphism weight. -/
theorem select_tuple_uniform {V : Type*} [Fintype V] [Nonempty V] (F : Pattern)
    (K : V → V → ℝ) (E : F.IEdge → F.Role → (F.Role → V) → ℝ)
    (M : F.Role → F.Role → (F.Role → V) → ℝ)
    (p C γ δ βE βM bI : ℝ) (hp : 0 ≤ p) (hC : 0 < C) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hK : ∀ x y, 0 ≤ K x y ∧ K x y ≤ C) (hd : p ≤ 𝔼 x, 𝔼 y, K x y)
    (hE0 : ∀ e r a, 0 ≤ E e r a) (hM0 : ∀ r s a, 0 ≤ M r s a)
    (hE : ∀ e r, 𝔼 a, E e r a ≤ βE) (hM : ∀ r s, 𝔼 a, M r s a ≤ βM)
    (hI : (𝔼 a : F.Role → V, if Function.Injective a then (0:ℝ) else 1) ≤ bI)
    (hgap : γ + bI + ((F.edgeCount : ℝ)*(Fintype.card F.Role : ℝ)*βE +
      (Fintype.card F.Role : ℝ)^2*βM)/δ < (p/C)^((F.leftSize*F.rightSize)*F.edgeCount)) :
    ∃ a : F.Role ↪ V, (∀ e, γ*C ≤ K (a (.inl (F.left e))) (a (.inr (F.right e)))) ∧
      (∀ e r, E e r a ≤ δ) ∧ ∀ r s, M r s a ≤ δ := by
  classical
  let W (x y : V) := K x y/C
  have hW (x y : V) : 0 ≤ W x y ∧ W x y ≤ 1 :=
    ⟨div_nonneg (hK _ _).1 hC.le, (div_le_one hC).mpr (hK _ _).2⟩
  have hmean : p/C ≤ 𝔼 x, 𝔼 y, W x y := by
    dsimp [W]; simp_rw [← expect_div]; exact div_le_div_of_nonneg_right hd hC.le
  have hpF := Weight.pattern_lower F W (div_nonneg hp hC.le) (C:=1) le_rfl hW hmean
  rw [div_one] at hpF
  let T := (F.IEdge × F.Role) ⊕ (F.Role × F.Role)
  let loss (a : F.Role → V) : T → ℝ := Sum.elim (fun er ↦ E er.1 er.2 a) (fun rs ↦ M rs.1 rs.2 a)
  let β : T → ℝ := Sum.elim (fun _ ↦ βE) (fun _ ↦ βM)
  have hL (a) (j : T) : 0 ≤ loss a j := by cases j <;> first | exact hE0 _ _ _ | exact hM0 _ _ _
  have hbound (j : T) : (𝔼 a, loss a j) ≤ β j := by
    cases j <;> first | exact hE _ _ | exact hM _ _
  have hβ : (∑ j, β j) = (F.edgeCount : ℝ)*(Fintype.card F.Role : ℝ)*βE +
      (Fintype.card F.Role : ℝ)^2*βM := by
    simp [β,T,Fintype.sum_sum_type,Pattern.IEdge,pow_two]
  let w (a : F.Role → V) (e : F.IEdge) := W (a (.inl (F.left e))) (a (.inr (F.right e)))
  obtain ⟨a,hi,hk,hm⟩ := budget_select w loss Function.Injective γ δ _ bI β
    (fun _ _ ↦ (hW _ _).1) (fun _ _ ↦ (hW _ _).2) hL hγ hδ
    (by simpa only [w,Fintype.expect_eq_sum_div_card] using hpF)
    (by intro j; simpa only [Fintype.expect_eq_sum_div_card] using hbound j)
    (by
      rw [Fintype.expect_eq_sum_div_card] at hI
      convert hI using 2
      refine sum_congr rfl ?_
      intro a _; by_cases h : Function.Injective a <;> simp [h]) (by simpa only [hβ] using hgap)
  exact ⟨⟨a,hi⟩,fun e ↦ (le_div_iff₀ hC).mp (hk e), fun e r ↦ hm (.inl (e,r)), fun r s ↦ hm (.inr (r,s))⟩

end E713.RoleSelect

/- # Role labels with bounded conditional endpoint losses -/

namespace E713.RoleSelect

open Finset Fintype Function
open scoped BigOperators Classical

private theorem avg_irrel {X : Type*} (f : X → ℝ) (i j : Fintype X) : @avg X i f = @avg X j f := by
  rw [Subsingleton.elim i j]

/-- From endpoint budgets against a separate uniformly chosen vertex, select all
role labels at the same time.  Incidence losses for either endpoint of the incidence,
and controller losses at the controller itself, are deliberately not tested. -/
theorem select_role_tuple {V : Type*} [Fintype V] [Nonempty V] (F : Pattern)
    (K : V → V → ℝ) (lossE : F.IEdge → F.Role → V → V → V → ℝ)
    (lossM : F.Role → F.Role → V → V → ℝ)
    (p C γ δ βE βM : ℝ) (hp : 0 ≤ p) (hC : 0 < C) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hBE : 0 ≤ βE) (hBM : 0 ≤ βM)
    (hK : ∀ x y, 0 ≤ K x y ∧ K x y ≤ C) (hd : p ≤ 𝔼 x, 𝔼 y, K x y)
    (hE0 : ∀ e r x y z, 0 ≤ lossE e r x y z) (hM0 : ∀ r s x z, 0 ≤ lossM r s x z)
    (hE : ∀ e r, r ≠ .inl (F.left e) → r ≠ .inr (F.right e) →
      ∀ x y, (𝔼 z, lossE e r x y z) ≤ βE)
    (hM : ∀ r s, r ≠ s → ∀ x, (𝔼 z, lossM r s x z) ≤ βM)
    (gap : γ + (Fintype.card F.Role : ℝ)^2 / (Fintype.card V : ℝ) +
      ((F.edgeCount : ℝ)*(Fintype.card F.Role : ℝ)*βE + (Fintype.card F.Role : ℝ)^2*βM)/δ <
        (p/C)^((F.leftSize*F.rightSize)*F.edgeCount)) :
    ∃ a : F.Role ↪ V, (∀ e, γ*C ≤ K (a (.inl (F.left e))) (a (.inr (F.right e)))) ∧
      (∀ e r, r ≠ .inl (F.left e) → r ≠ .inr (F.right e) →
        lossE e r (a (.inl (F.left e))) (a (.inr (F.right e))) (a r) ≤ δ) ∧
      ∀ r s, r ≠ s → lossM r s (a r) (a s) ≤ δ := by
  classical
  let P (e : F.IEdge) (r : F.Role) := r ≠ .inl (F.left e) ∧ r ≠ .inr (F.right e)
  let E (e : F.IEdge) (r : F.Role) (a : F.Role → V) :=
    if P e r then lossE e r (a (.inl (F.left e))) (a (.inr (F.right e))) (a r) else 0
  let M (r s : F.Role) (a : F.Role → V) := if r ≠ s then lossM r s (a r) (a s) else 0
  have h₁ (e r) : 𝔼 a, E e r a ≤ βE := by
    by_cases h : P e r
    · simp only [E, if_pos h, ← avg_eq_expect]
      exact (avg_irrel _ _ _).le.trans (avg_three_le (lossE e r) _ _ _ h.1 h.2 βE
        (fun x y ↦ by simpa only [avg_eq_expect] using hE e r h.1 h.2 x y))
    · simpa only [E, if_neg h, Fintype.expect_const] using hBE
  have h₂ (r s) : 𝔼 a, M r s a ≤ βM := by
    by_cases h : r ≠ s
    · simp only [M, if_pos h, ← avg_eq_expect]
      exact (avg_irrel _ _ _).le.trans (avg_two_le (lossM r s) r s h.symm βM
        (fun x ↦ by simpa only [avg_eq_expect] using hM r s h x))
    · simpa only [M, if_neg h, Fintype.expect_const] using hBM
  have h₃ := avg_noninjective_le (I:=F.Role) (V:=V)

  obtain ⟨a,ha,he,hm⟩ := select_tuple_uniform F K E M p C γ δ βE βM _ hp hC hγ hδ hK hd
    (by intros; dsimp only [E]; split <;> first | exact hE0 .. | rfl)
    (by intros; dsimp only [M]; split <;> first | exact hM0 .. | rfl)
    h₁ h₂ (by
      rw [← avg_eq_expect]
      exact (avg_mono (F:=fun f : F.Role → V ↦ if Injective f then (0:ℝ) else 1)
        (G:=fun f : F.Role → V ↦ if ¬ Injective f then (1:ℝ) else 0)
        (fun f ↦ by by_cases h : Injective f <;> simp [h])).trans ((avg_irrel _ _ _).le.trans h₃)) gap
  exact ⟨a,ha,fun e r h₁ h₂ ↦ by simpa only [E, if_pos (show P e r from ⟨h₁,h₂⟩)] using he e r,
    fun r s h ↦ by simpa only [M, if_pos h] using hm r s⟩

end E713.RoleSelect
