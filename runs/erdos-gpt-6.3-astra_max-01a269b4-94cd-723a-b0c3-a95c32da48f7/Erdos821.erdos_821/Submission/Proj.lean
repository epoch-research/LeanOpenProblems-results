import Submission.Law

/-! Coordinate projections and the Hoeffding decomposition for finite product laws. -/

noncomputable section
namespace E821.Law
open Finset
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]

section Put
omit [Fintype ι] [∀ i, Fintype (X i)]

@[simp] lemma put_empty (x y : ∀ i, X i) : put ∅ x y = x := by
  funext i
  simp [put]

lemma put_swap (S : Finset ι) (x y : ∀ i, X i) : put S (put S x y) (put S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [put, hi]

lemma put_union (S T : Finset ι) (x y z : ∀ i, X i) :
    put T (put S x y) z = put (S ∪ T) x (put T y z) := by
  funext i
  by_cases hi : i ∈ T <;> simp [put, hi]

end Put

omit [∀ i, Fintype (X i)] in
@[simp] lemma put_univ (x y : ∀ i, X i) : put univ x y = y := by
  funext i
  simp [put]

variable (q : ∀ i, Law (X i))

lemma w_put_mul (S : Finset ι) (x y : ∀ i, X i) :
    (pi q).w (put S x y) * (pi q).w (put S y x) = (pi q).w x * (pi q).w y := by
  simp only [pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [put, hi, mul_comm]

/-- Swapping the two samples on `S` is a weight-preserving involution. -/
private lemma sum_resample {R : Type} [AddCommMonoid R] (S : Finset ι)
    (G : ℝ → (∀ i, X i) → (∀ i, X i) → R) :
    (∑ x, ∑ y, G ((pi q).w x * (pi q).w y) (put S x y) (put S y x)) =
      ∑ x, ∑ y, G ((pi q).w x * (pi q).w y) x y := by
  let swap : ((∀ i, X i) × (∀ i, X i)) → ((∀ i, X i) × (∀ i, X i)) :=
    fun a => (put S a.1 a.2, put S a.2 a.1)
  have h : Function.Involutive swap := by
    rintro ⟨x,y⟩
    simp [swap, put_swap]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv h.toPerm _ _ ?_
  rintro ⟨x,y⟩
  change _ = G ((pi q).w (put S x y) * (pi q).w (put S y x)) (put S x y) (put S y x)
  rw [w_put_mul]

lemma r_put_put (S : Finset ι) (F : (∀ i, X i) → (∀ i, X i) → ℝ) :
    (pi q).r (fun x => (pi q).r (fun y => F (put S x y) (put S y x))) =
      (pi q).r (fun x => (pi q).r (F x)) := by
  simp only [r, mul_sum, ← mul_assoc]
  exact sum_resample q S fun w x y => w * F x y

lemma c_put_put (S : Finset ι) (F : (∀ i, X i) → (∀ i, X i) → ℂ) :
    (pi q).c (fun x => (pi q).c (fun y => F (put S x y) (put S y x))) =
      (pi q).c (fun x => (pi q).c (F x)) := by
  simp only [c, mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  exact sum_resample q S fun w x y => (w : ℂ) * F x y

lemma r_put (S : Finset ι) (F : (∀ i, X i) → ℝ) :
    (pi q).r (fun x => (pi q).r (fun y => F (put S x y))) = (pi q).r F := by
  simpa only [r_const] using r_put_put q S (fun x _ => F x)

lemma c_put (S : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).c (fun x => (pi q).c (fun y => f (put S x y))) = (pi q).c f := by
  simpa only [c_const] using c_put_put q S (fun x _ => f x)

section Projection
variable (p : Law (∀ i, X i))

@[simp] lemma P_empty (f : (∀ i, X i) → ℂ) : p.P ∅ f = f := by
  funext x
  simp [P]

lemma P_univ (f : (∀ i, X i) → ℂ) : p.P univ f = fun _ => p.c f := by
  funext x
  simp [P]

lemma P_smul (S : Finset ι) (a : ℂ) (f : (∀ i, X i) → ℂ) :
    p.P S (a • f) = a • p.P S f := by
  funext x
  simp only [P, Pi.smul_apply, smul_eq_mul, c_mul]

lemma P_sum {κ : Type} (S : Finset ι) (s : Finset κ) (f : κ → (∀ i, X i) → ℂ) :
    p.P S (∑ k ∈ s, f k) = ∑ k ∈ s, p.P S (f k) := by
  funext x
  simp only [P, Finset.sum_apply, c_sum]

lemma c_P (S : Finset ι) (f : (∀ i, X i) → ℂ) : (pi q).c ((pi q).P S f) = (pi q).c f :=
  c_put q S f

lemma dot_P (S : Finset ι) (f g : (∀ i, X i) → ℂ) :
    (pi q).dot ((pi q).P S f) g = (pi q).dot f ((pi q).P S g) := by
  simpa only [dot, P, put_swap, c_mul', c_mul, c_conj] using
    c_put_put q S (fun x y => conj (f x) * g (put S x y))

lemma P_P (S T : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).P S ((pi q).P T f) = (pi q).P (S ∪ T) f := by
  funext x
  simp only [P, put_union]
  exact c_put q T (fun y => f (put (S ∪ T) x y))

lemma ms_P_le (S : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).ms ((pi q).P S f) ≤ (pi q).ms f := by
  refine le_trans ?_ (r_put q S (fun x => ‖f x‖ ^ 2)).le
  exact (pi q).mono fun x => (pi q).cs (fun y => f (put S x y))

end Projection

section Parts
variable (p : Law (∀ i, X i))

/-- Average on `T` and take the alternating difference over `U`. -/
def altP (U T : Finset ι) (f : (∀ i, X i) → ℂ) : (∀ i, X i) → ℂ :=
  ∑ I ∈ U.powerset, (-1 : ℂ) ^ I.card • p.P (T ∪ I) f

/-- The Hoeffding component supported on exactly `E`. -/
def part (E : Finset ι) (f : (∀ i, X i) → ℂ) : (∀ i, X i) → ℂ :=
  p.altP E Eᶜ f

lemma altP_apply (U T : Finset ι) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    p.altP U T f x = ∑ I ∈ U.powerset, (-1 : ℂ) ^ I.card * p.P (T ∪ I) f x := by
  simp only [altP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma part_apply (E : Finset ι) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    p.part E f x = ∑ J ∈ E.powerset, (-1 : ℂ) ^ J.card * p.P (Eᶜ ∪ J) f x :=
  p.altP_apply E Eᶜ f x

@[simp] lemma altP_empty (T : Finset ι) (f : (∀ i, X i) → ℂ) : p.altP ∅ T f = p.P T f := by
  simp [altP]

lemma altP_insert {i : ι} {U : Finset ι} (hi : i ∉ U) (T : Finset ι) (f : (∀ i, X i) → ℂ) :
    p.altP (insert i U) T f = p.altP U T f - p.altP U (insert i T) f := by
  simp only [altP, sum_powerset_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun I hI => ?_
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hI) hi), pow_succ, mul_neg_one,
    neg_smul, union_insert, insert_union]

lemma altP_eq_zero {U T : Finset ι} (h : ¬Disjoint U T) (f : (∀ i, X i) → ℂ) :
    p.altP U T f = 0 := by
  obtain ⟨i, hiU, hiT⟩ := not_disjoint_iff.mp h
  rw [← insert_erase hiU, p.altP_insert (notMem_erase _ _), insert_eq_of_mem hiT, sub_self]

lemma altP_sum {κ : Type} (U T : Finset ι) (s : Finset κ) (f : κ → (∀ i, X i) → ℂ) :
    p.altP U T (∑ k ∈ s, f k) = ∑ k ∈ s, p.altP U T (f k) := by
  simp only [altP, P_sum, Finset.smul_sum]
  rw [sum_comm]

/-- Splitting by whether a coordinate belongs to `E` cancels the two averages on it. -/
lemma sum_altP (U T : Finset ι) (f : (∀ i, X i) → ℂ) :
    (∑ E ∈ U.powerset, p.altP E (T ∪ (U \ E)) f) = p.P T f := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← ih]
    refine sum_congr rfl fun E hE => ?_
    have hiE := notMem_mono (mem_powerset.mp hE) hi
    rw [insert_sdiff_of_notMem _ hiE, union_insert, insert_sdiff_insert, sdiff_insert,
      erase_eq_of_notMem (notMem_mono sdiff_subset hi), p.altP_insert hiE, add_sub_cancel]

lemma sum_part_powerset (U : Finset ι) (f : (∀ i, X i) → ℂ) :
    (∑ E ∈ U.powerset, p.part E f) = p.P Uᶜ f := by
  rw [← p.sum_altP U]
  refine sum_congr rfl fun E hE => ?_
  have h : Eᶜ = Uᶜ ∪ (U \ E) := by
    ext i
    by_cases hi : i ∈ U
    · simp [hi]
    · simp [hi, notMem_mono (mem_powerset.mp hE) hi]
  rw [part, h]

lemma sum_part (f : (∀ i, X i) → ℂ) : (∑ E : Finset ι, p.part E f) = f := by
  simpa using p.sum_part_powerset univ f

lemma eq_sum_part (f : (∀ i, X i) → ℂ) : f = ∑ E : Finset ι, p.part E f :=
  (p.sum_part f).symm

lemma part_put (E : Finset ι) (f : (∀ i, X i) → ℂ) (x y : ∀ i, X i) :
    p.part E f (put E x y) = p.part E f y := by
  have h (I : Finset ι) (z : ∀ i, X i) : put (Eᶜ ∪ I) (put E x y) z = put (Eᶜ ∪ I) y z := by
    funext i
    by_cases hi : i ∈ E <;> simp [put, hi]
  simp only [part_apply, P, h]

lemma P_altP (S U T : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).P S ((pi q).altP U T f) = (pi q).altP U (S ∪ T) f := by
  simp only [altP, P_sum, P_smul, P_P, union_assoc]

lemma P_part (S E : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).P S ((pi q).part E f) = if Disjoint S E then (pi q).part E f else 0 := by
  rw [part, P_altP]
  split
  · next h => rw [union_eq_right.mpr (subset_compl_iff_disjoint_right.mpr h)]
  · next h => exact (pi q).altP_eq_zero (fun hd => h (disjoint_union_right.mp hd).1.symm) f

end Parts

section Orthogonal
variable {α κ : Type} [Fintype α] (p : Law α)

@[simp] lemma dot_zero (f : α → ℂ) : p.dot f 0 = 0 := by simp [dot]
@[simp] lemma zero_dot (g : α → ℂ) : p.dot 0 g = 0 := by simp [dot]

lemma dot_sum_left (s : Finset κ) (f : κ → α → ℂ) (g : α → ℂ) :
    p.dot (∑ k ∈ s, f k) g = ∑ k ∈ s, p.dot (f k) g := by
  simp only [dot, Finset.sum_apply, map_sum, sum_mul, c_sum]

lemma dot_sum_right (s : Finset κ) (f : α → ℂ) (g : κ → α → ℂ) :
    p.dot f (∑ k ∈ s, g k) = ∑ k ∈ s, p.dot f (g k) := by
  simp only [dot, Finset.sum_apply, mul_sum, c_sum]

lemma ms_sum_of_orthogonal (s : Finset κ) (f : κ → α → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p.dot (f i) (f j) = 0) :
    p.ms (∑ k ∈ s, f k) = ∑ k ∈ s, p.ms (f k) := by
  apply Complex.ofReal_injective
  rw [← dot_self, dot_sum_left, Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [dot_sum_right, sum_eq_single_of_mem i hi, dot_self]
  exact fun j hj hji => h i hi j hj hji.symm

end Orthogonal

lemma dot_part_part {E F : Finset ι} (hne : E ≠ F) (f g : (∀ i, X i) → ℂ) :
    (pi q).dot ((pi q).part E f) ((pi q).part F g) = 0 := by
  have h (S : Finset ι) := dot_P q S ((pi q).part E f) ((pi q).part F g)
  simp only [P_part] at h
  by_cases hef : E ⊆ F
  · obtain ⟨i, hiF, hiE⟩ := not_subset.mp (show ¬ F ⊆ E from fun h' => hne (hef.antisymm h'))
    simpa [hiE, hiF] using h {i}
  · obtain ⟨i, hiE, hiF⟩ := not_subset.mp hef
    simpa [hiE, hiF] using (h {i}).symm

lemma ms_sum_part (s : Finset (Finset ι)) (f : (∀ i, X i) → ℂ) :
    (pi q).ms (∑ E ∈ s, (pi q).part E f) = ∑ E ∈ s, (pi q).ms ((pi q).part E f) :=
  (pi q).ms_sum_of_orthogonal s _ fun _ _ _ _ h => dot_part_part q h f f

lemma sum_ms_part (f : (∀ i, X i) → ℂ) :
    (∑ E : Finset ι, (pi q).ms ((pi q).part E f)) = (pi q).ms f := by
  rw [← ms_sum_part, sum_part]

/-- An alternating projection keeps exactly the components avoiding `T` and containing `U`. -/
lemma altP_part (U T E : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).altP U T ((pi q).part E f) =
      if Disjoint E T ∧ U ⊆ E then (pi q).part E f else 0 := by
  induction U using Finset.induction_on generalizing T with
  | empty => simp [P_part, disjoint_comm]
  | @insert i U hi ih =>
    rw [altP_insert _ hi, ih, ih]
    by_cases hiE : i ∈ E <;> simp [disjoint_insert_right, insert_subset_iff, hiE]

lemma altP_eq_sum_part (U T : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).altP U T f = ∑ E : Finset ι with Disjoint E T ∧ U ⊆ E, (pi q).part E f := by
  calc
    _ = (pi q).altP U T (∑ E : Finset ι, (pi q).part E f) := by rw [sum_part]
    _ = _ := by simp only [altP_sum, altP_part, sum_filter]

lemma ms_altP (U T : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).ms ((pi q).altP U T f) =
      ∑ E : Finset ι, if Disjoint E T ∧ U ⊆ E then (pi q).ms ((pi q).part E f) else 0 := by
  rw [altP_eq_sum_part, ms_sum_part, sum_filter]

lemma ms_sum_P (U T : Finset ι) (f : (∀ i, X i) → ℂ) :
    (pi q).ms (∑ I ∈ U.powerset, (-1 : ℂ) ^ I.card • (pi q).P (T ∪ I) f) =
      ∑ E : Finset ι, if Disjoint E T ∧ U ⊆ E then (pi q).ms ((pi q).part E f) else 0 :=
  ms_altP q U T f

end E821.Law
