import FormalConjecturesUtil

/-! # Uniform two-color table on a finite family of bounded-multiplicity words

This is the exponential-moment estimate used for short words of visited grid cells. -/

namespace E138
open Finset Real
open scoped BigOperators

private theorem sum_exp_fair {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) (c : Bool) :
    ∑ b : A → Bool, Real.exp (∑ a, if b a = c then -p a else p a) ≤
      (Fintype.card (A → Bool) : ℝ) * Real.exp (∑ a, p a ^ 2 / 2) := by
  classical
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (i : A) (x : Bool) =>
    Real.exp (if x = c then -p i else p i))]
  have h (a : A) : ∑ x : Bool, Real.exp (if x = c then -p a else p a) ≤
      2 * Real.exp (p a ^ 2 / 2) := by
    rw [Fintype.sum_bool]
    have h₁ := Real.cosh_le_exp_half_sq (p a)
    rw [Real.cosh_eq] at h₁
    cases c <;> simp <;> linarith
  calc
    _ ≤ ∏ a : A, (2 * Real.exp (p a ^ 2 / 2)) := by
      apply Finset.prod_le_prod
      · intro i hi; exact Finset.sum_nonneg fun j hj ↦ (Real.exp_pos _).le
      · intro i hi; exact h i
    _ = _ := by simp [Finset.prod_mul_distrib]

private theorem fair_weighted {A I : Type*} [Fintype A] (W : Finset I) (D J : ℕ) (hJ : 0 < J)
    (w : I → A → ℕ) (hw : ∀ i ∈ W, ∀ a, w i a ≤ J) (hD : ∀ i ∈ W, ∑ a, w i a = D)
    (hEnt : 2 * (W.card : ℝ) < Real.exp ((D : ℝ) / (8 * (J : ℝ)))) :
    ∃ b : A → Bool, ∀ i ∈ W, ∀ c : Bool, D ≤ 4 * (∑ a, if b a = c then w i a else 0) := by
  classical
  let Z := (Fintype.card (A → Bool) : ℝ)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hJR : (0:ℝ) < J := by exact_mod_cast hJ
  let E := Real.exp ((D : ℝ) / (8 * (J : ℝ)))
  let p (i : I) (a : A) := (w i a : ℝ) / (2 * (J : ℝ))
  let F (i : I) (c : Bool) (b : A → Bool) :=
    Real.exp (∑ a, if b a = c then -p i a else p i a)
  have hF (i : I) (hi : i ∈ W) (c : Bool) : ∑ b : A → Bool, F i c b ≤ Z * E := by
    refine (sum_exp_fair (p i) c).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZ.le)
    calc
      ∑ a, (p i a)^2 / 2 ≤ ∑ a, (w i a : ℝ) / (8 * J) := by
        apply Finset.sum_le_sum; intro a ha
        have hw' : (w i a : ℝ) ≤ J := by exact_mod_cast hw i hi a
        dsimp [p]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (w i a) : 0 ≤ (w i a : ℝ))]
      _ = _ := by rw [← Finset.sum_div]; congr 1; exact_mod_cast hD i hi
  let G (b : A → Bool) := ∑ i ∈ W, ∑ c : Bool, F i c b
  have hG : ∑ b, G b ≤ Z * (2 * (W.card : ℝ) * E) := by
    dsimp [G]; rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ W, ∑ _c : Bool, Z * E := by
        apply Finset.sum_le_sum; intro i hi; rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun c hc => hF i hi c)
      _ = _ := by simp; ring
  obtain ⟨b,hb⟩ : ∃ b, G b ≤ 2 * (W.card : ℝ) * E := by
    by_contra! h
    have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b (_ : b ∈ univ) => h b)
    have hcontra : Z * (2 * (W.card : ℝ) * E) < ∑ b, G b := by simpa [Z] using hl
    exact (not_lt_of_ge hG) hcontra
  refine ⟨b, fun i hi c => ?_⟩
  have hle : F i c b ≤ G b := by
    refine (Finset.single_le_sum (s := univ) (f := fun c' : Bool ↦ F i c' b)
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ c)).trans ?_
    exact Finset.single_le_sum (f := fun i' ↦ ∑ c' : Bool, F i' c' b)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hi
  have hexp : F i c b < Real.exp ((D : ℝ) / (4 * J)) := by
    refine hle.trans_lt <| hb.trans_lt ?_
    calc
      2 * (W.card : ℝ) * E < E * E := mul_lt_mul_of_pos_right hEnt (Real.exp_pos _)
      _ = _ := by dsimp [E]; rw [←Real.exp_add]; congr 1; ring
  have hf := Real.exp_lt_exp.mp hexp
  have heq : ∑ a, (if b a = c then -p i a else p i a) =
      (((∑ a, w i a : ℕ) : ℝ) - 2 * ((∑ a, if b a = c then w i a else 0:ℕ) : ℝ)) / (2 * J) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro a ha
    by_cases h : b a = c <;> simp [h,p]
    ring
  rw [heq,hD i hi] at hf
  have : (D:ℝ) ≤ 4*((∑ a, if b a = c then w i a else 0:ℕ):ℝ) := by
    field_simp at hf; nlinarith
  exact_mod_cast this

/-- For a finite collection `W` of length-`D` templates over any alphabet, there is a single
binary assignment to the alphabet with at least a quarter of either bit in every template
whose maximum multiplicity is at most `J`. -/
theorem gridFair {A : Type*} [DecidableEq A] (D J : ℕ) (hJ : 0 < J)
    (W : Finset (Fin D → A))
    (hEnt : 2 * (W.card : ℝ) < Real.exp ((D : ℝ) / (8 * (J : ℝ)))) :
    ∃ b : A → Bool, ∀ w ∈ W, (∀ v, ((univ : Finset (Fin D)).filter fun t => w t = v).card ≤ J) →
      ∀ c : Bool, D ≤ 4 * (univ.filter (fun t => b (w t) = c)).card := by
  classical
  let V := W.biUnion fun w => univ.image w
  let U := W.filter fun w => ∀ v, (univ.filter fun t => w t = v).card ≤ J
  have hm (i : U) (t : Fin D) : i.val t ∈ V := by
    exact mem_biUnion.mpr ⟨i.val,(mem_filter.mp i.property).1,mem_image_of_mem _ (mem_univ _)⟩
  let p (i : U) (t : Fin D) : V := ⟨i.val t,hm i t⟩
  let w (i : U) (a : V) := (univ.filter (fun t => p i t = a)).card
  have hJ' (i : U) (_ : i ∈ (univ : Finset U)) (a : V) : w i a ≤ J := by
    have := (mem_filter.mp i.property).2 a.val
    simpa [w, p, Subtype.ext_iff] using this
  have htot (i : U) (_ : i ∈ (univ : Finset U)) : ∑ a, w i a = D := by
    simpa [w] using Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin D)) univ (p i)
  have hEnt' : 2 * ((univ : Finset U).card : ℝ) < Real.exp ((D:ℝ)/(8*(J:ℝ))) := by
    refine lt_of_le_of_lt ?_ hEnt
    simp only [card_univ, Fintype.card_coe]; gcongr; exact Finset.filter_subset _ _
  obtain ⟨b,hb⟩ := fair_weighted (univ : Finset U) D J hJ w hJ' htot hEnt'
  let b' (a:A) := if ha : a∈V then b ⟨a,ha⟩ else false
  refine ⟨b',fun u hu hmul c => ?_⟩
  let i : U := ⟨u,mem_filter.mpr ⟨hu,hmul⟩⟩
  have hit : ∑ a, (if b a = c then w i a else 0) = (univ.filter fun t => b (p i t) = c).card := by
    rw [← Finset.sum_filter]
    simpa [w] using Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin D))
      (univ.filter fun a => b a = c) (p i)
  have hres := hb i (mem_univ _) c
  rw [hit] at hres
  have heq (t : Fin D) : b' (u t) = b (p i t) := by
    have hmem : u t ∈ V := hm i t
    simp [b',hmem,p,i]
  simpa only [heq] using hres

/-- An injective short sampling window, used by the macro assembly. -/
theorem exists_fair_injective {D : ℕ} {V : Type*} [DecidableEq V]
    (W : Finset (Fin D → V)) (hW : 2 * (W.card : ℝ) < Real.exp ((D:ℝ)/32)) :
    ∃ b : V → Bool, ∀ w ∈ W, Function.Injective w → ∀ c : Bool,
      D ≤ 4 * (Finset.univ.filter (fun t : Fin D => b (w t) = c)).card := by
  classical
  obtain ⟨b,hb⟩ := gridFair D 1 (by decide) W (hW.trans_le (Real.exp_le_exp.mpr (by
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) D])))
  refine ⟨b,fun w hw hinj => hb w hw (fun v => ?_)⟩
  apply Finset.card_le_one.mpr
  intro a ha j hj
  exact hinj <| (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hj).2.symm

end E138
