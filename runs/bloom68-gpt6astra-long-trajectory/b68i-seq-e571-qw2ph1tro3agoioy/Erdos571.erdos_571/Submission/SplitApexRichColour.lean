import Submission.SplitApexRichFinite
import Submission.SplitApexRichBasic

/-! # Endpoint separation and uniform role colours of physical packings -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Rich
open Finset SimpleGraph OrientedTheta
variable {V R A I C : Type*}

/-- The endpoint event and one/two disjoint interior tests have the exact
product moments under a uniform finite role colouring. -/
theorem colouring_moments [Fintype V] [Fintype R] [Fintype A] [Fintype C] [Nonempty C]
    (root : R → V) (middle : I → A → V)
    (hi : Function.Injective (Sum.elim root (fun ia : I × A => middle ia.1 ia.2)))
    (cr : R → C) (cm : A → C) :
    let e := fun χ : V → C => ∀ r, χ (root r) = cr r
    let test := fun i (χ : V → C) => ∀ a, χ (middle i a) = cm a
    let b : ℝ := (Fintype.card C : ℝ)⁻¹
    average (fun χ => indicator (e χ)) = b^Fintype.card R ∧
    (∀ i, average (fun χ => indicator (e χ)*indicator (test i χ)) =
      b^Fintype.card R * b^Fintype.card A) ∧
    (∀ i k, i ≠ k → average (fun χ => indicator (e χ)*
      (indicator (test i χ)*indicator (test k χ))) =
        b^Fintype.card R * (b^Fintype.card A)^2) := by
  dsimp only
  have hr : Function.Injective root := by
    intro x y h
    exact Sum.inl.inj (hi (a₁ := Sum.inl x) (a₂ := Sum.inl y) h)
  refine ⟨average_colour_indicator root hr cr,?_,?_⟩
  · intro i
    let f : R ⊕ A → V := Sum.elim root (middle i)
    have hf : Function.Injective f := by
      intro x y h
      have he : Sum.map id (fun a => (i,a)) x = Sum.map id (fun a => (i,a)) y := by
        apply hi
        cases x <;> cases y <;> exact h
      cases x <;> cases y <;> simp_all
    have he (χ : V → C) : indicator (∀ r, χ (root r) = cr r)*
        indicator (∀ a, χ (middle i a) = cm a) =
        indicator (∀ z, χ (f z) = Sum.elim cr cm z) := by
      rw [indicator_mul]
      congr 1
      simp [f,Sum.forall]
    simp_rw [he]
    rw [average_colour_indicator f hf]
    simp [Fintype.card_sum,pow_add]
  · intro i k hik
    let sel : Bool → I := fun b => if b then k else i
    have hs : Function.Injective sel := by
      intro b c h
      cases b <;> cases c <;> simp_all [sel]
    let f : R ⊕ (Bool × A) → V := Sum.elim root (fun ba => middle (sel ba.1) ba.2)
    have hf : Function.Injective f := by
      intro x y h
      have he : Sum.map id (fun ba : Bool × A => (sel ba.1,ba.2)) x =
          Sum.map id (fun ba : Bool × A => (sel ba.1,ba.2)) y := by
        apply hi
        cases x <;> cases y <;> exact h
      cases x with
      | inl x => cases y <;> simp_all
      | inr x =>
        cases y with
        | inl y => simp_all
        | inr y =>
          simp only [Sum.map_inr,Sum.inr.injEq,Prod.mk.injEq] at he
          exact congrArg Sum.inr (Prod.ext (hs he.1) he.2)
    let c : R ⊕ (Bool × A) → C := Sum.elim cr (fun ba => cm ba.2)
    have he (χ : V → C) : indicator (∀ r, χ (root r) = cr r)*
        (indicator (∀ a, χ (middle i a) = cm a)*indicator (∀ a, χ (middle k a) = cm a)) =
        indicator (∀ z, χ (f z) = c z) := by
      simp only [indicator_mul]
      congr 1
      simp [f,c,sel,Sum.forall,Bool.forall_bool,Prod.forall,and_comm]
    simp_rw [he]
    rw [average_colour_indicator f hf c]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,pow_add]
    rw [mul_comm 2, pow_mul]

/-- One fair physical split retains a quarter of any directed loop-free relation.
No assumption that its original two coordinate domains are disjoint is made. -/
theorem directed_endpoint_partition [Fintype V] (E : Finset (V × V))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ χ : V → Bool, E.card ≤ 4*(E.filter (fun e => χ e.1 = false ∧ χ e.2 = true)).card := by
  let score (χ : V → Bool) : ℝ :=
    ((E.filter (fun e => χ e.1 = false ∧ χ e.2 = true)).card : ℝ)
  have hscore (χ : V → Bool) : score χ =
      ∑ e ∈ E, indicator (χ e.1 = false ∧ χ e.2 = true) := by
    simp only [score,indicator,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_congr rfl
    intro e _
    by_cases h : χ e.1 = false ∧ χ e.2 = true <;> simp [h]
  have hedge (e : V × V) (he : e ∈ E) :
      average (fun χ : V → Bool => indicator (χ e.1 = false ∧ χ e.2 = true)) = 1/4 := by
    let f : Bool → V := fun b => if b then e.2 else e.1
    have hf : Function.Injective f := by
      intro b c h
      cases b <;> cases c
      · rfl
      · exact (hne e he h).elim
      · exact (hne e he h.symm).elim
      · rfl
    have hm := average_colour_indicator f hf (id : Bool → Bool)
    norm_num [f,Bool.forall_bool,and_comm] at hm ⊢
    exact hm
  have hav : average score = E.card/4 := by
    change average (fun χ => score χ) = _
    simp_rw [hscore]
    rw [average_sum]
    calc
      _ = ∑ _e ∈ E, (1/4 : ℝ) := sum_congr rfl hedge
      _ = _ := by simp; ring
  obtain ⟨χ,hχ⟩ := exists_ge_average score
  refine ⟨χ,?_⟩
  rw [hav] at hχ
  have hh : (E.card : ℝ) ≤ 4*(E.filter (fun e => χ e.1 = false ∧ χ e.2 = true)).card := by
    change (E.card : ℝ)/4 ≤ _ at hχ
    linarith
  exact_mod_cast hh

variable [Fintype V] (G : SimpleGraph V)

/-- An interior coordinate is a physical interior vertex. -/
theorem inner_mem_interior {a : ℕ} (p : Path G (a+1)) (i : Fin a) :
    p (Path.inner a i) ∈ p.interior := by
  rw [Path.interior_eq_image]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

/-- Combining endpoints and every candidate's whole interior gives ONE
injective array. This explicitly excludes unequal-position collisions. -/
theorem packed_array_injective {a t : ℕ} (p : Fin t → Path G (a+1)) (x y : V)
    (hxy : x ≠ y) (he : ∀ i, (p i).first = x ∧ (p i).last = y)
    (hd : Pairwise (fun i k => Disjoint (p i).interior (p k).interior)) :
    Function.Injective (Sum.elim (fun b : Bool => if b then y else x)
      (fun ia : Fin t × Fin a => p ia.1 (Path.inner a ia.2))) := by
  have hx (i : Fin t) (k : Fin a) : p i (Path.inner a k) ≠ x := by
    simpa only [(he i).1] using ((Path.mem_interior _ _).mp (inner_mem_interior G (p i) k)).2.1
  have hy (i : Fin t) (k : Fin a) : p i (Path.inner a k) ≠ y := by
    simpa only [(he i).2] using ((Path.mem_interior _ _).mp (inner_mem_interior G (p i) k)).2.2
  rintro (b | ⟨i,k⟩) (c | ⟨l,m⟩) h
  all_goals dsimp only [Sum.elim] at h
  · cases b <;> cases c <;> simp_all
  · cases b
    · exact (hx l m h.symm).elim
    · exact (hy l m h.symm).elim
  · cases c <;> simp_all
  · have hil : i = l := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) (inner_mem_interior G (p i) k)
        (h.symm ▸ inner_mem_interior G (p l) m)
    subst l
    have hkm : k = m := by
      have hh := congrArg Fin.val ((p i).injective h)
      apply Fin.ext
      change k.val+1 = m.val+1 at hh
      omega
    subst m
    rfl

/-- Literal, injective path coordinates receive their own physical roles. -/
def roleGood {n : ℕ} (χ : V → Fin (n+1)) (p : Path G n) : Prop :=
  ∀ i, χ (p i) = i

/-- Conditional Chebyshev for one actual whole-interior path packing. -/
theorem packed_role_success {a L Q : ℕ} (hQ : 1 ≤ Q)
    (hL : 4*Q*(a+2)^a ≤ L) (p : Fin L → Path G (a+1)) (x y : V)
    (hxy : x ≠ y) (he : ∀ i, (p i).first = x ∧ (p i).last = y)
    (hd : Pairwise (fun i k => Disjoint (p i).interior (p k).interior)) :
    (1 : ℝ)/(2*(a+2)^2) ≤ average (fun χ : V → Fin (a+2) =>
      indicator (χ x = 0 ∧ χ y = Fin.last (a+1) ∧
        Q ≤ (univ.filter (fun i => roleGood G χ (p i))).card)) := by
  let root : Bool → V := fun b => if b then y else x
  let middle := fun (i : Fin L) (k : Fin a) => p i (Path.inner a k)
  let cr : Bool → Fin (a+2) := fun b => if b then Fin.last (a+1) else 0
  let cm : Fin a → Fin (a+2) := Path.inner a
  let e := fun χ : V → Fin (a+2) => ∀ b, χ (root b) = cr b
  let test := fun (i : Fin L) (χ : V → Fin (a+2)) => ∀ k, χ (middle i k) = cm k
  let b : ℝ := (a+2 : ℝ)⁻¹
  have hm := colouring_moments root middle (packed_array_injective G p x y hxy he hd) cr cm
  dsimp only at hm
  simp only [Fintype.card_fin,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat] at hm
  change average (fun χ => indicator (e χ)) = b^2 ∧
    (∀ i, average (fun χ => indicator (e χ)*indicator (test i χ)) = b^2*b^a) ∧
    (∀ i k, i ≠ k → average (fun χ => indicator (e χ)*
      (indicator (test i χ)*indicator (test k χ))) = b^2*(b^a)^2) at hm
  have hmean : 4*(Q:ℝ) ≤ (Fintype.card (Fin L) : ℝ)*b^a := by
    have hh : 4*(Q:ℝ)*(a+2:ℝ)^a ≤ L := by exact_mod_cast hL
    dsimp [b]
    rw [inv_pow,←div_eq_mul_inv]
    simpa only [Fintype.card_fin] using
      (le_div_iff₀ (pow_pos (by positivity : (0:ℝ) < a+2) _)).mpr hh
  have h := bernoulli_many_successes e test (b^2) (b^a) (Q:ℝ)
    (by positivity) (by dsimp [b]; positivity) (by exact_mod_cast hQ)
    hmean hm.1 hm.2.1 hm.2.2
  have hpred (χ : V → Fin (a+2)) :
      (e χ ∧ (Q:ℝ) ≤ ∑ i, indicator (test i χ)) ↔
        χ x = 0 ∧ χ y = Fin.last (a+1) ∧
          Q ≤ (univ.filter (fun i => roleGood G χ (p i))).card := by
    have heq : e χ ↔ χ x = 0 ∧ χ y = Fin.last (a+1) := by
      simp [e,root,cr,Bool.forall_bool,and_comm]
    have ht (heχ : e χ) (i : Fin L) : test i χ ↔ roleGood G χ (p i) := by
      constructor
      · intro ht k
        by_cases hk0 : k.val = 0
        · have hk : k = 0 := Fin.ext hk0
          subst k
          simpa only [Path.first,(he i).1] using ((heq.mp heχ).1)
        by_cases hk1 : k.val = a+1
        · have hk : k = Fin.last (a+1) := Fin.ext hk1
          subst k
          simpa only [Path.last,(he i).2] using ((heq.mp heχ).2)
        · let l : Fin a := ⟨k.val-1,by have := k.isLt; omega⟩
          have hl : Path.inner a l = k := by apply Fin.ext; dsimp [Path.inner,l]; omega
          simpa only [test,middle,cm,hl] using ht l
      · intro hr k
        exact hr (Path.inner a k)
    by_cases heχ : e χ
    · rw [heq] at heχ
      have hcount : (∑ i, indicator (test i χ)) =
          ((univ.filter (fun i => roleGood G χ (p i))).card : ℝ) := by
        simp_rw [ht (heq.mpr heχ)]
        simp [indicator]
      rw [heq,hcount]
      simp only [heχ.1,heχ.2,true_and,Nat.cast_le]
    · have hh : ¬ (χ x = 0 ∧ χ y = Fin.last (a+1)) := fun h => heχ (heq.mpr h)
      simp only [heχ,false_and]
      tauto
  simp_rw [hpred] at h
  convert h using 1
  dsimp [b]
  field_simp

/-- Linearity over pairs, without any cross-pair independence assertion. -/
theorem role_colouring_many_pairs {a L Q : ℕ} (hQ : 1 ≤ Q)
    (hL : 4*Q*(a+2)^a ≤ L) (E : Finset (V × V))
    (p : E → Fin L → Path G (a+1))
    (hne : ∀ e : E, e.val.1 ≠ e.val.2)
    (he : ∀ (e : E) i, (p e i).first = e.val.1 ∧ (p e i).last = e.val.2)
    (hd : ∀ e : E, Pairwise (fun i k => Disjoint (p e i).interior (p e k).interior)) :
    ∃ χ : V → Fin (a+2),
      E.card ≤ 2*(a+2)^2 *
        (univ.filter (fun e : E => χ e.val.1 = 0 ∧ χ e.val.2 = Fin.last (a+1) ∧
          Q ≤ (univ.filter (fun i => roleGood G χ (p e i))).card)).card := by
  let eligible (χ : V → Fin (a+2)) (e : E) :=
    χ e.val.1 = 0 ∧ χ e.val.2 = Fin.last (a+1) ∧
      Q ≤ (univ.filter (fun i => roleGood G χ (p e i))).card
  let score (χ : V → Fin (a+2)) : ℝ := ∑ e : E, indicator (eligible χ e)
  have hscore (χ) : score χ = ((univ.filter (eligible χ)).card : ℝ) := by
    simp only [score,indicator,sum_boole]
    congr 2
    ext e
    simp
  have hav : (E.card : ℝ)/(2*(a+2)^2) ≤ average score := by
    change _ ≤ average (fun χ => ∑ e : E, indicator (eligible χ e))
    rw [average_sum]
    calc
      _ = ∑ _e : E, (1 : ℝ)/(2*(a+2)^2) := by
        simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
        ring
      _ ≤ _ := sum_le_sum (fun e _ => packed_role_success G hQ hL (p e)
        e.val.1 e.val.2 (hne e) (he e) (hd e))
  obtain ⟨χ,hχ⟩ := exists_ge_average score
  refine ⟨χ,?_⟩
  have hh := hav.trans hχ
  rw [hscore] at hh
  have hh' := (div_le_iff₀ (by positivity : (0:ℝ) < 2*(a+2)^2)).mp hh
  have hn : E.card ≤ 2*(a+2)^2*(univ.filter (eligible χ)).card := by
    exact_mod_cast (by nlinarith only [hh'] : (E.card:ℝ) ≤
      2*(a+2)^2*(univ.filter (eligible χ)).card)
  exact hn

end Erdos571.SplitApex.Rich
