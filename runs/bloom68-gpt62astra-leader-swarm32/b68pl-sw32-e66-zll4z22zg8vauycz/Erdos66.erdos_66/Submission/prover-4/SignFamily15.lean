import FormalConjecturesUtil

/-!
# Discrepancy for simultaneous matchings

Inductively appending a row of quadratic signs, every affected product of signs contains
a fresh independent sign at each vertex. On a sum-antidiagonal with unequal endpoints,
the new pair products on unordered edges have independent signs. This file uses elementary
finite exponential averaging (a flip at one endpoint) rather than probability theory.
-/
namespace Erdos66.SignFamily
open Finset Real
noncomputable section
variable {V : Type*}

/-- Rademacher convention for Walsh signs. -/
def rsign (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma rsign_not (b : Bool) : rsign (!b) = -rsign b := by cases b <;> simp [rsign]

lemma rsign_eq (b : Bool) : rsign b = -1 ∨ rsign b = 1 := by cases b <;> simp [rsign]

/-- Every first endpoint can be flipped without changing any other edge. -/
def Matching (E : Finset (V × V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2

lemma Matching.mono {A B : Finset (V × V)} (h : Matching B) (hAB : A ⊆ B) : Matching A :=
  ⟨fun e he ↦ h.1 e (hAB he), fun e he f hf hef ↦ h.2 e (hAB he) f (hAB hf) hef⟩

private def flip [DecidableEq V] (z : V) : Equiv.Perm (V → Bool) where
  toFun v i := if i = z then !v i else v i
  invFun v i := if i = z then !v i else v i
  left_inv v := by ext i; by_cases h : i = z <;> simp [h]
  right_inv v := by ext i; by_cases h : i = z <;> simp [h]

/-- The signed weighted discrepancy of the matching. -/
def disc (E : Finset (V × V)) (w : V × V → ℤ) (v : V → Bool) : ℤ :=
  ∑ e ∈ E, w e * rsign (v e.1) * rsign (v e.2)

private lemma real_edge_eq_pn (w : V × V → ℤ) (v : V → Bool) (e : V × V)
    (hw : w e = -1 ∨ w e = 1) :
    ((w e * rsign (v e.1) * rsign (v e.2) : ℤ) : ℝ) = 1 ∨
    ((w e * rsign (v e.1) * rsign (v e.2) : ℤ) : ℝ) = -1 := by
  rcases hw with hw | hw <;> rcases rsign_eq (v e.1) with h₁ | h₁ <;>
    rcases rsign_eq (v e.2) with h₂ | h₂ <;> norm_num [hw, h₁, h₂]

/-- The finite moment generating function of a matched sign sum, exactly. -/
lemma sum_exp_matching [Fintype V] [DecidableEq V] (E : Finset (V × V)) (w : V × V → ℤ) (t : ℝ)
    (hE : Matching E) (hw : ∀ e ∈ E, w e = -1 ∨ w e = 1) :
    ∑ v : V → Bool, Real.exp (t * (disc E w v : ℝ)) =
      (Fintype.card (V → Bool) : ℝ) * Real.cosh t ^ E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [disc]
  | @insert e A he ih =>
    have hA : Matching A := hE.mono (Finset.subset_insert e A)
    have hwA : ∀ a ∈ A, w a = -1 ∨ w a = 1 := fun a ha ↦ hw a (mem_insert_of_mem ha)
    let Φ := flip e.1
    let X (v : V → Bool) : ℝ := (w e * rsign (v e.1) * rsign (v e.2) : ℤ)
    let S (v : V → Bool) : ℝ := Real.exp (t * (disc A w v : ℝ))
    let T (v : V → Bool) : ℝ := Real.exp (t * (disc (insert e A) w v : ℝ))
    have h12 : e.1 ≠ e.2 := hE.1 _ (mem_insert_self _ _)
    have hΦ₁ (v : V → Bool) : X (Φ v) = -X v := by
      simp [X, Φ, flip, Ne.symm h12]
    have hΦ₂ (v : V → Bool) : S (Φ v) = S v := by
      have h : disc A w (Φ v) = disc A w v := by
        apply sum_congr rfl
        intro f hf
        have hh := hE.2 e (mem_insert_self _ _) f (mem_insert_of_mem hf) (fun h ↦ he (h ▸ hf))
        simp [Φ, flip, Ne.symm hh.1, Ne.symm hh.2]
      dsimp only [S]; rw [h]
    have hT (v : V → Bool) : T v = Real.exp (t * X v) * S v := by
      simp [T, X, S, disc, Finset.sum_insert he, mul_add, Real.exp_add]
    have hTsum (v : V → Bool) : T v + T (Φ v) = (2 * Real.cosh t) * S v := by
      rw [hT v, hT (Φ v), hΦ₁, hΦ₂, ← add_mul, Real.cosh_eq]
      rcases real_edge_eq_pn w v e (hw _ (mem_insert_self _ _)) with hv | hv
      · change X v = 1 at hv; rw [hv]; simp only [mul_one, mul_neg_one]; ring
      · change X v = -1 at hv; rw [hv]; simp only [mul_one, mul_neg_one, neg_neg]; ring
    have hfin := congrArg (fun f : (V → Bool) → ℝ ↦ ∑ v, f v) (funext hTsum)
    change (∑ v, (T v + T (Φ v))) = ∑ v, (2 * Real.cosh t) * S v at hfin
    rw [sum_add_distrib, Equiv.sum_comp Φ T, ← mul_sum] at hfin
    change (∑ v, T v) = _
    have ihh := ih hA hwA
    change ∑ v, S v = _ at ihh
    rw [ihh] at hfin
    rw [Finset.card_insert_of_notMem he, pow_succ]; linarith


lemma Matching.card_le [Fintype V] {E : Finset (V × V)} (h : Matching E) :
    E.card ≤ Fintype.card V := by
  rw [← card_univ (α := V)]
  apply card_le_card_of_injOn Prod.fst (by simp)
  intro x hx y hy hxy
  by_contra H
  exact (h.2 _ hx _ hy H).1 hxy

/-- Simultaneously balance any finite family of signed matching sums by one row
of signs. Existing coordinate signs are arbitrary, provided they are ±1. -/
theorem exists_signing [Fintype V] [DecidableEq V] {T : Type*} [Fintype T]
    (E : T → Finset (V × V)) (w : T → V × V → ℤ)
    (hE : ∀ i, Matching (E i)) (hw : ∀ i e, e ∈ E i → w i e = -1 ∨ w i e = 1)
    (t : ℝ) (ht : 0 < t) :
    ∃ v : V → Bool, ∀ i,
      |(disc (E i) (w i) v : ℝ)| ≤ Real.log (2 * (Fintype.card T : ℝ)) / t +
        Fintype.card V * t / 2 := by
  classical
  let Z (i : T) (v : V → Bool) : ℝ := disc (E i) (w i) v
  let C : ℝ := Real.exp ((Fintype.card V : ℝ) * (t ^ 2 / 2))
  let pot (i : T) (v : V → Bool) : ℝ := Real.exp (t * Z i v) + Real.exp (-t * Z i v)
  have hpot (i : T) : ∑ v, pot i v ≤ (Fintype.card (V → Bool) : ℝ) * (2 * C) := by
    have H : (Real.cosh t) ^ (E i).card ≤ C := calc
      _ ≤ Real.exp (t^2/2) ^ (E i).card := pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
      _ = Real.exp ((E i).card * (t^2/2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ C := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (by exact_mod_cast (hE i).card_le) (by positivity)
    dsimp only [pot, Z]
    rw [sum_add_distrib, sum_exp_matching _ _ _ (hE i) (hw i),
      sum_exp_matching _ _ _ (hE i) (hw i), Real.cosh_neg]
    have := mul_le_mul_of_nonneg_left H (show 0 ≤ (Fintype.card (V → Bool) : ℝ) by positivity)
    linarith
  have HH : (∑ v : V → Bool, ∑ i, pot i v) ≤ ∑ _v : V → Bool, 2 * (Fintype.card T : ℝ) * C := calc
    _ = ∑ i, ∑ v, pot i v := sum_comm
    _ ≤ ∑ _i : T, (Fintype.card (V → Bool) : ℝ) * (2 * C) := sum_le_sum fun i _ ↦ hpot i
    _ = _ := by simp; ring
  obtain ⟨v, _, Hv⟩ := exists_le_of_sum_le univ_nonempty HH
  refine ⟨v, ?_⟩
  intro i
  have hT : 0 < (Fintype.card T : ℝ) := by
    have : Nonempty T := ⟨i⟩
    exact_mod_cast (Fintype.card_pos (α := T))
  have hle : pot i v ≤ 2 * (Fintype.card T : ℝ) * C :=
    (single_le_sum (s := univ) (f := fun j ↦ pot j v) (fun j _ ↦ by dsimp [pot]; positivity) (mem_univ i)).trans Hv
  have hsign : Real.exp (t * |Z i v|) ≤ pot i v := by
    dsimp [pot]
    rcases le_total 0 (Z i v) with h | h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hpos : 0 < 2 * (Fintype.card T : ℝ) := by positivity
  have hlog := Real.log_le_log (Real.exp_pos _) (hsign.trans hle)
  rw [Real.log_exp, Real.log_mul hpos.ne' (Real.exp_pos _).ne', show log C = _ from Real.log_exp _] at hlog
  change |Z i v| ≤ _
  calc
    _ ≤ (Real.log (2 * (Fintype.card T : ℝ)) + (Fintype.card V : ℝ) * (t^2/2)) / t :=
      (le_div_iff₀ ht).mpr <| by simpa [mul_comm t] using hlog
    _ = _ := by field_simp

/-- Product of signs of the old coordinates at one slope. -/
def rowprod {D : Type*} {k : ℕ} (w : D → Fin k → Bool) (S : Finset D) (i : Fin k) : ℤ :=
  ∏ d ∈ S, rsign (w d i)

@[simp] lemma abs_rowprod {D : Type*} {k : ℕ} (w : D → Fin k → Bool) (S : Finset D) (i : Fin k) :
    |rowprod w S i| = 1 := by
  have H (d : D) : |rsign (w d i)| = 1 := by rcases rsign_eq (w d i) with h | h <;> simp [h]
  simp [rowprod, Finset.abs_prod, H]

/-- Oriented pairs `i+j=s`, with the first slope restricted to `[lo,hi)`. -/
def layer {k : ℕ} (s lo hi : ℕ) : Finset (Fin k × Fin k) :=
  univ.filter (fun e ↦ (e.1 : ℕ) + e.2 = s ∧ lo ≤ e.1 ∧ (e.1 : ℕ) < hi)

/-- The left or the right open half of a layer (midpoint omitted). -/
def half {k : ℕ} (s lo hi : ℕ) (b : Bool) : Finset (Fin k × Fin k) :=
  (layer s lo hi).filter (fun e ↦ if b then e.1 < e.2 else e.2 < e.1)

lemma half_matching {k : ℕ} (s lo hi : ℕ) (b : Bool) : Matching (half (k:=k) s lo hi b) := by
  cases b <;> constructor
  all_goals simp only [half, layer, mem_filter, mem_univ, true_and, Bool.false_eq_true, if_false, if_true]
  all_goals rintro ⟨a,b⟩ ⟨⟨hs, _, _⟩, hab⟩
  all_goals dsimp only [Prod.fst, Prod.snd] at *
  all_goals try exact ne_of_lt hab
  all_goals try exact ne_of_gt hab
  all_goals rintro ⟨c,d⟩ ⟨⟨ht, _, _⟩, hcd⟩ hne
  all_goals dsimp only [Prod.fst, Prod.snd] at *
  all_goals constructor
  all_goals intro he; subst_vars
  all_goals first | omega | (apply hne; congr 1; apply Fin.ext; omega)

private lemma sum_layer_split {R : Type*} [AddCommMonoid R] {k : ℕ} (s lo hi : ℕ)
    (f : Fin k × Fin k → R) :
    (∑ e ∈ layer s lo hi, f e) = ∑ e ∈ half s lo hi true, f e +
      ∑ e ∈ half s lo hi false, f e + ∑ e ∈ (layer s lo hi).filter (fun e ↦ e.1 = e.2), f e := by
  classical
  simp only [half, Bool.false_eq_true, if_false, if_true, sum_filter]
  simp only [← sum_add_distrib]
  apply sum_congr rfl; rintro ⟨a,b⟩ _
  rcases lt_trichotomy a b with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_gt h]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_gt h]

private lemma layer_diag_card {k : ℕ} (s lo hi : ℕ) :
    ((layer (k:=k) s lo hi).filter (fun e ↦ e.1 = e.2)).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc
  simp only [layer, mem_filter, mem_univ, true_and] at ha hc
  rcases ha with ⟨⟨he,_,_⟩,rfl⟩; rcases hc with ⟨⟨he',_,_⟩,rfl⟩
  have : a = c := Fin.ext (by omega); subst c; rfl

/-- One additional field of Legendre signs can be prescribed so that every product
containing its sign row is balanced for every antidiagonal sum and interval cut.
In particular multiplying any subset of previous rows costs only `card D` in the logarithm.
Rows indexed by `D` are completely arbitrary. -/
theorem exists_row_layers {D : Type*} [Fintype D] (k : ℕ) (old : D → Fin k → Bool)
    (t : ℝ) (ht : 0 < t) :
    ∃ v : Fin k → Bool, ∀ (A : Finset D) (s lo hi : ℕ), s < 2*k+1 → lo ≤ k → hi ≤ k →
      |(disc (layer s lo hi) (fun e ↦ rowprod old A e.1 * rowprod old A e.2) v : ℝ)| ≤
        2 * (Real.log (4 * 2^(Fintype.card D) * (2*(k:ℝ)+1) * (k+1)^2) / t + k*t/2) + 1 := by
  classical
  let Test := Finset D × Fin (2*k+1) × Fin (k+1) × Fin (k+1) × Bool
  let E (i : Test) := half (k:=k) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  let w (i : Test) (e : Fin k × Fin k) := rowprod old i.1 e.1 * rowprod old i.1 e.2
  have hw i e (_ : e ∈ E i) : w i e = -1 ∨ w i e = 1 := by
    have hh : |w i e| = 1 := by simp [w, abs_mul]
    rcases le_total (w i e) 0 with h | h
    · left; rwa [abs_of_nonpos h, neg_eq_iff_eq_neg] at hh
    · right; rwa [abs_of_nonneg h] at hh
  obtain ⟨v,hv⟩ := exists_signing E w (fun i ↦ half_matching ..) hw t ht
  refine ⟨v,?_⟩
  intro A s lo hi hs hlo hhi
  let f (e : Fin k × Fin k) : ℤ := rowprod old A e.1 * rowprod old A e.2 *
      rsign (v e.1) * rsign (v e.2)
  have H (b : Bool) := hv (A, ⟨s, hs⟩, ⟨lo, by omega⟩, ⟨hi,by omega⟩, b)
  have hc : 2 * (Fintype.card Test : ℝ) = 4 * 2^(Fintype.card D) * (2*(k:ℝ)+1) * (k+1)^2 := by
    simp [Test, Fintype.card_finset]; ring
  dsimp only [disc, E, w] at H
  rw [show (Fintype.card (Fin k) : ℝ) = k by simp] at H
  simp_rw [hc] at H
  change ∀ b, _ ≤ _ at H
  have hd : |(∑ e ∈ (layer (k:=k) s lo hi).filter (fun e ↦ e.1 = e.2), (f e : ℝ))| ≤ 1 := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hsg (x : Fin k) : |rsign (v x)| = 1 := by rcases rsign_eq (v x) with h | h <;> simp [h]
    simp only [← Int.cast_abs, f, abs_mul, abs_rowprod, hsg, mul_one, Int.cast_one, sum_const,
      nsmul_eq_mul, mul_one]
    exact_mod_cast layer_diag_card (k:=k) s lo hi
  have h1 := H true
  have h2 := H false
  change |((∑ e ∈ half (k:=k) s lo hi true, f e : ℤ) : ℝ)| ≤ _ at h1
  change |((∑ e ∈ half (k:=k) s lo hi false, f e : ℤ) : ℝ)| ≤ _ at h2
  push_cast only [Int.cast_sum] at h1 h2
  change |((∑ e ∈ layer s lo hi, f e : ℤ) : ℝ)| ≤ _
  push_cast only [Int.cast_sum]
  rw [sum_layer_split]
  grw [abs_add_le, abs_add_le, h1, h2, hd]; linarith

end
end Erdos66.SignFamily
