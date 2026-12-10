import FormalConjecturesUtil

/-! # Complete modular bilinear estimates on boxes, at arbitrary conductor

These bounds admit arbitrary separate masks and translations of the two index intervals. -/

namespace Modular2
noncomputable section
open Finset
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

/-- Character rows for the complete additive pairing. -/
def transform (v : ZMod m → ℂ) (x : ZMod m) : ℂ :=
  ∑ y, v y * ZMod.stdAddChar (x * y)

private lemma char_neg (u : ZMod m) :
    ZMod.stdAddChar (-u) = conj (ZMod.stdAddChar u) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (show ‖ZMod.stdAddChar u‖ = 1 from Circle.norm_coe _)]

private lemma char_dot (u v : ZMod m) :
    ∑ x : ZMod m, ZMod.stdAddChar (x * u) * conj (ZMod.stdAddChar (x * v)) =
      if u = v then (m : ℂ) else 0 := by
  simpa only [← char_neg, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub,
    sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift (u-v) (ZMod.isPrimitive_stdAddChar m)

/-- Parseval for the complete additive matrix (`√m` times a unitary matrix). -/
lemma transform_energy (v : ZMod m → ℂ) :
    ∑ x, ‖transform v x‖^2 = (m : ℝ) * ∑ y, ‖v y‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj', transform, map_sum, map_mul, sum_mul_sum,
    mul_mul_mul_comm (v _) (ZMod.stdAddChar _) (conj (v _)) _]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_sum, char_dot]
  simp [mul_comm]

/-- Sum a finite weight separately over the fibers of a residue map. -/
def folded {ι : Type*} (s : Finset ι) (f : ι → ZMod m) (w : ι → ℂ) (x : ZMod m) : ℂ :=
  ∑ i ∈ s with f i = x, w i

lemma folded_pairing {ι : Type*} (s : Finset ι) (f : ι → ZMod m) (w : ι → ℂ)
    (v : ZMod m → ℂ) :
    (∑ i ∈ s, w i * v (f i)) = ∑ x, folded s f w x * v x := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod m)))
    (g := f) (fun _ _ ↦ mem_univ _) (fun i ↦ w i * v (f i))]
  apply sum_congr rfl; intro x _
  rw [folded, sum_mul]
  exact sum_congr rfl fun _ hi ↦ by rw [(mem_filter.mp hi).2]

lemma folded_energy_le {ι : Type*} (s : Finset ι) (f : ι → ZMod m) (w : ι → ℂ)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) {K : ℝ}
    (hK : ∀ x, ((s.filter (fun i ↦ f i = x)).card : ℝ) ≤ K) :
    ∑ x, ‖folded s f w x‖^2 ≤ K * s.card := by
  classical
  have hs (x : ZMod m) : ‖folded s f w x‖ ≤ (s.filter (fun i ↦ f i = x)).card := by
    simpa [folded] using norm_sum_le_of_le (s.filter fun i ↦ f i = x)
      (fun i hi ↦ hw i (mem_filter.mp hi).1)
  calc
    _ ≤ ∑ x, K * ((s.filter fun i ↦ f i = x).card : ℝ) :=
      sum_le_sum fun x _ ↦ by
        have h0 : 0 ≤ K := (norm_nonneg _).trans ((hs x).trans (hK x))
        simpa [sq] using mul_le_mul ((hs x).trans (hK x)) (hs x) (norm_nonneg _) h0
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simpa using sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod m)))
        (g := f) (fun i (_ : i ∈ s) ↦ mem_univ _) (fun _ ↦ (1:ℝ))

lemma bilinear_fiber_bound_sq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ZMod m) (g : κ → ZMod m) (u : ι → ℂ) (v : κ → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ j ∈ t, ‖v j‖ ≤ 1)
    (K J : ℝ) (hK : ∀ x, ((s.filter (fun i ↦ f i = x)).card : ℝ) ≤ K)
    (hJ : ∀ y, ((t.filter (fun j ↦ g j = y)).card : ℝ) ≤ J) :
    ‖∑ i ∈ s, ∑ j ∈ t, u i * v j * ZMod.stdAddChar (f i * g j)‖^2 ≤
      (K * s.card) * ((m : ℝ) * (J * t.card)) := by
  classical
  have h0 : (∑ i ∈ s, ∑ j ∈ t, u i * v j * ZMod.stdAddChar (f i * g j)) =
      ∑ x, folded s f u x * transform (folded t g v) x := by
    have h1 (x : ZMod m) : (∑ j ∈ t, v j * ZMod.stdAddChar (x * g j)) =
        transform (folded t g v) x := folded_pairing t g v (fun y ↦ ZMod.stdAddChar (x*y))
    simp_rw [mul_assoc, ← mul_sum, h1]
    exact folded_pairing _ _ _ _
  rw [h0]
  have hN := norm_sum_le_of_le (univ : Finset (ZMod m)) (fun x _ ↦
    (norm_mul (folded s f u x) (transform (folded t g v) x)).le)
  calc
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hN 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod m))
      (fun x ↦ ‖folded s f u x‖) (fun x ↦ ‖transform (folded t g v) x‖)
    _ ≤ _ := by
      rw [transform_energy]
      have e1 := folded_energy_le _ _ _ hu hK
      have e2 := folded_energy_le _ _ _ hv hJ
      exact mul_le_mul e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg m))
        (by positivity) ((sum_nonneg fun _ _ ↦ sq_nonneg _).trans e1)

omit [NeZero m] in
lemma card_fiber_le {A N : ℕ} {s : Finset ℕ} (hs : s ⊆ Ico A (A+N))
    (f : ℕ → ZMod m)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → (i : ZMod m) = (j : ZMod m)) (x : ZMod m) :
    (s.filter (fun i ↦ f i = x)).card ≤ N / m + 1 := by
  classical
  let h := fun i : ℕ ↦ (i-A)/m
  have hmap : Set.MapsTo h (s.filter (fun i ↦ f i = x)) (range (N/m+1)) := by
    intro i hi; have hi' := mem_Ico.mp (hs (mem_filter.mp hi).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hinj : Set.InjOn h (s.filter (fun i ↦ f i = x)) := by
    intro i hi j hj he
    obtain ⟨his,hix⟩:= mem_filter.mp hi; obtain ⟨hjs,hjx⟩:=mem_filter.mp hj
    have hi' := (mem_Ico.mp (hs his)).1; have hj' := (mem_Ico.mp (hs hjs)).1
    have hmod : (i-A:ℕ) % m = (j-A:ℕ) % m := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_sub hi', Nat.cast_sub hj', hf i his j hjs (hix.trans hjx.symm)]
    change (i-A)/m = (j-A)/m at he
    have ha:=Nat.div_add_mod (i-A) m; have hb:=Nat.div_add_mod (j-A) m
    rw [he,hmod] at ha
    omega
  simpa using card_le_card_of_injOn h hmap hinj

omit [NeZero m] in
private lemma eq_of_inv_eq {x y : ZMod m} (hx : IsUnit x) (hy : IsUnit y)
    (h : x⁻¹=y⁻¹) : x=y := by
  rcases hx with ⟨u,rfl⟩; rcases hy with ⟨v,rfl⟩
  rw [ZMod.inv_coe_unit,ZMod.inv_coe_unit] at h
  exact congrArg Units.val (inv_inj.mp (Units.val_injective h))

/-- Arbitrary separate coefficient masks on translated intervals. The bounds are uniform
in the unit numerator `b`, at every positive integer modulus `m` (including `m=1`). -/
theorem reciprocal_box_sq {A P B Q : ℕ} (s t : Finset ℕ) (hs : s ⊆ Ico A (A+P))
    (ht : t ⊆ Ico B (B+Q)) (b : ZMod m) (hb : IsUnit b) (u v : ℕ → ℂ)
    (hsi : ∀ i ∈ s, IsUnit (i : ZMod m)) (hti : ∀ j ∈ t, IsUnit (j : ZMod m))
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ j ∈ t, ‖v j‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ t, u i * v j * ZMod.stdAddChar (b * (i : ZMod m)⁻¹ * (j : ZMod m)⁻¹)‖^2 ≤
      ((1+(P:ℝ)/m)*P) * ((m:ℝ) * ((1+(Q:ℝ)/m)*Q)) := by
  classical
  apply le_trans (bilinear_fiber_bound_sq s t (fun i ↦ b * (i : ZMod m)⁻¹)
    (fun j ↦ (j : ZMod m)⁻¹) _ _ hu hv (1+(P:ℝ)/m) (1+(Q:ℝ)/m) ?_ ?_)
  · have h1 : s.card ≤ P := (card_le_card hs).trans (by simp)
    have h2 : t.card ≤ Q := (card_le_card ht).trans (by simp)
    gcongr
  · intro x
    have hh := card_fiber_le hs (fun i ↦ b*(i : ZMod m)⁻¹)
      (fun i hi j hj hij ↦ eq_of_inv_eq (hsi i hi) (hsi j hj) (hb.mul_left_cancel hij)) x
    exact le_trans (Nat.cast_le.mpr hh) (by push_cast; linarith [Nat.cast_div_le (α:=ℝ) (m:=P) (n:=m)])
  · intro x
    have hh := card_fiber_le ht (fun j ↦ (j : ZMod m)⁻¹)
      (fun i hi j hj hij ↦ eq_of_inv_eq (hti i hi) (hti j hj) hij) x
    exact le_trans (Nat.cast_le.mpr hh) (by push_cast; linarith [Nat.cast_div_le (α:=ℝ) (m:=Q) (n:=m)])

/-- Normalized square-root form, with constant one. Suppressing either variable by a
coefficient mask or taking any subset of its interval does not alter the normalization. -/
theorem reciprocal_box {A P B Q : ℕ} (hP : 0<P) (hQ : 0<Q) (s t : Finset ℕ)
    (hs : s ⊆ Ico A (A+P)) (ht : t ⊆ Ico B (B+Q)) (b : ZMod m) (hb : IsUnit b)
    (u v : ℕ → ℂ) (hsi : ∀ i ∈ s, IsUnit (i : ZMod m))
    (hti : ∀ j ∈ t, IsUnit (j : ZMod m)) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    (hv : ∀ j ∈ t, ‖v j‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ t, u i * v j * ZMod.stdAddChar (b * (i : ZMod m)⁻¹ * (j : ZMod m)⁻¹)‖ /
        ((P:ℝ)*Q) ≤ Real.sqrt ((m:ℝ)/(P*Q) + 1/P + 1/Q + 1/m) := by
  have h := reciprocal_box_sq s t hs ht b hb u v hsi hti hu hv
  have pP : (0:ℝ) < P := by exact_mod_cast hP
  have pQ : (0:ℝ) < Q := by exact_mod_cast hQ
  have pm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).2
  refine h.trans_eq ?_
  field_simp
  ring

end
end Modular2
