import Submission.DigitSplit

/-! # Lifting a family of colliding mirror pairs onto a single characteristic-zero line -/

namespace Erdos66.DigitMirror
open DigitSplit Finset

variable {r e : ℕ}
abbrev Vec (e : ℕ) := Fin e → ℤ

lemma box_sub_bound {B S : ℤ} (hB : 1 ≤ B) (hS : 0 < S) {x y : Vec e}
    (hx : ∀ i, 0 ≤ x i ∧ x i < B^r) (hy : ∀ i, 0 ≤ y i ∧ y i < B^r)
    (ht : tags B S r x = tags B S r y) : ∀ k, |x k - y k| ≤ (r:ℤ)*B^(r-1)*S := by
  intro k
  have hB' := zero_lt_one.trans_le hB
  have hxy := congrArg (fun v : Vec e => v k) (encodeVec_sub B (columns B r x) (columns B r y))
  rw [encode_columns hB' _ hx,encode_columns hB' _ hy] at hxy
  rw [←show encodeVec B (columns B r x - columns B r y) k = x k-y k from hxy]
  unfold encodeVec encode
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, B^(r-1)*S := sum_le_sum fun j _ => by
      rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hB)]
      exact mul_le_mul (pow_le_pow_right₀ hB (show (j:ℕ) ≤ r-1 by omega))
        (abs_sub_lt_of_tag_eq hS (congrFun (congrFun ht j) k)).le (abs_nonneg _) (pow_nonneg (by omega) _)
    _ = _ := by simp [mul_assoc]

lemma lift_midpoint {F : Type*} [Field F] (red : Vec e →+ F) (l : F → Vec e)
    (hred : ∀ a, red (l a) = a)
    (hmid : ∀ a b z, l a + l b = z+z → l (red z) = z) (h2 : (2:F) ≠ 0)
    {B S : ℤ} (hB : 0 < B) (off : Vec e) (hbox : ∀ a k, 0 ≤ (l a+off) k ∧ (l a+off) k < B^r)
    {a b a' b' : F} (hcent : a+b = a'+b')
    (h : tags B S r (l a+off) = tags B S r (l b+off))
    (h' : tags B S r (l a'+off) = tags B S r (l b'+off)) :
    columns B r (l a+off) + columns B r (l b+off) = columns B r (l a'+off) + columns B r (l b'+off) := by
  obtain ⟨z,hz⟩ := midpoint_exists_of_tags hB (hbox a) (hbox b) h
  obtain ⟨w,hw⟩ := midpoint_exists_of_tags hB (hbox a') (hbox b') h'
  have aux (t u : F) (v : Vec e) (hv : (l t+off)+(l u+off) = (2:ℤ)•v) :
      l t+l u = v-off+(v-off) := by
    rw [show (2:ℤ)•v = v+v by simp [two_smul]] at hv
    linear_combination (norm := abel) hv
  have h₁ := aux a b z hz
  have h₂ := aux a' b' w hw
  have h₃ := congrArg red h₁
  have h₄ := congrArg red h₂
  simp only [map_add, hred] at h₃ h₄
  have hr : red (z-off) = red (w-off) := mul_left_cancel₀ h2 (by
    simpa [two_mul] using h₃.symm.trans (hcent.trans h₄))
  have hz' := hmid a b _ h₁
  have hw' := hmid a' b' _ h₂
  rw [hr,hw'] at hz'
  have hzw : z = w := (sub_left_inj.mp hz').symm
  rw [hzw] at hz
  exact columns_midpoint hB (hbox a) (hbox b) (hbox a') (hbox b') h h' (hz.trans hw.symm)

lemma lift_matrix {F : Type*} [AddGroup F] (red : Vec e →+ F) {R : ℤ}
    (hker : ∀ z, red z = 0 → (∀ k, |z k| ≤ R) → z = 0)
    {B S C : ℤ} (hB : 1 ≤ B) (hS : 0 < S) (hC : 0 ≤ C) (hsize : 2*((e:ℤ)*C*S) < B)
    (hglob : 2*((e:ℤ)*C*((r:ℤ)*B^(r-1)*S)) ≤ R)
    {a b c d : Vec e}
    (ha : ∀ k, 0 ≤ a k ∧ a k < B^r) (hb : ∀ k, 0 ≤ b k ∧ b k < B^r)
    (hc : ∀ k, 0 ≤ c k ∧ c k < B^r) (hd : ∀ k, 0 ≤ d k ∧ d k < B^r)
    (h : tags B S r a = tags B S r b) (h' : tags B S r c = tags B S r d)
    (M N : Matrix (Fin e) (Fin e) ℤ) (hM : ∀ i j, |M i j| ≤ C) (hN : ∀ i j, |N i j| ≤ C)
    (he : red (M.mulVec (a-b)) = red (N.mulVec (c-d))) :
    ∀ j, M.mulVec (columns B r a j - columns B r b j) =
      N.mulVec (columns B r c j - columns B r d j) := by
  have hx := box_sub_bound hB hS ha hb h
  have hy := box_sub_bound hB hS hc hd h'
  have hBs : (0:ℤ) ≤ (r:ℤ)*B^(r-1)*S := by positivity
  apply columns_matrix (zero_lt_one.trans_le hB) hS hC hsize ha hb hc hd h h' M N hM hN
  apply sub_eq_zero.mp
  apply hker _ (by simp [he])
  intro i
  have hm := abs_mulVec_le hC hBs hM (v := a-b) hx i
  have hn := abs_mulVec_le hC hBs hN (v := c-d) hy i
  simpa only [Pi.sub_apply] using (abs_sub _ _).trans ((add_le_add hm hn).trans (by linarith))

section Count

variable {K F ι : Type*} [Field K] [CharZero K] [Field F]

def coords (B : ℤ) (r : ℕ) (l : F → Vec e) (ι₀ : Vec e →+ K) (off : Vec e) (x : F) : Fin r → K :=
  fun i => ι₀ (columns B r (l x+off) i)

theorem card_le_of_parallel_pairs {S : Finset ι} {α : ι → K} {x y : ι → Fin r → K}
    (hα : Set.InjOn α (S:Set ι)) (hα₀ : ∀ i ∈ S, α i ≠ 0) (hxy : ∀ i ∈ S, x i ≠ y i)
    (hsum : ∀ i ∈ S, ∀ j ∈ S, x i + y i = x j + y j)
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, ∀ a, α j * (x i a - y i a) = α i * (x j a - y j a))
    {P : (Fin r → K) → K} (hP : ∀ i ∈ S, P (x i) = P (y i)) {D : ℕ}
    (hmir : ∀ (m v : Fin r → K), v ≠ 0 → ∀ T : Finset K,
      (∀ a ∈ T, P (m + a • v) = P (m - a • v)) → T.card ≤ D) : S.card ≤ D := by
  classical
  rcases S.eq_empty_or_nonempty with hs|⟨b,hb⟩
  · simp [hs]
  let m := fun a => (x b a + y b a) / 2
  let v := fun a => (x b a - y b a) / (2 * α b)
  have ha := hα₀ b hb
  have hv : v ≠ 0 := fun hz => hxy b hb (funext fun a => by
    have hh := congrFun hz a
    change (x b a - y b a) / (2*α b) = 0 at hh
    exact sub_eq_zero.mp ((div_eq_zero_iff).mp hh |>.resolve_right (mul_ne_zero (by norm_num) ha)))
  have re (i : ι) (hi : i ∈ S) : x i = m+α i • v ∧ y i = m-α i • v := by
    have g (a : Fin r) := congrFun (hsum i hi b hb) a
    constructor <;> ext a
    · change x i a = (x b a + y b a)/2 + α i * ((x b a - y b a)/(2*α b))
      have e₁ : x i a + y i a = x b a + y b a := g a
      field_simp
      linear_combination α b * e₁ + hdiff i hi b hb a
    · change y i a = (x b a + y b a)/2 - α i * ((x b a - y b a)/(2*α b))
      have e₁ : x i a + y i a = x b a + y b a := g a
      field_simp
      linear_combination α b * e₁ - hdiff i hi b hb a
  rw [← card_image_of_injOn hα]
  apply hmir m v hv
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  simpa only [←(re i hi).1, ←(re i hi).2] using hP i hi

theorem digit_collision_bound {B S C R : ℤ} (hB : 1 ≤ B) (hS : 0 < S) (hC : 0 ≤ C)
    (hsize : 2*((e:ℤ)*C*S) < B) (hglob : 2*((e:ℤ)*C*((r:ℤ)*B^(r-1)*S)) ≤ R)
    (red : Vec e →+ F) (l : F → Vec e) (off : Vec e) (ι₀ : Vec e →+ K) (hinj : Function.Injective ι₀)
    (hred : ∀ a, red (l a) = a) (hmid : ∀ a b z, l a + l b = z+z → l (red z) = z)
    (h2 : (2:F) ≠ 0) (hbox : ∀ a k, 0 ≤ (l a+off) k ∧ (l a+off) k < B^r)
    (hker : ∀ z, red z = 0 → (∀ k, |z k| ≤ R) → z = 0)
    (I : Finset ι) (x y : ι → F) (α : ι → K) (M : ι → Matrix (Fin e) (Fin e) ℤ)
    (hM : ∀ i ∈ I, ∀ j k, |M i j k| ≤ C) (hmul : ∀ i ∈ I, ∀ z, ι₀ ((M i).mulVec z) = α i * ι₀ z)
    (hα : Set.InjOn α (I:Set ι)) (hα₀ : ∀ i ∈ I, α i ≠ 0) (hxy : ∀ i ∈ I, x i ≠ y i)
    (hc : ∀ i ∈ I, ∀ j ∈ I, x i+y i = x j+y j)
    (hr : ∀ i ∈ I, ∀ j ∈ I, red ((M j).mulVec (l (x i) - l (y i))) =
      red ((M i).mulVec (l (x j) - l (y j))))
    (hTag : ∀ i ∈ I, tags B S r (l (x i)+off) = tags B S r (l (y i)+off))
    {P : (Fin r → K) → K} (hP : ∀ i ∈ I, P (coords B r l ι₀ off (x i)) = P (coords B r l ι₀ off (y i)))
    {D : ℕ} (hmir : ∀ (m v : Fin r → K), v ≠ 0 → ∀ T : Finset K,
      (∀ a ∈ T, P (m+a•v) = P (m-a•v)) → T.card ≤ D) : I.card ≤ D := by
  have hB' := zero_lt_one.trans_le hB
  refine card_le_of_parallel_pairs (x := fun i => coords B r l ι₀ off (x i))
    (y := fun i => coords B r l ι₀ off (y i)) hα hα₀ ?_ ?_ ?_ hP hmir
  · intro i hi h
    have he : columns B r (l (x i)+off) = columns B r (l (y i)+off) := funext fun a => hinj (congrFun h a)
    have hd := congrArg (encodeVec B) he
    rw [encode_columns hB' _ (hbox _), encode_columns hB' _ (hbox _)] at hd
    exact hxy i hi (by simpa only [hred] using congrArg red (add_right_cancel hd))
  · intro i hi j hj
    have hs := lift_midpoint red l hred hmid h2 hB' off hbox (hc i hi j hj) (hTag i hi) (hTag j hj)
    ext k
    simpa only [Pi.add_apply, map_add,coords] using congrArg ι₀ (congrFun hs k)
  · intro i hi j hj a
    have hv := lift_matrix red hker hB hS hC hsize hglob (hbox (x i)) (hbox (y i)) (hbox (x j))
      (hbox (y j)) (hTag i hi) (hTag j hj) (M j) (M i) (hM j hj) (hM i hi) (by
        simpa only [add_sub_add_right_eq_sub] using hr i hi j hj) a
    simpa only [hmul i hi, hmul j hj, map_sub, coords] using congrArg ι₀ hv

end Count

lemma choose_parameters (r e A C : ℕ) (hr : r ≠ 0) (hA : 0 < A) :
    ∃ T U : ℕ, 0 < T ∧ ∀ R : ℕ, T^r ≤ R → ∃ B S : ℕ,
      0 < S ∧ B = T*S ∧ A*R < B^r ∧ B^r ≤ U*R ∧
      2*(e*C*S) < B ∧ 2*(e*C*(r*B^(r-1)*S)) ≤ R := by
  let U := 2^r * A
  let T := 2*e*C*(r*U+1)+1
  have hT : 0 < T := Nat.succ_pos _
  refine ⟨T,U,hT,fun R hR => ?_⟩
  let Q := Nat.nthRoot r (A*R)
  have hQR : Q^r ≤ A*R := Nat.pow_nthRoot_le_iff.mpr (Or.inl hr)
  have hR' : R ≤ A*R := Nat.le_mul_of_pos_left R hA
  have hTQ : T ≤ Q := (Nat.le_nthRoot_iff hr).mpr (hR.trans hR')
  let S := Q / T + 1
  let B := T * S
  have hS : 0 < S := Nat.succ_pos _
  have hQB : Q < B := by
    dsimp [B,S]; rw [Nat.mul_add_one]; have := Nat.mod_add_div Q T; have := Nat.mod_lt Q hT; omega
  have hBQ : B ≤ 2*Q := by
    dsimp [B,S]; rw [Nat.mul_add_one]; have := Nat.mod_add_div Q T; omega
  have hBR : B^r ≤ U*R := by
    calc
      B^r ≤ (2*Q)^r := Nat.pow_le_pow_left hBQ _
      _ = 2^r*Q^r := mul_pow ..
      _ ≤ 2^r*(A*R) := Nat.mul_le_mul_left _ hQR
      _ = _ := by dsimp [U]; ring
  have hT₁ : 2*e*C < T := by
    dsimp [T]; have hz := Nat.zero_le (2*e*C*(r*U)); nlinarith
  have hT₂ : (2*e*C*r)*U ≤ T := by dsimp [T]; nlinarith
  refine ⟨B,S,hS,rfl, (Nat.nthRoot_lt_iff hr).mp hQB,hBR,?_,?_⟩
  · simpa [B,mul_assoc] using Nat.mul_lt_mul_of_pos_right hT₁ hS
  · exact Nat.le_of_mul_le_mul_left (by
      calc
        T * (2*(e*C*(r*B^(r-1)*S))) = (2*e*C*r)*(B^(r-1)*B) := by dsimp [B]; ring
        _ = (2*e*C*r)*B^r := by rw [Nat.pow_pred_mul (Nat.pos_of_ne_zero hr)]
        _ ≤ (2*e*C*r)*(U*R) := Nat.mul_le_mul_left _ hBR
        _ ≤ T*R := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hT₂) hT

end Erdos66.DigitMirror
