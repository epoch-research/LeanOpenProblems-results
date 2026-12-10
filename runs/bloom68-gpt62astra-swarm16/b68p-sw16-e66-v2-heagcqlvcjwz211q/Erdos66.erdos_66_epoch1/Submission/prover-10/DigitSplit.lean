import FormalConjecturesUtil

/-! # Base digit rigidity for the mirror color -/

namespace Erdos66.DigitSplit

def digit (B x : ℤ) (i : ℕ) : ℤ := x / B ^ i % B

def encode {r : ℕ} (B : ℤ) (v : Fin r → ℤ) : ℤ := ∑ i : Fin r, B ^ (i:ℕ) * v i

lemma digit_mem {B : ℤ} (hB : 0 < B) (x : ℤ) (i : ℕ) :
    0 ≤ digit B x i ∧ digit B x i < B :=
  ⟨Int.emod_nonneg _ hB.ne', Int.emod_lt_of_pos _ hB⟩

lemma encode_succ {r : ℕ} (B : ℤ) (v : Fin (r+1) → ℤ) :
    encode B v = v 0 + B * encode B (fun i => v i.succ) := by
  simp only [encode, Fin.sum_univ_succ (n := r), Fin.val_zero, pow_zero, one_mul,
    Fin.val_succ, pow_succ', Finset.mul_sum, mul_assoc]

lemma digit_succ {B : ℤ} (hB : 0 < B) (x : ℤ) (i : ℕ) :
    digit B x (i+1) = digit B (x/B) i := by
  simp [digit, Int.ediv_ediv, pow_succ', hB.not_gt]

lemma encode_digits {B x : ℤ} (hB : 0 < B) (hx : 0 ≤ x) (r : ℕ) (hxr : x < B^r) :
    encode B (fun i : Fin r => digit B x i) = x := by
  induction r generalizing x with
  | zero => simp only [pow_zero] at hxr; simp [encode]; omega
  | succ r ih =>
    rw [encode_succ]
    simp only [Fin.val_zero, Fin.val_succ, digit_succ hB]
    rw [ih (Int.ediv_nonneg hx hB.le) (Int.ediv_lt_of_lt_mul hB (by simpa [pow_succ] using hxr))]
    simpa [digit] using Int.emod_add_mul_ediv x B

lemma zero_of_encode_eq_zero {r : ℕ} {B : ℤ} (hB : 0 < B) (v : Fin r → ℤ)
    (hv : ∀ i, |v i| < B) (he : encode B v = 0) : ∀ i, v i = 0 := by
  induction r with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    rw [encode_succ] at he
    have h0 : v 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-encode B (fun i => v i.succ), by
      rw [mul_neg]; linarith⟩ (hv 0)
    rw [h0, zero_add] at he
    exact Fin.cases h0 (ih (fun i => v i.succ) (fun i => hv i.succ)
      ((mul_eq_zero.mp he).resolve_left hB.ne'))

lemma encode_sub {r : ℕ} (B : ℤ) (v w : Fin r → ℤ) :
    encode B (v-w) = encode B v - encode B w := by simp [encode, mul_sub, Finset.sum_sub_distrib]

lemma encode_add {r : ℕ} (B : ℤ) (v w : Fin r → ℤ) :
    encode B (v+w) = encode B v + encode B w := by simp [encode, mul_add, Finset.sum_add_distrib]

lemma encode_mul {r : ℕ} (B a : ℤ) (v : Fin r → ℤ) :
    encode B (fun i => a * v i) = a * encode B v := by
  simp only [encode, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma encode_inj_on_digits {r : ℕ} {B : ℤ} (hB : 0 < B) {v w : Fin r → ℤ}
    (hv : ∀ i, 0 ≤ v i ∧ v i < B) (hw : ∀ i, 0 ≤ w i ∧ w i < B)
    (h : encode B v = encode B w) : v = w := by
  have hd := zero_of_encode_eq_zero hB (v-w) (fun i => by
    rw [Pi.sub_apply, abs_lt]; have := hv i; have := hw i; omega)
    (by rw [encode_sub, h, sub_self])
  funext i
  exact sub_eq_zero.mp (hd i)

lemma encode_half_add {r : ℕ} (B : ℤ) (v w : Fin r → ℤ)
    (hpar : ∀ i, v i % 2 = w i % 2) :
    2 * encode B (fun i => (v i + w i) / 2) = encode B v + encode B w := by
  rw [← encode_mul, ← encode_add]
  congr 1
  funext i
  have := hpar i
  simp only [Pi.add_apply]
  omega

lemma midpoint_rigidity {r : ℕ} {B : ℤ} (hB : 0 < B) (v w v' w' : Fin r → ℤ)
    (hv : ∀ i, 0 ≤ v i ∧ v i < B) (hw : ∀ i, 0 ≤ w i ∧ w i < B)
    (hv' : ∀ i, 0 ≤ v' i ∧ v' i < B) (hw' : ∀ i, 0 ≤ w' i ∧ w' i < B)
    (hpar : ∀ i, v i % 2 = w i % 2) (hpar' : ∀ i, v' i % 2 = w' i % 2)
    (hmid : encode B v + encode B w = encode B v' + encode B w') :
    ∀ i, v i + w i = v' i + w' i := by
  have mid_bounds (a b : ℤ) (ha : 0 ≤ a ∧ a < B) (hb : 0 ≤ b ∧ b < B) :
      0 ≤ (a+b)/2 ∧ (a+b)/2 < B := by omega
  rw [← encode_half_add _ _ _ hpar, ← encode_half_add _ _ _ hpar'] at hmid
  have hh := encode_inj_on_digits hB (fun i => mid_bounds _ _ (hv i) (hw i))
    (fun i => mid_bounds _ _ (hv' i) (hw' i)) (by linarith)
  intro i
  have h₂ := congrFun hh i
  have := hpar i
  have := hpar' i
  omega

section Vector

variable {e r : ℕ}

def encodeVec (B : ℤ) (V : Fin r → Fin e → ℤ) : Fin e → ℤ :=
  fun k => encode B (fun j => V j k)

def columns (B : ℤ) (r : ℕ) (x : Fin e → ℤ) : Fin r → Fin e → ℤ :=
  fun j k => digit B (x k) j

lemma encode_columns {B : ℤ} (hB : 0 < B) (x : Fin e → ℤ)
    (hx : ∀ k, 0 ≤ x k ∧ x k < B^r) : encodeVec B (columns B r x) = x :=
  funext fun k => encode_digits hB (hx k).1 r (hx k).2

lemma encodeVec_sub (B : ℤ) (V W : Fin r → Fin e → ℤ) :
    encodeVec B (V-W) = encodeVec B V - encodeVec B W :=
  funext fun k => encode_sub B (fun j => V j k) (fun j => W j k)

lemma encodeVec_add (B : ℤ) (V W : Fin r → Fin e → ℤ) :
    encodeVec B (V+W) = encodeVec B V + encodeVec B W :=
  funext fun k => encode_add B (fun j => V j k) (fun j => W j k)

lemma encodeVec_eq_sum (B : ℤ) (V : Fin r → Fin e → ℤ) :
    encodeVec B V = ∑ j : Fin r, B^(j:ℕ) • V j := by
  ext k
  simp only [encodeVec, encode, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma encodeVec_mulVec (B : ℤ) (M : Matrix (Fin e) (Fin e) ℤ) (V : Fin r → Fin e → ℤ) :
    encodeVec B (fun j => M.mulVec (V j)) = M.mulVec (encodeVec B V) := by
  simp only [encodeVec_eq_sum, Matrix.mulVec_sum, Matrix.mulVec_smul]

lemma matrix_rigidity {B : ℤ} (hB : 0 < B) (M N : Matrix (Fin e) (Fin e) ℤ)
    (V W : Fin r → Fin e → ℤ)
    (hmat : M.mulVec (encodeVec B V) = N.mulVec (encodeVec B W))
    (hsmall : ∀ j k, |M.mulVec (V j) k - N.mulVec (W j) k| < B) :
    ∀ j, M.mulVec (V j) = N.mulVec (W j) := by
  have hh : encodeVec B ((fun j => M.mulVec (V j)) - (fun j => N.mulVec (W j))) = 0 := by
    rw [encodeVec_sub, encodeVec_mulVec, encodeVec_mulVec, hmat, sub_self]
  intro j
  funext k
  exact sub_eq_zero.mp (zero_of_encode_eq_zero hB (fun i : Fin r =>
    M.mulVec (V i) k - N.mulVec (W i) k) (fun i => hsmall i k) (congrFun hh k) j)

lemma abs_mulVec_le {M : Matrix (Fin e) (Fin e) ℤ} {v : Fin e → ℤ} {C S : ℤ}
    (hC : 0 ≤ C) (_hS : 0 ≤ S) (hM : ∀ i j, |M i j| ≤ C) (hv : ∀ i, |v i| ≤ S)
    (i : Fin e) : |M.mulVec v i| ≤ (e:ℤ) * C * S := by
  calc
    _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin e, C * S := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul (hM i j) (hv j) (abs_nonneg _) hC
    _ = _ := by simp [mul_assoc]

def digitTag (S z : ℤ) : ℤ × ℤ := (z/S,z%2)

def tags (B S : ℤ) (r : ℕ) (x : Fin e → ℤ) : Fin r → Fin e → ℤ × ℤ :=
  fun j k => digitTag S (columns B r x j k)

lemma abs_sub_lt_of_tag_eq {S x y : ℤ} (hS : 0 < S) (h : digitTag S x = digitTag S y) :
    |x-y| < S := by
  have hdiv : x/S = y/S := congrArg Prod.fst h
  have hx := Int.emod_add_mul_ediv x S
  have hy := Int.emod_add_mul_ediv y S
  have h1 := Int.emod_nonneg x hS.ne'
  have h2 := Int.emod_nonneg y hS.ne'
  have h3 := Int.emod_lt_of_pos x hS
  have h4 := Int.emod_lt_of_pos y hS
  rw [hdiv] at hx
  rw [abs_lt]
  omega

lemma columns_midpoint {B S : ℤ} (hB : 0 < B) {x y x' y' : Fin e → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < B^r) (hy : ∀ i, 0 ≤ y i ∧ y i < B^r)
    (hx' : ∀ i, 0 ≤ x' i ∧ x' i < B^r) (hy' : ∀ i, 0 ≤ y' i ∧ y' i < B^r)
    (h1 : tags B S r x = tags B S r y) (h2 : tags B S r x' = tags B S r y')
    (hh : x + y = x' + y') : columns B r x + columns B r y = columns B r x' + columns B r y' := by
  ext j k
  exact midpoint_rigidity hB (fun i : Fin r => digit B (x k) i) (fun i => digit B (y k) i)
    (fun i => digit B (x' k) i) (fun i => digit B (y' k) i)
    (fun i => digit_mem hB _ _) (fun i => digit_mem hB _ _) (fun i => digit_mem hB _ _)
    (fun i => digit_mem hB _ _) (fun i => congrArg Prod.snd (congrFun (congrFun h1 i) k))
    (fun i => congrArg Prod.snd (congrFun (congrFun h2 i) k))
    (by simpa [encode_digits hB (hx k).1 r (hx k).2, encode_digits hB (hy k).1 r (hy k).2,
      encode_digits hB (hx' k).1 r (hx' k).2, encode_digits hB (hy' k).1 r (hy' k).2]
      using congrFun hh k) j

lemma columns_matrix {B S C : ℤ} (hB : 0 < B) (hS : 0 < S) (hC : 0 ≤ C)
    (hsize : 2*((e:ℤ)*C*S) < B) {x y x' y' : Fin e → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < B^r) (hy : ∀ i, 0 ≤ y i ∧ y i < B^r)
    (hx' : ∀ i, 0 ≤ x' i ∧ x' i < B^r) (hy' : ∀ i, 0 ≤ y' i ∧ y' i < B^r)
    (h1 : tags B S r x = tags B S r y) (h2 : tags B S r x' = tags B S r y')
    (M N : Matrix (Fin e) (Fin e) ℤ) (hM : ∀ i j, |M i j| ≤ C) (hN : ∀ i j, |N i j| ≤ C)
    (hh : M.mulVec (x-y) = N.mulVec (x'-y')) :
    ∀ j, M.mulVec (columns B r x j - columns B r y j) =
      N.mulVec (columns B r x' j - columns B r y' j) := by
  apply matrix_rigidity hB M N (columns B r x - columns B r y) (columns B r x' - columns B r y')
  · simpa [encodeVec_sub, encode_columns hB _ hx, encode_columns hB _ hy,
      encode_columns hB _ hx', encode_columns hB _ hy'] using hh
  · intro j k
    have hv i : |(columns B r x - columns B r y) j i| ≤ S :=
      (abs_sub_lt_of_tag_eq hS (congrFun (congrFun h1 j) i)).le
    have hw i : |(columns B r x' - columns B r y') j i| ≤ S :=
      (abs_sub_lt_of_tag_eq hS (congrFun (congrFun h2 j) i)).le
    have hmv := abs_mulVec_le hC hS.le hM hv k
    have hnw := abs_mulVec_le hC hS.le hN hw k
    exact lt_of_le_of_lt (by simpa [two_mul] using (abs_sub _ _).trans (add_le_add hmv hnw)) hsize

lemma midpoint_exists_of_tags {B S : ℤ} (hB : 0 < B) {x y : Fin e → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < B^r) (hy : ∀ i, 0 ≤ y i ∧ y i < B^r)
    (hpar : tags B S r x = tags B S r y) :
    ∃ w : Fin e → ℤ, x + y = (2 : ℤ) • w := by
  refine ⟨fun k => encode B (fun j : Fin r => (columns B r x j k + columns B r y j k) / 2), ?_⟩
  funext k
  have hh := encode_half_add B (fun j : Fin r => digit B (x k) j) (fun j => digit B (y k) j)
    (fun j => congrArg Prod.snd (congrFun (congrFun hpar j) k))
  simpa only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat, columns, encode_digits hB (hx k).1 r (hx k).2,
    encode_digits hB (hy k).1 r (hy k).2] using hh.symm

abbrev CoarsePalette (T e r : ℕ) := Fin r → Fin e → Fin T × Fin 2

lemma card_coarsePalette (T e r : ℕ) :
    Fintype.card (CoarsePalette T e r) = (T*2)^(e*r) := by
  simp [CoarsePalette, pow_mul]

def coarseColor {B S : ℤ} (hB : 0 < B) (hS : 0 < S) (T : ℕ) (hT : B ≤ (T:ℤ)*S)
    (r : ℕ) (x : Fin e → ℤ) : CoarsePalette T e r := fun j k => by
  let d := digit B (x k) j
  have hd := digit_mem hB (x k) j
  have hd₀ : 0 ≤ d / S := Int.ediv_nonneg hd.1 hS.le
  exact (⟨(d/S).toNat, (Int.toNat_lt hd₀).mpr (Int.ediv_lt_of_lt_mul hS (hd.2.trans_le hT))⟩,
    ⟨(d%2).toNat, by omega⟩)

lemma tags_eq_of_coarseColor_eq {B S : ℤ} (hB : 0 < B) (hS : 0 < S) (T : ℕ)
    (hT : B ≤ (T:ℤ)*S) {x y : Fin e → ℤ}
    (he : coarseColor hB hS T hT r x = coarseColor hB hS T hT r y) :
    tags B S r x = tags B S r y := by
  funext j k
  have h0 := congrFun (congrFun he j) k
  have h1 := congrArg (fun z : Fin T × Fin 2 => z.1.val) h0
  have h2 := congrArg (fun z : Fin T × Fin 2 => z.2.val) h0
  dsimp [coarseColor] at h1 h2
  dsimp [tags, digitTag, columns]
  have h3 := Int.ediv_nonneg (digit_mem hB (x k) j).1 hS.le
  have h4 := Int.ediv_nonneg (digit_mem hB (y k) j).1 hS.le
  congr 1 <;> omega

end Vector
end Erdos66.DigitSplit
