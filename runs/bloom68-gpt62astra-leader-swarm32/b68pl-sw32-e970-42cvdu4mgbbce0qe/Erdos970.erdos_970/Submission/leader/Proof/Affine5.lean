import FormalConjecturesUtil
import Submission.Proof.FiscalPaletteScope13

/-!
# High moments of interval residue statistics

Products within a bounded-degree congruence polynomial are again single classes
or empty. Their discrepancy against a full period costs at most 1 per product,
independently of all moduli and residues.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Affine5
open Finset

noncomputable section

/-- Number of elements of the class `v mod d` in a half-open integer interval. -/
def count (a : ℤ) (H d : ℕ) (v : ℤ) : ℕ :=
  ((Ico a (a+H)).filter fun x => x ≡ v [ZMOD d]).card

lemma count_floor (a : ℤ) (H : ℕ) {d : ℕ} (hd : 0 < d) (v : ℤ) :
    (count a H d v : ℤ) = ⌈((a : ℚ)+H-v)/d⌉ - ⌈((a : ℚ)-v)/d⌉ := by
  have he := Int.Ico_filter_modEq_card a (a+H) (r := (d : ℤ)) (by exact_mod_cast hd) v
  simp only [Int.cast_add, Int.cast_natCast] at he
  apply he.trans
  apply max_eq_left
  apply sub_nonneg.mpr
  apply Int.ceil_le_ceil
  gcongr
  simp

lemma count_close (a : ℤ) (H : ℕ) {d : ℕ} (hd : 0 < d) (v : ℤ) :
    |(count a H d v : ℝ) - H / (d : ℝ)| ≤ 1 := by
  let lo : ℚ := ((a:ℚ)-v)/d
  let hi : ℚ := ((a:ℚ)+H-v)/d
  have e : (count a H d v : ℚ) = (⌈hi⌉:ℚ) - ⌈lo⌉ := by
    have he : (count a H d v : ℤ) = ⌈hi⌉-⌈lo⌉ := count_floor a H hd v
    exact_mod_cast he
  have h : hi-lo = (H:ℚ)/d := by dsimp [hi,lo]; ring
  have s : |(count a H d v : ℚ) - H / (d : ℚ)| ≤ 1 := by
    rw [e, ←h, abs_le]
    constructor <;> linarith [Int.le_ceil hi, Int.le_ceil lo, Int.ceil_lt_add_one hi,
                              Int.ceil_lt_add_one lo]
  have sr := (Rat.cast_le (K := ℝ)).mpr s
  push_cast at sr
  exact sr

lemma count_exact (a : ℤ) {M d : ℕ} (hd : 0 < d) (h : d ∣ M) (v : ℤ) :
    (count a M d v : ℝ) = M / (d : ℝ) := by
  obtain ⟨u,rfl⟩ := h
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have eq : ((a : ℚ)+(d*u : ℕ)-v)/d = ((a:ℚ)-v)/d + u := by push_cast; field_simp; ring
  have he := count_floor a (d*u) hd v
  rw [eq, Int.ceil_add_natCast] at he
  have he' : count a (d*u) d v = u := by omega
  rw [he']
  push_cast
  field_simp

lemma count_close_period (a : ℤ) (H : ℕ) {M d : ℕ} (hM : 0 < M) (h : d ∣ M) (v : ℤ) :
    |(count a H d v : ℝ) - (H / (M : ℝ)) * count 0 M d v| ≤ 1 := by
  have hd := Nat.pos_of_dvd_of_pos h hM
  rw [count_exact 0 hd h v, show (H / (M:ℝ))*(M/(d:ℝ))=H/(d:ℝ) by field_simp]
  exact count_close a H hd v

variable {ι : Type*} [Fintype ι]

/-- Raw congruence indicators. -/
def cell (d : ℕ) (v z : ℤ) : ℝ := if z ≡ v [ZMOD d] then 1 else 0

private lemma combine {d : ι → ℕ} {v : ι → ℤ} {c : ℤ} (hc : ∀ i, c ≡ v i [ZMOD d i])
    (z : ℤ) : (∀ i, z ≡ v i [ZMOD d i]) ↔ z ≡ c [ZMOD ((univ.lcm d : ℕ) : ℤ)] := by
  constructor
  · intro hz
    rw [Int.modEq_iff_dvd, Int.natCast_dvd, Finset.lcm_dvd_iff]
    intro i _
    exact (Int.natCast_dvd.mp <| Int.modEq_iff_dvd.mp <| (hz i).trans (hc i).symm)
  · intro hz i
    apply Int.ModEq.trans _ (hc i)
    apply Int.ModEq.of_dvd _ hz
    exact_mod_cast (dvd_lcm (s := univ) (f := d) <| mem_univ i)

private lemma prod_cell (d : ι → ℕ) (v : ι → ℤ) (z : ℤ) :
    (∏ i, cell (d i) (v i) z) = if ∀ i, z ≡ v i [ZMOD d i] then 1 else 0 := by
  classical
  split_ifs with h
  · simp [cell, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) <| by simp [cell, hi]

/-- Transfer any one finite conjunction against the full period. -/
lemma moment_atom (a : ℤ) (H : ℕ) {M : ℕ} (hM : 0 < M)
    (d : ι → ℕ) (v : ι → ℤ) (h : ∀ i, d i ∣ M) :
    |(∑ z ∈ Ico a (a+H), ∏ i, cell (d i) (v i) z) -
       (H / (M:ℝ)) * ∑ z ∈ Ico (0:ℤ) M, ∏ i, cell (d i) (v i) z| ≤ 1 := by
  classical
  simp_rw [prod_cell]
  by_cases ex : ∃ c, ∀ i, c ≡ v i [ZMOD d i]
  · obtain ⟨c,hc⟩ := ex
    simp_rw [combine hc]
    simpa [count, sum_ite] using count_close_period a H hM (lcm_dvd fun i _ => h i) c
  · simp only [not_exists] at ex
    simp [ex]

/-- A residue polynomial with real coefficients, allowing repeated parameter classes. -/
def poly (w : ι → ℝ) (d : ι → ℕ) (v : ι → ℤ) (z : ℤ) := ∑ i, w i * cell (d i) (v i) z

private lemma power_expansion (r : ℕ) (w : ι → ℝ) (d : ι → ℕ) (v : ι → ℤ) (z : ℤ) :
    poly w d v z ^ r = ∑ t : Fin r → ι, (∏ j, w (t j)) * ∏ j, cell (d (t j)) (v (t j)) z := by
  classical
  simpa [poly, prod_mul_distrib] using
    (Fintype.prod_sum (ι := Fin r) (fun _ (i : ι) => w i * cell (d i) (v i) z))

/-- Compare the rth moment of any residue polynomial on an arbitrary integer interval
with its periodic model. The constant is exactly the rth power of its coefficient L¹ norm. -/
theorem transfer (a : ℤ) (H : ℕ) {M : ℕ} (hM : 0 < M) (r : ℕ)
    (w : ι → ℝ) (d : ι → ℕ) (v : ι → ℤ) (h : ∀ i, d i ∣ M) :
    |(∑ z ∈ Ico a (a+H), poly w d v z ^ r) -
      (H / (M : ℝ)) * ∑ z ∈ Ico (0:ℤ) M, poly w d v z ^ r| ≤ (∑ i, |w i|)^r := by
  classical
  simp_rw [power_expansion]
  rw [sum_comm, sum_comm (s := Ico 0 (M:ℤ))]
  simp_rw [← mul_sum]
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ t : Fin r → ι, ∏ j, |w (t j)| := by
      apply sum_le_sum
      intro t _
      rw [mul_left_comm (H/(M:ℝ)), ← mul_sub, abs_mul, ← Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _) <| moment_atom a H hM _ _ fun j => h (t j)
    _ = _ := by simpa using (Fintype.prod_sum (ι := Fin r) (fun _ (i:ι) => |w i|)).symm

section Probability

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Uniform expectation on a finite space. -/
def avg (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α

@[simp] private lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  simp [avg, Fintype.card_ne_zero]

private lemma avg_le {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  unfold avg
  gcongr with i
  exact h i

private lemma avg_add (f g : α → ℝ) : avg (fun i => f i+g i) = avg f+avg g := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_sub (f g : α → ℝ) : avg (fun i => f i-g i) = avg f-avg g := by
  simp [avg, sum_sub_distrib, sub_div]

private lemma avg_smul (c : ℝ) (f : α → ℝ) : avg (fun i => c*f i) = c*avg f := by
  simp [avg, ←mul_sum, mul_div_assoc]

private lemma avg_rmul (f : α → ℝ) (b : ℝ) : avg (fun i => f i*b) = avg f*b := by
  simp [mul_comm _ b, avg_smul]

private lemma avg_div (f : α → ℝ) (c : ℝ) : avg (fun i => f i/c) = avg f/c := by
  simp [avg, ←sum_div]; ring

private lemma avg_swap (f : α → β → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ←sum_div]
  rw [sum_comm]; ring

private lemma avg_prod (f : α × β → ℝ) : avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp [avg, Fintype.sum_prod_type, Fintype.card_prod, ←sum_div]; ring

private lemma avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  simp only [avg, e.sum_comp f, Fintype.card_congr e]

private lemma abs_avg_le_const [Nonempty α] {f : α → ℝ} {D : ℝ} (h : ∀ x, |f x| ≤ D) :
    |avg f| ≤ D := by
  rw [abs_le]
  have a := avg_le (fun x => (abs_le.mp (h x)).1)
  have b := avg_le (fun x => (abs_le.mp (h x)).2)
  simpa using And.intro a b

private lemma neg_mgf_ge_one [Nonempty α] (f : α → ℝ) (t : ℝ) :
    1 ≤ avg (fun x => Real.exp (t*(avg f - f x))) := by
  have h := avg_le (fun x => Real.add_one_le_exp (t*(avg f - f x)))
  rw [avg_add, avg_smul, avg_sub, avg_const, avg_const] at h
  linarith

/-- An elementary two-independent-copies bound for bounded-variable exponential moments. -/
lemma one_mgf [Nonempty α] (f : α → ℝ) (D : ℝ) (h : ∀ x y, |f x-f y| ≤ D) (t : ℝ) :
    avg (fun x => Real.exp (t*(f x-avg f))) ≤ Real.exp (t^2 * D^2 / 2) := by
  let A := avg (fun x => Real.exp (t*(f x-avg f)))
  let B := avg (fun x => Real.exp (t*(avg f-f x)))
  have h0 : 0 ≤ A := by dsimp [A,avg]; positivity
  have hb : 1 ≤ B := neg_mgf_ge_one f t
  let g := fun x y => Real.exp (t*(f x-f y))
  have eq : avg (fun x => avg (g x)) = A*B := by
    dsimp [g]
    simp_rw [show ∀ x y, t*(f x-f y) = t*(f x-avg f)+t*(avg f-f y) by intro x y; ring,
      Real.exp_add, avg_smul]
    rw [avg_rmul]
  have eq2 : avg (fun x => avg (fun y => Real.cosh (t*(f x-f y)))) = A*B := by
    have p x y : Real.cosh (t*(f x-f y)) = (g x y + g y x)/2 := by
      rw [Real.cosh_eq, show -(t*(f x-f y)) = t*(f y-f x) by ring]
    simp_rw [p, avg_div, avg_add]
    rw [← avg_swap g, eq]; ring
  have hi : A*B ≤ Real.exp (t^2*D^2/2) := by
    rw [← eq2]
    calc
      _ ≤ avg (fun _x : α => avg (fun _y : α => Real.exp (t^2*D^2/2))) := by
        apply avg_le; intro x; apply avg_le; intro y
        apply (Real.cosh_le_exp_half_sq _).trans
        apply Real.exp_le_exp.mpr
        rw [mul_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr ((h x y).trans (le_abs_self _))) (sq_nonneg t)) (by norm_num)
      _ = _ := by simp
  exact (le_mul_of_one_le_right h0 hb).trans hi

/-- Bounded difference on each coordinate of a finite product space. -/
def Osc {n : ℕ} (P : Fin n → Type*) (f : ((i : Fin n) → P i) → ℝ) (D : Fin n → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ D i

private lemma avg_succ {n : ℕ} (P : Fin (n+1) → Type*) [∀ i, Fintype (P i)]
    (f : ((i : Fin (n+1)) → P i) → ℝ) :
    avg f = avg (fun c => avg (fun xs => f (Fin.cons c xs))) := by
  classical
  exact (avg_equiv (Fin.consEquiv P) f).symm.trans (avg_prod _)

/-- Moment generating function bound on a product of independent uniform coordinates. -/
theorem mgf (n : ℕ) (P : Fin n → Type*) [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    (f : ((i : Fin n) → P i) → ℝ) (D : Fin n → ℝ) (h : Osc P f D) (t : ℝ) :
    avg (fun x => Real.exp (t*(f x-avg f))) ≤ Real.exp (t^2 * (∑ i, D i^2)/2) := by
  classical
  induction n with
  | zero =>
    have eq (x : ((i : Fin 0) → P i)) : f x = f default := congrArg f (Subsingleton.elim x _)
    simp [eq, avg]
  | succ n IH =>
    let Q := fun i : Fin n => P i.succ
    let g := fun (c : P 0) (xs : (i : Fin n) → Q i) => f (Fin.cons c xs)
    let e := fun c => avg (g c)
    have ef : avg f = avg e := avg_succ _ _
    have hi (c : P 0) : Osc Q (g c) (fun i => D i.succ) := by
      intro i xs ys ha
      apply h
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simp [ha _ (by simpa using hj)]
    have he (x y : P 0) : |e x - e y| ≤ D 0 := by
      dsimp [e]
      rw [← avg_sub]
      apply abs_avg_le_const
      intro xs
      apply h
      intro j hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => rfl
    let C := Real.exp (t^2 * (∑ i : Fin n, D i.succ^2)/2)
    have bc : avg (fun c => Real.exp (t*(e c - avg e))) ≤ Real.exp (t^2 * D 0^2/2) :=
      one_mgf e _ he t
    have hh (c : P 0) : avg (fun xs => Real.exp (t*(g c xs-avg e))) ≤
        Real.exp (t*(e c-avg e)) * C := by
      have h1 xs : t*(g c xs-avg e) = t*(e c-avg e)+t*(g c xs-avg (g c)) := by dsimp [e]; ring
      simp_rw [h1, Real.exp_add, avg_smul]
      exact mul_le_mul_of_nonneg_left (IH Q (g c) _ (hi c)) (by positivity)
    rw [ef, avg_succ P]
    calc
      _ ≤ avg (fun c => Real.exp (t*(e c - avg e))*C) := avg_le hh
      _ ≤ Real.exp (t^2 * D 0^2 / 2)*C := by rw [avg_rmul]; gcongr
      _ = _ := by dsimp [C]; rw [←Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

/-- A precise two-sided absolute-moment bound, with free Laplace parameter. -/
theorem model_moment (n : ℕ) (P : Fin n → Type*) [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    (f : ((i : Fin n) → P i) → ℝ) (D : Fin n → ℝ) (h : Osc P f D) (t : ℝ) (ht : 0 < t)
    (r : ℕ) :
    t^r * avg (fun x => |f x-avg f|^r) ≤
      r.factorial * (2 * Real.exp (t^2 * (∑ i, D i^2)/2)) := by
  have point (z : ℝ) : t^r * |z|^r ≤ r.factorial * (Real.exp (t*z) + Real.exp (-(t*z))) := by
    rw [←mul_pow]
    have h1 := (div_le_iff₀ (show 0 < (r.factorial : ℝ) by positivity)).mp <|
      Real.pow_div_factorial_le_exp (t*|z|) (by positivity) r
    rw [mul_comm _ (r.factorial:ℝ)] at h1
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-(t*z))]
    · rw [abs_of_neg (lt_of_not_ge hz), mul_neg]; linarith [Real.exp_pos (t*z)]
  rw [←avg_smul]
  apply (avg_le fun x => point (f x-avg f)).trans
  rw [avg_smul, avg_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [←neg_mul]
  have h1 := mgf n P f D h t
  have h2 := mgf n P f D h (-t)
  rw [neg_sq] at h2
  linarith

end Probability

private lemma feq_nat (M : ℕ) [NeZero M] (i : Fin M) : ZMod.finEquiv M i = (i.val : ZMod M) := by
  cases M with
  | zero => exact Fin.elim0 i
  | succ M =>
    apply Fin.ext
    change i.val = i.val % (M+1)
    exact (Nat.mod_eq_of_lt i.isLt).symm

/-- A contiguous full period gives the exact independent CRT model. -/
lemma period_avg {n : ℕ} (p : Fin n → ℕ) [∀ j, NeZero (p j)]
    (hp : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (f : ((j : Fin n) → ZMod (p j)) → ℝ) :
    (∑ z ∈ Ico (0:ℤ) (∏ i, p i : ℕ), f (fun _i => z)) = (∏ i, p i : ℕ) * avg f := by
  classical
  let M := ∏ i, p i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne _
  let _ : NeZero M := ⟨hM⟩
  let e : Fin M ≃ ((i : Fin n) → ZMod (p i)) :=
    (ZMod.finEquiv M).toEquiv.trans (ZMod.prodEquivPi p hp).toEquiv
  have heq (x : Fin M) : e x = fun i => (x.val : ZMod (p i)) := by
    ext i
    change (ZMod.prodEquivPi p hp (ZMod.finEquiv M x)) i = _
    rw [feq_nat, ZMod.prodEquivPi_apply, map_natCast]
  have eavg := avg_equiv e f
  rw [avg, Fintype.card_fin] at eavg
  simp_rw [heq] at eavg
  have HM : (M:ℝ) ≠ 0 := by exact_mod_cast hM
  rw [div_eq_iff HM] at eavg
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  rw [show (∏ i, p i) = M from rfl]
  simpa [← Fin.sum_univ_eq_sum_range, mul_comm] using eavg

/-- Exceptional starts of a high value in a residue polynomial on an arbitrary interval.
The model function represents the *uncentered* observable; its centered version may be
encoded in the polynomial by a constant class of modulus 1. -/
theorem exceptional (a : ℤ) (H n : ℕ) (p : Fin n → ℕ) [∀ j, NeZero (p j)]
    (hp : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (f : ((j : Fin n) → ZMod (p j)) → ℝ) (D : Fin n → ℝ) (hf : Osc (fun j => ZMod (p j)) f D)
    (w : ι → ℝ) (d : ι → ℕ) (v : ι → ℤ) (hd : ∀ i, d i ∣ ∏ j, p j)
    (hm : ∀ z : ℤ, poly w d v z = f (fun _i => z) - avg f)
    (t δ : ℝ) (ht : 0 < t) (hδ : 0 ≤ δ) (r : ℕ) (hr : Even r) :
    (((Ico a (a+H)).filter (fun z => δ ≤ |poly w d v z|)).card : ℝ) * (t*δ)^r ≤
      H * (r.factorial * (2 * Real.exp (t^2 * (∑ i, D i^2) / 2))) + t^r*(∑ i, |w i|)^r := by
  classical
  let I := Ico a (a+H)
  let S := I.filter (fun z => δ ≤ |poly w d v z|)
  let M := ∏ j, p j
  have hM : 0 < M := Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (NeZero.ne _))
  have E := (abs_le.mp <| transfer a H hM r w d v hd).2
  have full := period_avg p hp (fun x => |f x-avg f|^r)
  simp_rw [← hm, hr.pow_abs] at full
  rw [full, show ((H : ℝ)/M)*((M:ℝ)*_) = H*avg (fun x => |f x-avg f|^r) by
       simp_rw [hr.pow_abs]; field_simp] at E
  have E' : (∑ z ∈ I, poly w d v z^r) ≤ H * avg (fun x => |f x-avg f|^r) + (∑ i, |w i|)^r := by
    linarith
  have hcount : (S.card : ℝ) * δ^r ≤ (∑ z ∈ I, poly w d v z^r) := by
    calc
      _ = ∑ z ∈ S, δ^r := by simp
      _ ≤ ∑ z ∈ S, poly w d v z^r := by
        apply sum_le_sum
        intro z hz
        rw [←hr.pow_abs (poly w d v z)]
        exact pow_le_pow_left₀ hδ (mem_filter.mp hz).2 _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => hr.pow_nonneg _)
  have E2 := mul_le_mul_of_nonneg_left (hcount.trans E') (pow_nonneg ht.le r)
  have E3 := mul_le_mul_of_nonneg_left (model_moment n _ f D hf t ht r) (Nat.cast_nonneg H)
  rw [mul_pow]
  change (S.card : ℝ)*(t^r*δ^r) ≤ _
  nlinarith only [E2,E3]

end
end Erdos970.Affine5

#print axioms Erdos970.Affine5.transfer
#print axioms Erdos970.Affine5.model_moment
#print axioms Erdos970.Affine5.exceptional
