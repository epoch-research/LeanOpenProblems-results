import Submission.StreamCore

/-! # Complete-period density of simultaneous mixed-radix masks

Extend digit extraction to integers. The mask of a pair with first coordinate `a`
then makes sense even when its second coordinate `n-a` is negative, and is
truly periodic, without endpoint qualifications. The product-row bounds use
induction on the highest digit: when lower digits are fixed its cyclic target
is shifted by the actual borrow. -/

namespace Erdos66.Stream.PeriodRows

open Finset
open scoped BigOperators

variable {B : ℕ → ℕ}

/-- Cyclic complement of a digit, with an arbitrary signed target. -/
def mate (b : ℕ) (t : ℤ) (x : ℕ) : ℕ := ((t - (x:ℤ)) % (b:ℤ)).toNat

/-- Sum over a single complete cyclic row. -/
def row (b : ℕ) (f : ℕ → ℕ → ℝ) (t : ℤ) : ℝ := ∑ x ∈ range b, f x (mate b t x)

/-- Extended digits, for signed complements of `a` in a periodic row. -/
def digit (B : ℕ → ℕ) (z : ℤ) (k : ℕ) : ℕ := ((z / (place B k : ℤ)) % (B k : ℤ)).toNat

@[simp] theorem digit_natCast (B : ℕ → ℕ) (x k : ℕ) : digit B (x:ℤ) k = atDigit B x k := by
  simp only [digit,atDigit,← Int.natCast_div,← Int.natCast_mod,Int.toNat_natCast]

lemma place_pos (hB : ∀ r, 0 < B r) (k : ℕ) : 0 < place B k :=
  prod_pos fun r _ => hB r

lemma place_succ (B : ℕ → ℕ) (k : ℕ) : place B (k+1) = place B k * B k := prod_range_succ ..

lemma place_dvd {j k : ℕ} (h : j ≤ k) : place B j ∣ place B k :=
  prod_dvd_prod_of_subset _ _ _ (range_mono h)

lemma digit_add_mul (hB : ∀ r, 0 < B r) {j k : ℕ} (h : j < k) (z m : ℤ) :
    digit B (z + place B k * m) j = digit B z j := by
  obtain ⟨v,hv⟩ := place_dvd (B := B) (show j+1 ≤ k from h)
  have hv' : (place B k:ℤ) = place B j * B j * v := by exact_mod_cast (hv.trans (by rw [place_succ]))
  have hp : (place B j : ℤ) ≠ 0 := by exact_mod_cast (place_pos hB j).ne'
  simp only [digit, hv', mul_assoc, Int.add_mul_ediv_left _ _ hp, Int.add_mul_emod_self_left]

/-- Product of the local digit weights below `k`. -/
def weight (B : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t a : ℤ) : ℝ :=
  ∏ r ∈ range k, f r (digit B a r) (digit B (t-a) r)

lemma weight_succ (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t a : ℤ) :
    weight B f (k+1) t a = weight B f k t a * f k (digit B a k) (digit B (t-a) k) :=
  prod_range_succ ..

lemma weight_add_mul (hB : ∀ r, 0 < B r) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t a m : ℤ) :
    weight B f k t (a + place B k * m) = weight B f k t a := by
  unfold weight
  refine prod_congr rfl fun j hj => ?_
  rw [show t-(a+place B k*m)=t-a+place B k*(-m) by ring,
    digit_add_mul hB (mem_range.mp hj), digit_add_mul hB (mem_range.mp hj)]

lemma sum_univ_split {P b : ℕ} (f : ℕ → ℝ) :
    (∑ a : Fin (P*b), f a) = ∑ u : Fin P, ∑ v : Fin b, f (u.val+P*v.val) := by
  let e := (Equiv.prodComm (Fin P) (Fin b)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b P)))
  calc
    _ = ∑ uv : Fin P × Fin b, f (e uv) := (e.sum_comp fun a => f a).symm
    _ = _ := Fintype.sum_prod_type _

lemma digit_top (hB : ∀ r, 0 < B r) (k : ℕ) (u : Fin (place B k)) (v : Fin (B k)) (t : ℤ) :
    digit B ((u:ℤ) + place B k * (v:ℤ)) k = v.val ∧
      digit B (t-((u:ℤ)+place B k*(v:ℤ))) k = mate (B k) ((t-u)/(place B k:ℤ)) v := by
  have hp : (place B k:ℤ) ≠ 0 := by exact_mod_cast (place_pos hB k).ne'
  have hu : (u:ℤ) / (place B k:ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.isLt)
  constructor
  · simp only [digit,Int.add_mul_ediv_left _ _ hp,hu,zero_add, ← Int.natCast_mod, Nat.mod_eq_of_lt v.isLt,Int.toNat_natCast]
  · rw [show t - (u+place B k*v:ℤ) = t-u-place B k*v by ring]
    simp [digit,mate,Int.sub_mul_ediv_left _ _ hp]

/-- Inductive complete-period recurrence. -/
lemma weight_recur (hB : ∀ r, 0 < B r) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t : ℤ) :
    (∑ a ∈ range (place B (k+1)), weight B f (k+1) t a) =
      ∑ u ∈ range (place B k), weight B f k t u * row (B k) (f k) ((t-u)/(place B k:ℤ)) := by
  rw [place_succ, ← Fin.sum_univ_eq_sum_range (fun a : ℕ => weight B f (k+1) t a),
    sum_univ_split (fun a : ℕ => weight B f (k+1) t a),
    ← Fin.sum_univ_eq_sum_range (fun u : ℕ => weight B f k t u * row (B k) (f k) ((t-u)/(place B k:ℤ)))]
  apply Fintype.sum_congr
  intro u
  unfold row
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Fintype.sum_congr
  intro v
  have hg := digit_top hB k u v t
  push_cast
  rw [weight_succ, weight_add_mul hB, hg.1, hg.2]

theorem weight_sum_bounds (hB : ∀ r, 0 < B r) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t : ℤ)
    {l u : ℕ → ℝ} (hl : ∀ r < k, 0 ≤ l r) (hu : ∀ r < k, 0 ≤ u r)
    (hf : ∀ r < k, ∀ x y, 0 ≤ f r x y)
    (hr : ∀ r < k, ∀ z : ℤ, row (B r) (f r) z ∈ Set.Icc (l r * B r) (u r * B r)) :
    (∑ a ∈ range (place B k), weight B f k t a) ∈
      Set.Icc ((∏ r ∈ range k, l r) * place B k) ((∏ r ∈ range k, u r) * place B k) := by
  induction k with
  | zero => simp [place,weight]
  | succ k ih =>
    have ih' := ih (fun r h => hl r (by omega)) (fun r h => hu r (by omega))
      (fun r h => hf r (by omega)) (fun r h => hr r (by omega))
    have hh := hr k (by omega)
    have hw (x : ℤ) : 0 ≤ weight B f k t x := prod_nonneg fun r h => hf r (by simp only [mem_range] at h; omega) _ _
    rw [weight_recur hB,place_succ, Nat.cast_mul, prod_range_succ,prod_range_succ]
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · calc
        _ = ((∏ r ∈ range k, l r) * place B k) * (l k * B k) := by ring
        _ ≤ (∑ a ∈ range (place B k), weight B f k t a) * (l k * B k) :=
          mul_le_mul_of_nonneg_right ih'.1 (mul_nonneg (hl k (by omega)) (Nat.cast_nonneg _))
        _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh _).1 (hw x)
    · calc
        _ ≤ (∑ a ∈ range (place B k), weight B f k t a) * (u k * B k) := by
          rw [sum_mul]; exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh _).2 (hw x)
        _ ≤ ((∏ r ∈ range k, u r) * place B k) * (u k * B k) :=
          mul_le_mul_of_nonneg_right ih'.2 (mul_nonneg (hu k (by omega)) (Nat.cast_nonneg _))
        _ = _ := by ring


lemma sum_Ico_period {P : ℕ} (F : ℕ → ℝ) (h : ∀ a, F (P+a) = F a) (s : ℕ) :
    ∑ a ∈ Ico s (s+P), F a = ∑ a ∈ range P, F a := by
  rw [sum_Ico_eq_sub F (by omega), Nat.add_comm s, sum_range_add]
  simp_rw [h]
  abel

theorem weight_Ico_bounds (hB : ∀ r, 0 < B r) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t : ℤ)
    {l u : ℕ → ℝ} (hl : ∀ r < k, 0 ≤ l r) (hu : ∀ r < k, 0 ≤ u r)
    (hf : ∀ r < k, ∀ x y, 0 ≤ f r x y)
    (hr : ∀ r < k, ∀ z : ℤ, row (B r) (f r) z ∈ Set.Icc (l r * B r) (u r * B r)) (s : ℕ) :
    (∑ a ∈ Ico s (s+place B k), weight B f k t a) ∈
      Set.Icc ((∏ r ∈ range k, l r) * place B k) ((∏ r ∈ range k, u r) * place B k) := by
  rw [sum_Ico_period (fun a : ℕ => weight B f k t a) (fun a => by
    simpa [Nat.add_comm (place B k) a] using weight_add_mul hB f k t a 1)]
  exact weight_sum_bounds hB f k t hl hu hf hr

/-- A local weight measured only at marked digit pairs. -/
noncomputable def markedSlot (bad : ℕ → ℕ × ℕ → Prop) (f : ℕ → ℕ → ℕ → ℝ)
    (r x y : ℕ) : ℝ := by classical exact if bad r (x,y) then f r x y else 0

/-- A complete row restricted to pairs with any mark among the specified slots. -/
noncomputable def markedWeight (B : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ)
    (J : Finset ℕ) (bad : ℕ → ℕ × ℕ → Prop) (t x : ℤ) : ℝ := by classical
  exact if ∃ r ∈ J, bad r (digit B x r,digit B (t-x) r) then weight B f k t x else 0

private noncomputable def edit (bad : ℕ → ℕ × ℕ → Prop) (f : ℕ → ℕ → ℕ → ℝ) (q r : ℕ) :=
  if r = q then markedSlot bad f r else f r

private lemma weight_edit (f : ℕ → ℕ → ℕ → ℝ) (bad : ℕ → ℕ × ℕ → Prop) (k q : ℕ)
    (hq : q < k) (t a : ℤ) [Decidable (bad q (digit B a q,digit B (t-a) q))] :
    weight B (edit bad f q) k t a = if bad q (digit B a q,digit B (t-a) q) then weight B f k t a else 0 := by
  classical
  by_cases h : bad q (digit B a q,digit B (t-a) q)
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => by by_cases hi:i=q <;> simp_all [edit,markedSlot]
  · rw [if_neg h]; exact prod_eq_zero (mem_range.mpr hq) (by simp [edit,markedSlot,h])

lemma markedWeight_le (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (J : Finset ℕ) (bad : ℕ → ℕ × ℕ → Prop)
    (hf : ∀ r < k, ∀ x y, 0 ≤ f r x y) (hJ : J ⊆ range k) (t a : ℤ) :
    markedWeight B f k J bad t a ≤ ∑ q ∈ J, weight B (edit bad f q) k t a := by
  classical
  have hw : 0 ≤ weight B f k t a := prod_nonneg fun r hr => hf r (mem_range.mp hr) _ _
  have hq (j) (hj:j∈J) := weight_edit (B:=B) f bad k j (mem_range.mp (hJ hj)) t a
  have h₀ (j) (hj:j∈J) : 0 ≤ weight B (edit bad f j) k t a := by rw [hq j hj]; split <;> linarith
  unfold markedWeight
  split
  · next h => obtain ⟨j,hj,h⟩ := h
              exact (le_of_eq ((hq j hj).trans (if_pos h)).symm).trans (single_le_sum h₀ hj)
  · exact sum_nonneg h₀

/-- Single-mark union estimate, with marks permitted at arbitrary digit pairs. -/
theorem marked_Ico_upper (hB : ∀ r, 0 < B r) (f : ℕ → ℕ → ℕ → ℝ) (k : ℕ) (t : ℤ)
    (J : Finset ℕ) (bad : ℕ → ℕ × ℕ → Prop) (hJ : J ⊆ range k) {u γ : ℕ → ℝ}
    (hu : ∀ r < k, 0 ≤ u r) (hγ : ∀ r ∈ J, 0 ≤ γ r)
    (hf : ∀ r < k, ∀ x y, 0 ≤ f r x y)
    (hr : ∀ r < k, ∀ z : ℤ, row (B r) (f r) z ≤ u r * B r)
    (hb : ∀ r ∈ J, ∀ z : ℤ, row (B r) (markedSlot bad f r) z ≤ γ r * (u r * B r)) (s : ℕ) :
    ∑ a ∈ Ico s (s+place B k), markedWeight B f k J bad t a ≤
      ((∑ r ∈ J, γ r) * ∏ r ∈ range k, u r) * place B k := by
  classical
  calc
    _ ≤ ∑ a ∈ Ico s (s+place B k), ∑ q ∈ J, weight B (edit bad f q) k t a :=
      sum_le_sum fun _ _ => markedWeight_le f k J bad hf hJ _ _
    _ = ∑ q ∈ J, ∑ a ∈ Ico s (s+place B k), weight B (edit bad f q) k t a := sum_comm
    _ ≤ ∑ q ∈ J, ((γ q)*(∏ r ∈ range k,u r)) * place B k := by
      refine sum_le_sum fun q hq => ?_
      let v (r : ℕ) : ℝ := (if r=q then γ q else 1) * u r
      have h₁ (r : ℕ) (hr' : r < k) : 0 ≤ v r := by dsimp[v]; split <;> exact mul_nonneg (by first | exact hγ q hq | norm_num) (hu r hr')
      have h₂ (r : ℕ) (hr' : r < k) (x y : ℕ) : 0 ≤ edit bad f q r x y := by
        by_cases he : r=q
        · subst r; unfold edit; rw [if_pos rfl]; unfold markedSlot; split <;> first | exact hf q hr' _ _ | exact le_rfl
        · simpa [edit,he] using hf r hr' x y
      have h₃ (r : ℕ) (hr' : r < k) (z : ℤ) :
          row (B r) (edit bad f q r) z ∈ Set.Icc ((0:ℝ)*B r) (v r*B r) := by
        constructor
        · rw [zero_mul]; exact sum_nonneg (fun x _ => h₂ r hr' x _)
        · by_cases he : r=q
          · subst r; simpa [edit,v,mul_assoc] using hb q hq z
          · simpa [edit,v,he] using hr r hr' z
      have h₄ := (weight_Ico_bounds hB (edit bad f q) k t (l:=fun _ => 0) (by simp) h₁ h₂ h₃ s).2
      simpa only [v,prod_mul_distrib,prod_ite_eq',if_pos (hJ hq)] using h₄
    _ = _ := by rw [sum_mul,sum_mul]

/-- The normalized contribution of one summand's physical digit. -/
def flag (C : Configuration) (prime : ℕ → ℕ) (i r x : ℕ) : ℝ :=
  if r ∈ Ico (C.lo i) (C.hi i) then (if x ∈ C.S r then (prime r:ℝ) else 0) else 1

def slot (C : Configuration) (prime : ℕ → ℕ) (i j r x y : ℕ) : ℝ :=
  flag C prime i r x * flag C prime j r y

def width (C : Configuration) (i j : ℕ) : ℕ := max (C.hi i) (C.hi j)

def shared (C : Configuration) (i j : ℕ) : Finset ℕ :=
  Ico (C.lo i) (C.hi i) ∩ Ico (C.lo j) (C.hi j)

/-- Periodically extended normalized indicator of joint acceptance. -/
def normMask (C : Configuration) (prime : ℕ → ℕ) (i j n a : ℕ) : ℝ :=
  weight C.B (slot C prime i j) (width C i j) n a

noncomputable def markedMask (C : Configuration) (prime : ℕ → ℕ)
    (bad : ℕ → ℕ × ℕ → Prop) (i j n a : ℕ) : ℝ :=
  markedWeight C.B (slot C prime i j) (width C i j) (shared C i j) bad n a

theorem normMask_nonneg (C : Configuration) (prime : ℕ → ℕ) (i j n a : ℕ) : 0 ≤ normMask C prime i j n a := by
  unfold normMask weight
  apply prod_nonneg; intro r _; dsimp [slot,flag]; positivity

theorem markedMask_nonneg (C : Configuration) (prime : ℕ → ℕ) (bad : ℕ → ℕ × ℕ → Prop) (i j n a : ℕ) :
    0 ≤ markedMask C prime bad i j n a := by
  unfold markedMask markedWeight; split
  · exact normMask_nonneg C prime i j n a
  · exact le_rfl

theorem full_rows (C : Configuration) (hB : ∀ r, 0 < C.B r) (prime : ℕ → ℕ) (i j n : ℕ)
    {l u : ℕ → ℝ} (hl : ∀ r < width C i j, 0 ≤ l r) (hu : ∀ r < width C i j, 0 ≤ u r)
    (hr : ∀ r < width C i j, ∀ t : ℤ, row (C.B r) (slot C prime i j r) t ∈ Set.Icc (l r * C.B r) (u r * C.B r)) (s : ℕ) :
    let U := width C i j
    let P := place C.B U
    (∑ a ∈ Ico s (s+P), normMask C prime i j n a) ∈ Set.Icc ((∏ r ∈ range U, l r)*P) ((∏ r ∈ range U, u r)*P) := by
  exact weight_Ico_bounds hB (slot C prime i j) _ n hl hu (by intros; dsimp [slot,flag]; positivity) hr s

theorem marked_rows (C : Configuration) (hB : ∀ r, 0 < C.B r) (prime : ℕ → ℕ) (bad : ℕ → ℕ × ℕ → Prop) (i j n : ℕ)
    {u γ : ℕ → ℝ} (hu : ∀ r < width C i j, 0 ≤ u r) (hγ : ∀ r ∈ shared C i j, 0 ≤ γ r)
    (hr : ∀ r < width C i j, ∀ t : ℤ, row (C.B r) (slot C prime i j r) t ≤ u r * C.B r)
    (hb : ∀ r ∈ shared C i j, ∀ t : ℤ, row (C.B r) (markedSlot bad (slot C prime i j) r) t ≤ γ r * (u r * C.B r)) (s : ℕ) :
    let U := width C i j
    let P := place C.B U
    ∑ a ∈ Ico s (s+P), markedMask C prime bad i j n a ≤ ((∑ r ∈ shared C i j, γ r)*∏ r ∈ range U, u r)*P := by
  apply marked_Ico_upper hB _ _ _ _ _ _ hu hγ (by intros; dsimp [slot,flag]; positivity) hr hb
  intro r hr'; exact mem_range.mpr ((mem_Ico.mp (mem_inter.mp hr').1).2.trans_le (le_max_left _ _))


def target (b : ℕ) (t : ℤ) : ℕ := (t % (b:ℤ)).toNat

lemma mate_lt {b : ℕ} (hb : 0 < b) (t : ℤ) (x : ℕ) : mate b t x < b := by
  have h : (0:ℤ) < b := by exact_mod_cast hb
  have := Int.emod_lt_of_pos (t-x) h
  unfold mate; omega

lemma target_lt {b : ℕ} (hb : 0 < b) (t : ℤ) : target b t < b := by
  simpa [mate,target] using mate_lt hb t 0

lemma mate_congr {b : ℕ} (hb : 0 < b) (t : ℤ) (x : ℕ) : x+mate b t x ≡ target b t [MOD b] := by
  have h : (b:ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [←Int.natCast_modEq_iff,Nat.cast_add,mate,target,
    Int.toNat_of_nonneg (Int.emod_nonneg _ h), Int.toNat_of_nonneg (Int.emod_nonneg _ h)]
  apply Int.ModEq.trans _ (Int.mod_modEq t b).symm
  simpa using (Int.mod_modEq (t-x) b).add_left (x:ℤ)

lemma congr_iff_mate {b : ℕ} (hb : 0 < b) (t : ℤ) (x y : ℕ) (hy : y < b) :
    x+y ≡ target b t [MOD b] ↔ y = mate b t x := by
  have h := mate_congr hb t x
  exact ⟨fun hh => (Nat.ModEq.add_left_cancel' x (hh.trans h.symm)).eq_of_lt_of_lt hy (mate_lt hb t x), fun he => he ▸ h⟩

/-- Bridge from a one-dimensional cyclic row to a modular pair table on natural digits. -/
theorem row_eq_pair_sum {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ → ℝ) (t : ℤ) :
    row b f t = ∑ z ∈ (range b ×ˢ range b).filter (fun z => z.1+z.2 ≡ target b t [MOD b]), f z.1 z.2 := by
  classical
  unfold row
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun x _ => Eq.symm ?_
  rw [sum_eq_single_of_mem (mate b t x) (mem_range.mpr <| mate_lt hb t x), if_pos (mate_congr hb t x)]
  intro y hy hxy
  exact if_neg (fun h => hxy ((congr_iff_mate hb t x y (mem_range.mp hy)).mp h))

/-- Product of prime density boosts in one mask. -/
def gain (C : Configuration) (prime : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∏ r ∈ Ico (C.lo i) (C.hi i), (prime r : ℝ)

lemma prod_flag (C : Configuration) (prime : ℕ → ℕ) (i x k : ℕ) (h : C.hi i ≤ k) :
    ∏ r ∈ range k, flag C prime i r (atDigit C.B x r) =
      if ∀ r ∈ Ico (C.lo i) (C.hi i), atDigit C.B x r ∈ C.S r then gain C prime i else 0 := by
  classical
  have hs : Ico (C.lo i) (C.hi i) ⊆ range k := fun _ hr => mem_range.mpr ((mem_Ico.mp hr).2.trans_le h)
  simp only [flag,prod_ite_mem,inter_eq_right.mpr hs,prod_ite_zero,gain]

lemma normMask_eq (C : Configuration) (prime : ℕ → ℕ) (i j n a : ℕ)
    (han : a≤n) (ha : a∈C.cell i) (hb : n-a∈C.cell j) [Decidable (C.accept i a ∧ C.accept j (n-a))] :
    normMask C prime i j n a = if C.accept i a ∧ C.accept j (n-a) then gain C prime i * gain C prime j else 0 := by
  classical
  unfold normMask weight slot
  rw [prod_mul_distrib]
  simp_rw [←Int.natCast_sub han, digit_natCast]
  rw [prod_flag C prime i a (width C i j) (le_max_left _ _), prod_flag C prime j (n-a) (width C i j) (le_max_right _ _)]
  simp only [Configuration.accept,ha,hb,true_and,ite_mul,mul_ite,zero_mul,mul_zero]
  split <;> simp_all

lemma normMask_accept (C : Configuration) (prime : ℕ → ℕ) (i j n a : ℕ) (han : a≤n)
    (ha : C.accept i a) (hb : C.accept j (n-a)) : normMask C prime i j n a = gain C prime i * gain C prime j := by
  classical rw [normMask_eq _ _ _ _ _ _ han ha.1 hb.1,if_pos ⟨ha,hb⟩]

lemma markedMask_eq (C : Configuration) (prime : ℕ → ℕ) (bad : ℕ → ℕ × ℕ → Prop) (i j n a : ℕ) (han : a ≤ n)
    [Decidable (∃ r ∈ shared C i j, bad r (atDigit C.B a r,atDigit C.B (n-a) r))] :
    markedMask C prime bad i j n a =
      if ∃ r ∈ shared C i j, bad r (atDigit C.B a r,atDigit C.B (n-a) r) then normMask C prime i j n a else 0 := by
  classical
  unfold markedMask markedWeight normMask
  simp_rw [← Int.natCast_sub han,digit_natCast]

end Erdos66.Stream.PeriodRows
