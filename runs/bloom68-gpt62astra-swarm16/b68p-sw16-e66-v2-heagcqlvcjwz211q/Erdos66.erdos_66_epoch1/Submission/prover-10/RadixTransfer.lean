import FormalConjecturesUtil

/-! # Local transfer of plane graphs to an integer digit -/

namespace Erdos66.Radix
open Finset
open Fin.NatCast

def borrow (target input carry : ℕ) : ℕ := if target < input + carry then 1 else 0
lemma borrow_le_one {target input carry : ℕ} : borrow target input carry ≤ 1 := by
  unfold borrow
  split <;> decide
@[simp] lemma borrow_eq_zero {target input carry : ℕ} :
    borrow target input carry = 0 ↔ input + carry ≤ target := by
  unfold borrow
  split <;> omega
@[simp] lemma borrow_eq_one {target input carry : ℕ} :
    borrow target input carry = 1 ↔ target < input + carry := by
  unfold borrow
  split <;> omega

def mate {n : ℕ} (target a : Fin n) (c : ℕ) (hc : c ≤ 1) : Fin n :=
  ⟨target.val + n * borrow target.val a.val c - (a.val+c), by
    have ht := target.isLt
    have ha := a.isLt
    unfold borrow; split <;> simp_all only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] <;> omega⟩
lemma mate_sum {n : ℕ} (v a : Fin n) {c : ℕ} (hc : c ≤ 1) :
    a.val + (mate v a c hc).val + c = v.val + n * borrow v.val a.val c := by
  have ht := v.isLt
  have ha := a.isLt
  simp only [mate, borrow]
  split <;> simp_all only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] <;> omega
lemma mate_mod {n : ℕ} [NeZero n] (v a : Fin n) {c : ℕ} (hc : c ≤ 1) :
    mate v a c hc = v - c - a := by
  have he := congrArg (fun z : ℕ => (z : Fin n)) (mate_sum v a hc)
  have hz : ((n * borrow v.val a.val c : ℕ) : Fin n) = 0 :=
    Fin.natCast_eq_zero.mpr (dvd_mul_right ..)
  simp only [Nat.cast_add, Fin.cast_val_eq_self, hz, add_zero] at he
  apply eq_sub_of_add_eq
  apply eq_sub_of_add_eq
  simpa [add_comm, add_left_comm, add_assoc] using he

def bin (n a : ℕ) : ℕ := (4*a)/n
lemma bin_width {n a b : ℕ} (hn : 0 < n) (h : bin n a = bin n b) :
    4*a < 4*b + n := by
  have h₁ := Nat.mod_add_div (4*a) n
  have h₂ := Nat.mod_add_div (4*b) n
  have h₃ := Nat.mod_lt (4*a) hn
  simp only [bin] at h
  rw [h] at h₁
  omega
lemma same_carry_of_bins {n a b a' b' c t r r' : ℕ} (hn : 0 < n)
    (ha : bin n a = bin n a') (hb : bin n b = bin n b')
    (h : a+b+c = t+n*r) (h' : a'+b'+c = t+n*r') : r = r' := by
  have h₁ := bin_width hn ha
  have h₂ := bin_width hn hb
  have h₃ := bin_width hn ha.symm
  have h₄ := bin_width hn hb.symm
  rcases lt_trichotomy r r' with hr|hr|hr
  · have hnr := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hnr
    omega
  · exact hr
  · have hnr := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hnr
    omega

def sliceRep {K p : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (t u : Fin K) (X Y : Fin p) : ℝ :=
  ∑ x : Fin p, if f t x + f u (X-x) = Y then (1:ℝ) else 0

theorem sliceRep_nonneg {K p : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (t u : Fin K) (X Y : Fin p) : 0 ≤ sliceRep f t u X Y := by
  unfold sliceRep; positivity

def slotCount {K p H : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) (c : ℕ) (hc : c ≤ 1) : ℝ :=
  ∑ t : Fin K, ∑ x : Fin p, ∑ g : Fin H,
    let bt := borrow T.val t.val c
    let bx := borrow X.val x.val bt
    let bg := borrow J.val g.val bx
    if f t x + f (mate T t c hc) (mate X x bt borrow_le_one) + (bg : Fin p) = Y
    then (1:ℝ) else 0

lemma sum_guard {H : ℕ} (J : Fin H) {c : ℕ} (hc : c ≤ 1) (A B : ℝ) :
    (∑ g : Fin H, if borrow J.val g.val c = 0 then A else B) =
      ((J.val : ℝ)+1-c)*A + ((H : ℝ)-((J.val : ℝ)+1-c))*B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h|h <;> subst c
  · simpa only [borrow_eq_zero, Nat.add_zero, Nat.cast_zero, sub_zero, Fin.le_def]
      using (show (∑ g : Fin H, if g ≤ J then A else B)
          = ((J.val : ℝ)+1)*A + ((H:ℝ)-((J.val : ℝ)+1))*B from by
        rw [sum_ite]
        have ha : univ.filter (fun g : Fin H => g ≤ J) = Iic J := by ext; simp
        have hb : univ.filter (fun g : Fin H => ¬g ≤ J) = Ioi J := by ext; simp
        rw [ha, hb]
        have hv : H-1-J.val = H-(J.val+1) := by omega
        simp [nsmul_eq_mul, hv, Nat.cast_sub (show J.val+1 ≤ H by omega)] )
  · have hlt (g : Fin H) : g.val + 1 ≤ J.val ↔ g < J := by omega
    simp only [borrow_eq_zero, hlt, Nat.cast_one, add_sub_cancel_right]
    rw [sum_ite]
    have ha : univ.filter (fun g : Fin H => g < J) = Iio J := by ext; simp
    have hb : univ.filter (fun g : Fin H => ¬g < J) = Ici J := by ext; simp
    rw [ha,hb]
    simp [nsmul_eq_mul, Nat.cast_sub J.isLt.le]

lemma guard_error {ι : Type*} [Fintype ι] {H : ℕ} (J : Fin H) (A B : ι → ℝ)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (cx : ι → ℕ) (hc : ∀ x, cx x ≤ 1) :
    |(∑ x, ∑ g : Fin H, if borrow J.val g.val (cx x) = 0 then A x else B x) -
      (((J.val : ℝ)+1)*(∑ x, A x) + ((H:ℝ)-J.val-1)*(∑ x, B x))| ≤
      (∑ x, A x) + ∑ x, B x := by
  classical
  simp only [sum_guard J (hc _), Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum; intro x _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hc x) with hz|ho
  · rw [hz, Nat.cast_zero, sub_zero, sub_add_eq_sub_sub]
    ring_nf
    simpa using add_nonneg (hA x) (hB x)
  · rw [ho, Nat.cast_one]
    have eqn : ((J.val : ℝ) + 1 - 1) * A x + (H - ((J.val : ℝ)+1-1)) * B x -
         (((J.val : ℝ)+1)*A x + (H-J.val-1)*B x) = B x - A x := by ring
    rw [eqn, abs_le]; constructor <;> linarith [hA x,hB x]

private lemma guard_field_ite {K p H : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X Y : Fin p) (J : Fin H) {c : ℕ} (hc : c ≤ 1)
    (t : Fin K) (x : Fin p) (g : Fin H) :
    let bt := borrow T.val t.val c
    let bx := borrow X.val x.val bt
    let bg := borrow J.val g.val bx
    let u := mate T t c hc
    let X' := X - (bt : Fin p)
    (if f t x + f u (mate X x bt borrow_le_one) + (bg : Fin p) = Y then (1:ℝ) else 0) =
      if bg = 0 then (if f t x + f u (X'-x) = Y then 1 else 0)
      else (if f t x + f u (X'-x) = Y-1 then 1 else 0) := by
  dsimp only
  rw [mate_mod X x]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
    (@borrow_le_one J.val g.val (borrow X.val x.val (borrow T.val t.val c))) with hz|ho
  · simp [hz]
  · simp [ho, eq_sub_iff_add_eq]

def taggedSlices {K p : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X Y : Fin p) (c : ℕ) (hc : c ≤ 1) : ℝ :=
  ∑ t : Fin K, sliceRep f t (mate T t c hc) (X-(borrow T.val t.val c : ℕ)) Y

lemma slot_interpolation {K p H : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) {c : ℕ} (hc : c ≤ 1)
    {B : ℝ} (hb : ∀ t u X' Y', sliceRep f t u X' Y' ≤ B) :
    |slotCount f T X J Y c hc - (((J.val : ℝ)+1)*taggedSlices f T X Y c hc +
      ((H:ℝ)-J.val-1)*taggedSlices f T X (Y-1) c hc)| ≤ (K:ℝ)*(2*B) := by
  classical
  unfold slotCount taggedSlices
  simp only [guard_field_ite f T X Y J hc, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ t : Fin K, (2*B) := by
      apply Finset.sum_le_sum; intro t _
      let X' := X - (borrow T.val t.val c : ℕ)
      let u := mate T t c hc
      let A (x : Fin p) : ℝ := if f t x + f u (X'-x) = Y then 1 else 0
      let A' (x : Fin p) : ℝ := if f t x + f u (X'-x) = Y-1 then 1 else 0
      exact (guard_error J A A' (by intro; dsimp [A]; positivity)
        (by intro; dsimp [A']; positivity)
        (fun x : Fin p => borrow X.val x.val (borrow T.val t.val c))
        (fun _ => borrow_le_one)).trans (by
        change sliceRep f t u X' Y + sliceRep f t u X' (Y-1) ≤ 2*B
        linarith [hb t u X' Y,hb t u X' (Y-1)])
    _ = _ := by simp [nsmul_eq_mul]

theorem tag_sum_eq {K : ℕ} (T t : Fin K) {c : ℕ} (hc : c ≤ 1) :
    t.val + (mate T t c hc).val = T.val + K * borrow T.val t.val c - c := by
  have := mate_sum T t hc; omega

theorem taggedSlices_close {K p : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X Y : Fin p) {c : ℕ} (hc : c ≤ 1) {D : ℝ}
    (hd : ∀ e ≤ 1, ∀ X' : Fin p,
      |∑ t : Fin K with borrow T.val t.val c = e,
        (sliceRep f t (mate T t c hc) X' Y - 1)| ≤ D) :
    |taggedSlices f T X Y c hc - K| ≤ 2*D := by
  classical
  let E (t : Fin K) := borrow T.val t.val c
  let R (t : Fin K) := sliceRep f t (mate T t c hc) (X - E t) Y - 1
  have er (e : ℕ) (he : e ≤ 1) : |∑ t : Fin K with E t = e, R t| ≤ D := by
    convert hd e he (X-e) using 2
    apply sum_congr rfl; intro t ht
    simp only [R, mem_filter.mp ht |>.2]
  have sp := sum_filter_add_sum_filter_not (@univ (Fin K) _) (fun t => E t = 0) R
  have ne0 : univ.filter (fun t : Fin K => ¬E t = 0) = univ.filter (fun t => E t = 1) := by
    ext t; simp only [mem_filter, mem_univ, true_and]; have h : E t ≤ 1 := borrow_le_one
    omega
  rw [ne0] at sp
  have sr : ∑ t : Fin K, R t = taggedSlices f T X Y c hc - K := by
    simp [taggedSlices, R, E, sum_sub_distrib]
  rw [← sr, ← sp]
  exact (abs_add_le ..).trans (by linarith [er 0 (by omega), er 1 (by omega)])

theorem slot_close {K p H : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) {c : ℕ} (hc : c ≤ 1)
    {B D : ℝ} (hb : ∀ t u X' Y', sliceRep f t u X' Y' ≤ B)
    (hd : ∀ (Y' : Fin p) e, e ≤ 1 → ∀ X' : Fin p,
      |∑ t : Fin K with borrow T.val t.val c = e,
        (sliceRep f t (mate T t c hc) X' Y' - 1)| ≤ D) :
    |slotCount f T X J Y c hc - H*K| ≤ K*(2*B) + H*(2*D) := by
  let w := (J.val : ℝ) + 1
  let v := (H : ℝ) - J.val - 1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hv : 0 ≤ v := by
    dsimp [v]; have : (J.val : ℝ)+1 ≤ H := by exact_mod_cast J.isLt
    linarith
  have hwv : w + v = H := by dsimp [w,v]; ring
  let A := taggedSlices f T X Y c hc
  let A' := taggedSlices f T X (Y-1) c hc
  have he := slot_interpolation f T X J Y hc hb
  change |slotCount f T X J Y c hc - (w*A + v*A')| ≤ _ at he
  have hsplit : slotCount f T X J Y c hc - H*K =
      slotCount f T X J Y c hc - (w*A+v*A') + (w*(A-K)+v*(A'-K)) := by
    rw [← hwv]; ring
  rw [hsplit]; apply (abs_add_le ..).trans; apply add_le_add he
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hv]
  calc
    _ ≤ w*(2*D) + v*(2*D) :=
      add_le_add (mul_le_mul_of_nonneg_left (taggedSlices_close f T X Y hc (hd Y)) hw)
        (mul_le_mul_of_nonneg_left (taggedSlices_close f T X (Y-1) hc (hd (Y-1))) hv)
    _ = _ := by rw [←add_mul, hwv]

theorem modEq_fin_iff {n : ℕ} [NeZero n] (a b t : Fin n) (c : ℕ) :
    a.val + b.val + c ≡ t.val [MOD n] ↔ a+b+(c:Fin n) = t := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt t.isLt, ← Fin.val_natCast (a.val+b.val+c) n,
    ← Fin.ext_iff]
  simp

theorem modEq_peel {d m : ℕ} (a b t : Fin d) (U V M : ℕ) {c : ℕ} (hc : c ≤ 1) :
    (a.val+d*U) + (b.val+d*V) + c ≡ t.val+d*M [MOD d*m] ↔
      b = mate t a c hc ∧ U+V+borrow t.val a.val c ≡ M [MOD m] := by
  have := a.neZero
  have peel : a.val+b.val+c ≡ t.val [MOD d] ↔ b = mate t a c hc := by
    rw [modEq_fin_iff, mate_mod, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    simp only [add_comm, add_left_comm, add_assoc]
  have rearr : (a.val+d*U)+(b.val+d*V)+c = (a.val+b.val+c)+d*(U+V) := by ring
  rw [rearr]
  constructor
  · intro hs
    have h1 := hs.of_dvd (dvd_mul_right .. : d ∣ d*m)
    simp only [Nat.add_modulus_mul_modEq_iff, Nat.modEq_add_modulus_mul_iff] at h1
    have hmate := peel.mp h1
    refine ⟨hmate, ?_⟩
    rw [hmate, mate_sum] at hs
    have hid : t.val + d * borrow t.val a.val c + d*(U+V) =
        t.val + d*(U+V+borrow t.val a.val c) := by ring
    rw [hid] at hs
    exact Nat.ModEq.mul_left_cancel' (NeZero.ne d) (Nat.ModEq.add_left_cancel .rfl hs)
  · rintro ⟨rfl, hs⟩
    rw [mate_sum]
    convert (hs.mul_left' d).add_left t.val using 1 <;> ring

def pack {K p H : ℕ} (t : Fin K) (x : Fin p) (g : Fin H) (y : Fin p) : ℕ :=
  t.val + K * (x.val + p*(g.val + H*y.val))

theorem pack_modEq_iff {K p H : ℕ} [NeZero p]
    {t u T : Fin K} {x z X : Fin p} {g e J : Fin H} {y w Y : Fin p}
    {c : ℕ} (hc : c ≤ 1) :
    pack t x g y + pack u z e w + c ≡ pack T X J Y [MOD K*(p*(H*p))] ↔
    let bt := borrow T.val t.val c
    let bx := borrow X.val x.val bt
    let bg := borrow J.val g.val bx
    u = mate T t c hc ∧ z = mate X x bt borrow_le_one ∧
    e = mate J g bx borrow_le_one ∧ y+w+(bg:Fin p)=Y := by
  dsimp [pack]; rw [modEq_peel t u T _ _ _ hc, modEq_peel x z X _ _ _ borrow_le_one,
    modEq_peel g e J _ _ _ borrow_le_one, modEq_fin_iff]

theorem slotCount_eq_sum_packed {K p H : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) {c : ℕ} (hc : c ≤ 1) :
    slotCount f T X J Y c hc = ∑ t : Fin K, ∑ x : Fin p, ∑ g : Fin H,
      ∑ u : Fin K, ∑ z : Fin p, ∑ e : Fin H,
        if pack t x g (f t x) + pack u z e (f u z) + c ≡ pack T X J Y [MOD K*(p*(H*p))]
        then (1:ℝ) else 0 := by
  classical
  unfold slotCount
  refine Fintype.sum_congr _ _ fun t => ?_
  refine Fintype.sum_congr _ _ fun x => ?_
  refine Fintype.sum_congr _ _ fun g => ?_
  simp_rw [pack_modEq_iff hc, ite_and]
  simp [sum_ite_irrel]

def push {d m : ℕ} : Fin d × Fin m ≃ Fin (d*m) :=
  (Equiv.prodComm _ _).trans <| finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
@[simp] theorem push_val {d m : ℕ} (a : Fin d) (b : Fin m) :
    (push (a,b)).val = a.val + d*b.val := rfl

def cyclic {d : ℕ} (L R : Finset (Fin d)) (t : Fin d) (c : ℕ) : ℝ :=
  ∑ a ∈ L, ∑ b ∈ R, if a.val+b.val+c ≡ t.val [MOD d] then (1:ℝ) else 0
lemma cyclic_nonneg {d : ℕ} (L R : Finset (Fin d)) (t : Fin d) (c : ℕ) :
    0 ≤ cyclic L R t c := by unfold cyclic; positivity
lemma modEq_digit {d : ℕ} (a b t : Fin d) {c : ℕ} (hc : c ≤ 1) :
    a.val+b.val+c ≡ t.val [MOD d] ↔ b = mate t a c hc := by
  have := a.neZero
  rw [modEq_fin_iff, mate_mod, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  simp only [add_comm, add_assoc]
@[simp] theorem cyclic_univ_right {d : ℕ} (L : Finset (Fin d)) (t : Fin d)
    {c : ℕ} (hc : c ≤ 1) : cyclic L univ t c = L.card := by
  unfold cyclic; simp [modEq_digit _ _ _ hc]
@[simp] theorem cyclic_univ_left {d : ℕ} (R : Finset (Fin d)) (t : Fin d)
    {c : ℕ} (hc : c ≤ 1) : cyclic univ R t c = R.card := by
  convert cyclic_univ_right R t hc using 1
  unfold cyclic; rw [Finset.sum_comm]; simp only [add_comm]

def join {d m : ℕ} (A : Finset (Fin d)) (B : Finset (Fin m)) : Finset (Fin (d*m)) :=
  (A ×ˢ B).map push.toEmbedding
@[simp] lemma join_card {d m : ℕ} (A : Finset (Fin d)) (B : Finset (Fin m)) :
    (join A B).card = A.card * B.card := by simp [join]

theorem cyclic_join {d m : ℕ} (A B : Finset (Fin d)) (A' B' : Finset (Fin m))
    (t : Fin d) (T : Fin m) {c : ℕ} (hc : c ≤ 1) :
    cyclic (join A A') (join B B') (push (t,T)) c =
    ∑ a ∈ A, ∑ b ∈ B, if a.val+b.val+c ≡ t.val [MOD d]
      then cyclic A' B' T (borrow t.val a.val c) else 0 := by
  classical
  unfold cyclic join
  simp only [sum_map, sum_product, Equiv.toEmbedding_apply, push_val, modEq_peel _ _ _ _ _ _ hc,
    modEq_digit _ _ _ hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := A') (t := B)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = mate t a c hc <;> simp [h]

theorem cyclic_join_bounds {d m : ℕ} (A B : Finset (Fin d)) (A' B' : Finset (Fin m))
    (t : Fin d) (T : Fin m) {c : ℕ} (hc : c ≤ 1) {lo hi : ℝ}
    (h : ∀ c' ≤ 1, cyclic A' B' T c' ∈ Set.Icc lo hi) :
    cyclic (join A A') (join B B') (push (t,T)) c ∈
      Set.Icc (cyclic A B t c * lo) (cyclic A B t c * hi) := by
  classical
  rw [cyclic_join A B A' B' t T hc]
  simp only [cyclic, Finset.sum_mul, ite_mul, one_mul, zero_mul, Set.mem_Icc] at h ⊢
  constructor
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split <;> first | exact (h _ borrow_le_one).1 | exact le_rfl
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split <;> first | exact (h _ borrow_le_one).2 | exact le_rfl

def chartEmb {K p H : ℕ} (f : Fin K → Fin p → Fin p) :
    (Fin K × Fin p × Fin H) ↪ Fin (K*(p*(H*p))) where
  toFun a := push (a.1,push (a.2.1,push (a.2.2,f a.1 a.2.1)))
  inj' := by
    rintro ⟨t,x,g⟩ ⟨u,z,e⟩ hh
    obtain ⟨rfl, hh⟩ := Prod.mk.inj (push.injective hh)
    obtain ⟨rfl, hh⟩ := Prod.mk.inj (push.injective hh)
    obtain ⟨rfl, hh⟩ := Prod.mk.inj (push.injective hh)
    rfl

def chart {K p H : ℕ} (f : Fin K → Fin p → Fin p) : Finset (Fin (K*(p*(H*p)))) :=
  univ.map (chartEmb f)
@[simp] theorem chart_card {K p H : ℕ} (f : Fin K → Fin p → Fin p) :
    (chart (H:=H) f).card = K*(p*H) := by simp [chart]

theorem chart_cyclic {K p H : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p) {c : ℕ} (hc : c ≤ 1) :
    cyclic (chart f) (chart f) (push (T,push (X,push (J,Y)))) c =
      slotCount f T X J Y c hc := by
  unfold cyclic chart
  simp only [sum_map, Fintype.sum_prod_type]
  exact (slotCount_eq_sum_packed f T X J Y hc).symm

end Erdos66.Radix