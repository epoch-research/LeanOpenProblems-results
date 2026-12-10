import Mathlib

/-! Haar tree with forbidden low-sum paths. -/
namespace E1Counter
open Matrix
open scoped Matrix BigOperators

namespace TreeCode

@[reducible] def Idx : ℕ → Type
  | 0 => Unit
  | d+1 => Idx d ⊕ Idx d

@[reducible] instance ft : ∀ d, Fintype (Idx d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => @instFintypeSum _ _ (ft d) (ft d)

@[reducible] instance deq : ∀ d, DecidableEq (Idx d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 => @instDecidableEqSum _ _ (deq d) (deq d)

@[simp] theorem card_idx (d : ℕ) : Fintype.card (Idx d) = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Idx d ⊕ Idx d) = _
    rw [Fintype.card_sum, ih, pow_succ]; omega

def root : (d : ℕ) → Idx d
  | 0 => ()
  | d+1 => Sum.inl (root d)

def H : (d : ℕ) → Matrix (Idx d) (Idx d) ℤ
  | 0 => 1
  | d+1 => fromBlocks (H d) (H d) 1 (-1)

/-- Left child count. -/
def plus : (d : ℕ) → Idx d → ℕ
  | 0, _ => 0
  | d+1, Sum.inl j => plus d j + 1
  | d+1, Sum.inr j => plus d j

private lemma top (d) (y : Idx (d+1) → ℤ) (i : Idx d) :
    (H (d+1) *ᵥ y) (Sum.inl i) =
      (H d *ᵥ ((y ∘ Sum.inl) + (y ∘ Sum.inr))) i := by
  have ht := congrFun (fromBlocks_mulVec (H d) (H d) (1 : Matrix (Idx d) (Idx d) ℤ) (-1) (y : Idx d ⊕ Idx d → ℤ)) (.inl i)
  simpa only [H, Sum.elim_inl, mulVec_add] using ht
private lemma bot (d) (y : Idx (d+1) → ℤ) (i : Idx d) :
    (H (d+1) *ᵥ y) (Sum.inr i) = y (Sum.inl i) - y (Sum.inr i) := by
  have ht := congrFun (fromBlocks_mulVec (H d) (H d) (1 : Matrix (Idx d) (Idx d) ℤ) (-1) (y : Idx d ⊕ Idx d → ℤ)) (.inr i)
  simpa [H, sub_eq_add_neg, neg_mulVec] using ht

lemma stable : ∀ d (y : Idx d → ℤ) (k : ℤ),
    (∀ i, |(H d *ᵥ y) i| ≤ k) → ∀ i, |y i| ≤ k := by
  intro d; induction d with
  | zero => intro y k h i; simpa [H] using h i
  | succ d ih =>
    intro y k h i
    have htop := ih ((y ∘ Sum.inl)+(y ∘ Sum.inr)) k
      (fun i => by rw [← top d y i]; exact h (Sum.inl i))
    cases i with
    | inl i =>
      have h₁ := abs_le.mp (htop i)
      have h₂ := abs_le.mp (show |y (.inl i) - y (.inr i)| ≤ k by rw [← bot d y i]; exact h (.inr i))
      change -k ≤ y (.inl i) + y (.inr i) ∧ y (.inl i) + y (.inr i) ≤ k at h₁
      rw [abs_le]; omega
    | inr i =>
      have h₁ := abs_le.mp (htop i)
      have h₂ := abs_le.mp (show |y (.inl i) - y (.inr i)| ≤ k by rw [← bot d y i]; exact h (.inr i))
      change -k ≤ y (.inl i) + y (.inr i) ∧ y (.inl i) + y (.inr i) ≤ k at h₁
      rw [abs_le]; omega

lemma rowsum (d) (i : Idx d) : (∑ j, H d i j) = if i = root d then 2 ^ d else 0 := by
  induction d with
  | zero => cases i; change (∑ j : Unit, (1 : Matrix Unit Unit ℤ) () j) = 1; simp
  | succ d ih =>
    cases i with
    | inl i =>
      change (∑ j : Idx d ⊕ Idx d, _) = _
      simp [Fintype.sum_sum_type, H, root, ih, pow_succ, ← two_mul, mul_comm]
    | inr i =>
      change (∑ j : Idx d ⊕ Idx d, _) = _
      simp [Fintype.sum_sum_type, H, root, Matrix.one_apply]

lemma colsum (d) (j : Idx d) : (∑ i, H d i j) = 1 + 2 * plus d j - (d : ℤ) := by
  induction d with
  | zero => cases j; change (∑ i : Unit, (1 : Matrix Unit Unit ℤ) i ()) = 1; simp
  | succ d ih =>
    cases j with
    | inl j =>
      change (∑ i : Idx d ⊕ Idx d, _) = _
      simp [H, plus, Fintype.sum_sum_type, Matrix.one_apply, ih]; ring
    | inr j =>
      change (∑ i : Idx d ⊕ Idx d, _) = _
      simp [H, plus, Fintype.sum_sum_type, Matrix.one_apply, ih]; ring

lemma path_kernel : ∀ d (y : Idx d → ℤ),
    (∀ i, |(H d *ᵥ y) i| ≤ 1) → y = 0 ∨ ∃ j a, |a| = 1 ∧ y = Pi.single j a := by
  intro d; induction d with
  | zero =>
    intro y hy
    by_cases z : y () = 0
    · left; funext i; cases i; exact z
    · right; refine ⟨(), y (), ?_, ?_⟩
      · have h := hy (); simp only [H, one_mulVec] at h
        have ha := abs_pos.mpr z; omega
      · funext i; cases i; change _ = Pi.single (M := fun _ : Unit => ℤ) () (y ()) ()
        simp
  | succ d ih =>
    intro y hy
    let yp : Idx d → ℤ := (y ∘ Sum.inl)+(y ∘ Sum.inr)
    have hbot (i : Idx d) : |y (.inl i)-y (.inr i)| ≤ 1 := by
      rw [← bot d y i]; exact hy (.inr i)
    have hzero (i : Idx d) (hi : yp i = 0) : y (.inl i) = 0 ∧ y (.inr i) = 0 := by
      change y (.inl i) + y (.inr i) = 0 at hi
      have hh := abs_le.mp (hbot i); omega
    rcases ih yp (fun i => by dsimp only [yp]; rw [← top d y i]; exact hy (.inl i)) with hz | ⟨l, a, ha, hl⟩
    · left; funext i; cases i with
      | inl i => exact (hzero i (congrFun hz i)).1
      | inr i => exact (hzero i (congrFun hz i)).2
    · right
      have hn (i : Idx d) (hi : i ≠ l) : y (.inl i) = 0 ∧ y (.inr i) = 0 :=
        hzero i (by rw [hl]; simp [hi])
      have hpl : y (.inl l) + y (.inr l) = a := by
        change yp l = a; rw [hl]; simp
      have hbl := abs_le.mp (hbot l)
      have hcases : (y (.inl l) = a ∧ y (.inr l) = 0) ∨ (y (.inl l) = 0 ∧ y (.inr l) = a) := by
        rcases eq_or_ne a 1 with h|h <;> rcases le_total 0 a with h'|h'
        <;> first | rw [abs_of_nonneg h'] at ha; omega | rw [abs_of_nonpos h'] at ha; omega
      rcases hcases with h | h
      · refine ⟨Sum.inl l, a, ha, ?_⟩; funext i
        cases i with
        | inl i => by_cases hi : i=l <;> simp_all [Pi.single_apply]
        | inr i => by_cases hi : i=l <;> simp_all [Pi.single_apply]
      · refine ⟨Sum.inr l, a, ha, ?_⟩; funext i
        cases i with
        | inl i => by_cases hi : i=l <;> simp_all [Pi.single_apply]
        | inr i => by_cases hi : i=l <;> simp_all [Pi.single_apply]

lemma absdetH (d : ℕ) : 2 * |(H d).det| = (2:ℤ) ^ (2 ^ d) := by
  induction d with
  | zero => change 2 * |(1 : Matrix Unit Unit ℤ).det| = _; norm_num
  | succ d ih =>
    let I : Matrix (Idx d) (Idx d) ℤ := 1
    have hfac : H (d+1) = fromBlocks (H d) 0 0 I * fromBlocks I I I (-I) := by
      rw [fromBlocks_multiply]; simp [I,H]
    have hSchur : (fromBlocks I I I (-I)).det = (-2:ℤ) ^ (2^d) := by
      rw [show (fromBlocks I I I (-I)).det = ((-I)-I*I).det from det_fromBlocks_one₁₁ I I (-I)]
      have he : -I-I*I = (-2:ℤ) • I := by simp only [I, Matrix.one_mul]; module
      rw [he,det_smul]; simp [I]
    rw [hfac,det_mul,det_fromBlocks_zero₂₁,hSchur]
    have hpow : 2 ^ (d+1) = 2^d + 2^d := by rw [pow_succ]; omega
    rw [hpow,pow_add]; simp only [I,det_one,mul_one,abs_mul,abs_pow]
    rw [← mul_assoc,ih]; norm_num

lemma layer_size (d k : ℕ) : (∑ j : Idx d, if plus d j = k then 1 else 0) = d.choose k := by
  induction d generalizing k with
  | zero => cases k <;> change (∑ j : Unit, if (0:ℕ)=_ then 1 else 0) = _ <;> simp
  | succ d ih =>
    change (∑ j : Idx d ⊕ Idx d, _) = _
    rw [Fintype.sum_sum_type]
    cases k with
    | zero =>
      simp only [plus, Nat.succ_ne_zero, if_false, Finset.sum_const_zero, zero_add, Nat.choose_zero_right]
      exact (ih 0).trans (Nat.choose_zero_right d)
    | succ k =>
      simp only [plus, Nat.add_right_cancel_iff, ih, Nat.choose_succ_succ]
      exact congrArg (d.choose k + ·) (ih (k+1))

lemma central_sq (n : ℕ) : (n+1) * n.centralBinom^2 ≤ (4^n)^2 := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hp : (n+1)^2 > 0 := by positivity
    apply (Nat.mul_le_mul_right_iff hp).mp
    calc
      (n+1+1)*(n+1).centralBinom^2 * (n+1)^2 = (n+2) * ((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (n+2)*(2*(2*n+1))^2 * n.centralBinom^2 := by rw [h]; ring
      _ ≤ (16*(n+1)^3) * n.centralBinom^2 := by apply Nat.mul_le_mul_right; nlinarith
      _ = (16*(n+1)^2) * ((n+1)*n.centralBinom^2) := by ring
      _ ≤ (16*(n+1)^2) * (4^n)^2 := by gcongr
      _ = (4^(n+1))^2 * (n+1)^2 := by rw [pow_succ 4]; ring

lemma few_bad (T : ℕ) : ∃ (d : ℕ) (bad : Finset (Idx d)), 4*bad.card ≤ 2^d ∧
    ∀ l ∉ bad, (T:ℤ) ≤ |∑ i, H d i l| := by
  let a := 4*(2*T+3)
  let n := a^2
  let S := Finset.Icc (n-T-1) (n+T+1)
  let bad := (Finset.univ : Finset (Idx (2*n))).filter (fun l => plus (2*n) l ∈ S)
  have cnt : bad.card = ∑ k ∈ S, (2*n).choose k := by
    simp_rw [← layer_size]
    rw [Finset.sum_comm]
    simp [bad, Finset.sum_boole]
  have hs : S.card ≤ 2*T+3 := by simp only [S, Nat.card_Icc]; omega
  have cmax : bad.card ≤ (2*T+3) * n.centralBinom := calc
    _ = _ := cnt
    _ ≤ ∑ k ∈ S, n.centralBinom := Finset.sum_le_sum fun k _ => Nat.choose_le_centralBinom _ _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right n.centralBinom hs
  have tail : a * n.centralBinom ≤ 4^n := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    rw [mul_pow]
    calc a^2 * _ = n * n.centralBinom^2 := rfl
         _ ≤ (n+1)*n.centralBinom^2 := by gcongr; omega
         _ ≤ _ := central_sq _
  refine ⟨2*n,bad, ?_, ?_⟩
  · calc
      4*bad.card ≤ 4*((2*T+3)*n.centralBinom) := by gcongr
      _ = a*n.centralBinom := by dsimp [a]; ring
      _ ≤ 4^n := tail
      _ = 2 ^ (2*n) := by rw [pow_mul]; rfl
  · intro l hl
    simp [bad,S] at hl
    rw [colsum]
    rcases le_or_gt (n-T-1) (plus (2*n) l) with hg | hg
    · have hh := hl (by omega); rw [le_abs]; push_cast; omega
    · rw [le_abs]; push_cast; omega

def tilt (d : ℕ) (bad : Finset (Idx d)) : Matrix (Idx d) (Idx d) ℤ :=
  fun i j => H d i j + if i=root d ∧ j∈bad then 1 else 0

lemma tilt_mv (d) (bad : Finset (Idx d)) (y : Idx d → ℤ) (i : Idx d) :
    (tilt d bad *ᵥ y) i = (H d *ᵥ y) i + if i=root d then ∑ j ∈ bad, y j else 0 := by
  by_cases he : i = root d
  · simp [tilt, mulVec, dotProduct, add_mul, he, Finset.sum_add_distrib, ite_mul]
  · simp [tilt, mulVec, dotProduct, he]

lemma tilt_path (T d) (bad : Finset (Idx d))
    (good : ∀ l ∉ bad, (T:ℤ) ≤ |∑ i, H d i l|) (y : Idx d → ℤ)
    (hy : ∀ i, |(tilt d bad *ᵥ y) i| ≤ 1) :
    y = 0 ∨ ∃ l a, |a|=1 ∧ y=Pi.single l a ∧ (T:ℤ) ≤ |∑ i, (tilt d bad *ᵥ y) i| := by
  let C : ℤ := 2^d
  let S : ℤ := ∑ j ∈ bad, y j
  let z : Idx d → ℤ := C • y + fun _ => S
  have Cpos : 0 < C := by dsimp [C]; positivity
  have scale (i) : (H d *ᵥ z) i = C * (tilt d bad *ᵥ y) i := by
    rw [show z = C • y + fun _ => S from rfl, mulVec_add, mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, tilt_mv]
    have hn : (H d *ᵥ (fun _ => S)) i = (if i=root d then C else 0) * S := by
      simp only [mulVec, dotProduct, ← Finset.sum_mul, rowsum, C]
    rw [hn]; dsimp only [S]; split_ifs <;> ring
  have hzy := stable d z C (fun i => by
    rw [scale, abs_mul, abs_of_pos Cpos]; exact (mul_le_mul_of_nonneg_left (hy i) Cpos.le).trans (by rw [mul_one]))
  have hs : S=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · have nonneg (j : Idx d) : 0 ≤ y j := by
        have hz := (abs_le.mp (hzy j)).1
        change -C ≤ C*y j+S at hz
        by_contra! h; have hh : y j ≤ -1 := by omega
        have hmul := mul_le_mul_of_nonneg_left hh Cpos.le; linarith
      have := Finset.sum_nonneg (s := bad) (fun i _ => nonneg i); change 0 ≤ S at this; omega
    · have nonpos (j : Idx d) : y j ≤ 0 := by
        have hz := (abs_le.mp (hzy j)).2
        change C*y j+S ≤ C at hz
        by_contra! h; have hh : 1 ≤ y j := by omega
        have hmul := mul_le_mul_of_nonneg_left hh Cpos.le; linarith
      have := Finset.sum_nonpos (s := bad) (fun i _ => nonpos i); change S ≤ 0 at this; omega
  change ∑ j ∈ bad, y j = 0 at hs
  have heq (i) : (tilt d bad *ᵥ y) i = (H d *ᵥ y) i := by simp [tilt_mv, hs]
  rcases path_kernel d y (fun i => by rw [← heq i]; exact hy i) with h | ⟨l,a,ha,hl⟩
  · exact Or.inl h
  · refine Or.inr ⟨l,a,ha,hl,?_⟩
    have hgood : l ∉ bad := by
      intro h; rw [hl] at hs; simp [h,Pi.single_apply] at hs; simp [hs] at ha
    simp_rw [heq]; rw [hl]
    have he (i) : (H d *ᵥ Pi.single l a) i = H d i l * a := by
      rw [mulVec_single]; rfl
    simp_rw [he]; rw [← Finset.sum_mul,abs_mul,ha,mul_one]; exact good l hgood

lemma tilt_det (d) (bad : Finset (Idx d)) :
    (2:ℤ)^d * (tilt d bad).det = (2^d+(bad.card:ℤ))*(H d).det := by
  let C : ℤ := 2^d
  let h := H d
  let β : Idx d → ℤ := fun l => if l ∈ bad then 1 else 0
  have hu : h *ᵥ (fun _ => (1:ℤ)) = Pi.single (root d) C := by
    funext i; simp [h, mulVec, dotProduct, rowsum, C, Pi.single_apply]
  have cofac (l : Idx d) : C*h.adjugate l (root d) = h.det := by
    have he := congrArg (fun v => (h.adjugate *ᵥ v) l) hu
    change (h.adjugate *ᵥ (h *ᵥ (fun _ => (1:ℤ)))) l = (h.adjugate *ᵥ Pi.single (root d) C) l at he
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_single] at he
    change h.det*1 = h.adjugate l (root d) * C at he
    rw [mul_comm]; exact he.symm.trans (mul_one _)
  have hrow : tilt d bad = h.updateRow (root d) (h (root d)+β) := by
    ext i j; by_cases e : i=root d <;> simp [tilt,h,β,e,updateRow_apply]
  rw [hrow,det_updateRow_add,updateRow_eq_self,
    ← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  change C*(h.det+∑ j, h.adjugate j (root d)*β j) = (C+↑bad.card)*h.det
  rw [mul_add, Finset.mul_sum]; simp_rw [← mul_assoc,cofac]
  simp [β]; ring

lemma det_bounds (d) (bad : Finset (Idx d)) (hb : 4*bad.card ≤ 2^d) :
    (tilt d bad).det ≠ 0 ∧ 8*(tilt d bad).det.natAbs ≤ 5*2^(2^d) := by
  let c : ℤ := 2^d
  have cp : 0 < c := by dsimp only [c]; positivity
  have cp' : 0 < c + (bad.card:ℤ) := by positivity
  have hd := congrArg (abs : ℤ → ℤ) (tilt_det d bad)
  change |c*(tilt d bad).det| = |(c+↑bad.card)*(H d).det| at hd
  simp only [abs_mul,abs_of_pos cp, abs_of_pos cp'] at hd
  have hzH : 0 < |(H d).det| := by
    have := absdetH d
    have hp : 0 < (2:ℤ)^(2^d) := by positivity
    omega
  have hpB : 0 < c*|(tilt d bad).det| := by rw [hd]; exact mul_pos cp' hzH
  refine ⟨fun h => by simp [h] at hpB, ?_⟩
  have hb' : 4*(bad.card:ℤ) ≤ c := by dsimp only [c]; exact_mod_cast hb
  have kk : 8*|(tilt d bad).det| ≤ 5*(2:ℤ)^(2^d) := by
    apply (mul_le_mul_iff_right₀ cp).mp
    calc
      c*(8*_) = 8*(c*|(tilt d bad).det|) := by ring
      _ = (8*(c+↑bad.card))*|(H d).det| := by rw [hd]; ring
      _ ≤ (10*c)*|(H d).det| := mul_le_mul_of_nonneg_right (by omega) hzH.le
      _ = c*(5*(2*|(H d).det|)) := by ring
      _ = _ := by rw [absdetH]
  exact_mod_cast (show (8:ℤ)*(((tilt d bad).det.natAbs:ℕ):ℤ) ≤ 5*2^(2^d) by simpa only [Int.natCast_natAbs] using kk)

end TreeCode

/-- A full-rank integer tree code, with determinant less than `3/4` of the binary volume,
    whose nonzero ternary outputs have high imbalance and are signed single columns. -/
theorem exists_core (T : ℕ) : ∃ (L : ℕ) (B : Matrix (Fin L) (Fin L) ℤ),
    0 < L ∧ B.det ≠ 0 ∧ 8*B.det.natAbs ≤ 5*2^L ∧
    ∀ y, (∀ i, |(B.mulVec y) i| ≤ 1) →
      y = 0 ∨ ∃ l a, |a| = 1 ∧ y = Pi.single l a ∧ (T : ℤ) ≤ |∑ i, (B.mulVec y) i| := by
  obtain ⟨d,bad,hb,hg⟩ := TreeCode.few_bad T
  let E : Fin (2^d) ≃ TreeCode.Idx d := (Fintype.equivFinOfCardEq (TreeCode.card_idx d)).symm
  let H := TreeCode.tilt d bad
  let B := H.submatrix E E
  have detB : B.det=H.det := det_submatrix_equiv_self E H
  obtain ⟨h₁,h₂⟩ := TreeCode.det_bounds d bad hb
  refine ⟨2^d,B,by positivity,by rwa [detB],by rwa [detB],?_⟩
  intro y hy
  let z := y ∘ E.symm
  have he (i) : (B *ᵥ y) i = (H *ᵥ z) (E i) := congrFun (submatrix_mulVec_equiv H y E E) i
  have hz (j) : |(H *ᵥ z) j| ≤ 1 := by obtain ⟨i,rfl⟩ := E.surjective j; rw [←he]; exact hy i
  rcases TreeCode.tilt_path T d bad hg z hz with h | ⟨l,a,ha,hl,ht⟩
  · left; funext i; simpa [z] using congrFun h (E i)
  · right; refine ⟨E.symm l,a,ha,?_,?_⟩
    · funext i
      have hh := congrFun hl (E i)
      simpa [z,Pi.single_apply,← Equiv.eq_symm_apply] using hh
    · simp_rw [he]; rw [E.sum_comp]; exact ht

end E1Counter
