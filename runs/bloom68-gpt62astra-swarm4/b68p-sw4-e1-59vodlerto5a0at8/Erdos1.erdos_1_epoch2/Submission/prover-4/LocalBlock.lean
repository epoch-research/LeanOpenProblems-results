import Submission.Payload

/-!
# From a ternary tree core and a cyclic encoding to a block of generators
-/

namespace E1Counter

open Finset Matrix

/-- The lattice core has no ternary vectors except signed single good columns. -/
def Core {L : ℕ} (T : ℤ) (B : Matrix (Fin L) (Fin L) ℤ) : Prop :=
  ∀ y, (∀ i, |(B.mulVec y) i| ≤ 1) →
    y = 0 ∨ ∃ l d, |d| = 1 ∧ y = Pi.single l d ∧ T ≤ |∑ i, (B.mulVec y) i|

private def HasHeight {I : Type*} [Fintype I] (s p : ℕ) (c : I → ℤ) : Prop :=
  (∀ i, 0 ≤ c i ∧ c i < p) ∧
  ∀ (e : I → ℤ), (∀ i, |e i| ≤ 1) → e ≠ 0 → (p : ℤ) ∣ (∑ i, e i * c i) →
    (s : ℤ) * p ≤ |∑ i, e i * ((p : ℤ) + c i)|

private lemma height_reindex {I : Type*} [Fintype I] {m p s : ℕ} (hm : Fintype.card I = m)
    {c : I → ℤ} (hc : HasHeight s p c) :
    ∃ (a : Fin m → ℕ), (∀ i, a i < p) ∧ ∀ e : Fin m → ℤ, (∀ i, |e i| ≤ 1) → e ≠ 0 →
      (p : ℤ) ∣ (∑ i, e i * (a i : ℤ)) → (s : ℤ) * p ≤ |∑ i, e i * ((p : ℤ) + a i)| := by
  classical
  let E : I ≃ Fin m := Fintype.equivFinOfCardEq hm
  let a (i : Fin m) := (c (E.symm i)).toNat
  have ha (i : I) : (a (E i) : ℤ) = c i := by simp [a, (hc.1 i).1]
  refine ⟨a, ?_, ?_⟩
  · intro i; obtain ⟨j, rfl⟩ := E.surjective i
    have h₁ := (hc.1 j).2; have h₂ := ha j; omega
  · intro e he hn hd
    change (s : ℤ) * p ≤ |∑ i, (fun j => e j * ((p : ℤ) + (a j : ℤ))) i|
    rw [← E.sum_comp] at *
    simp only [ha] at hd ⊢
    apply hc.2 (fun i => e (E i)) (fun i => he (E i)) ?_ hd
    intro h; apply hn; ext i; obtain ⟨j, rfl⟩ := E.surjective i; exact congrFun h j

private lemma tiny_error {L : ℕ} {p : ℤ} (hp : 0 < p) (w : Fin L → ℤ)
    (hw : ∀ i, 0 ≤ w i ∧ (L : ℤ) * w i < p) (x : Fin L → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    |∑ i, x i * w i| ≤ p := by
  have h : (L : ℤ) * (∑ i, w i) ≤ (L : ℤ) * p := by
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (g := fun _ => p) (fun i _ => (hw i).2.le)
  have hw' : (∑ i, w i) ≤ p := by
    rcases L.eq_zero_or_pos with rfl | hL
    · simpa using hp.le
    · exact le_of_mul_le_mul_left h (by exact_mod_cast hL)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans hw')
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i).1]
  exact mul_le_of_le_one_left (hw i).1 (hx i)

private lemma encode_eq {L r : ℕ} (B : Matrix (Fin L) (Fin L) ℤ)
    (w x : Fin L → ℤ) (f : Fin L → Fin r → ℤ) :
    (∑ i, w i * (x i + (B.mulVec (fun l => dyadicWord (f l))) i)) =
    (∑ i, x i * w i) + ∑ l, ∑ h, f l h * (2^h.val * ((w ᵥ* B) l)) := by
  change w ⬝ᵥ (x + B *ᵥ _) = _
  rw [dotProduct_add, Matrix.dotProduct_mulVec, dotProduct_comm w x]
  apply congrArg (_ + ·)
  simp only [dotProduct, dyadicWord, mul_sum]
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro h _; ring

private lemma signed_one_sq {σ : ℤ} (hs : σ = 1 ∨ σ = -1) : σ*σ = 1 := by
  rcases hs with rfl|rfl <;> norm_num

/-- Build the node and leaf generators in a cyclic encoding of a core. -/
private theorem structured_height {L r p s : ℕ} (hp : 0 < p)
    (B : Matrix (Fin L) (Fin L) ℤ) (hcore : Core ((s : ℤ) + 6) B)
    (w : Fin L → ℤ) (hw : ∀ i, 0 ≤ w i ∧ (L : ℤ)*w i < p)
    (hperiod : ∀ (x y : Fin L → ℤ), (∀i, |x i|≤1) → (∀i, |y i|< (2:ℤ)^r) →
      (p:ℤ) ∣ ∑ i, w i*(x i+(B.mulVec y) i) → x+B.mulVec y=0) :
    ∃ c : Fin L ⊕ (Fin L × Fin r) → ℤ, HasHeight s p c := by
  classical
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  let a (l : Fin L) (h : Fin r) : ℤ := 2^h.val * ((w ᵥ* B) l)
  choose σ hσ _ hcal using fun l : Fin L => calibratedPayload (a l) hp'
  let b (l : Fin L) (h : Fin r) : ℤ := (σ l h * a l h) % p
  let c : Fin L ⊕ (Fin L × Fin r) → ℤ := Sum.elim w (fun i => b i.1 i.2)
  refine ⟨c, ?_, ?_⟩
  · rintro (i|⟨l,h⟩)
    · change 0 ≤ w i ∧ w i < p
      have hL : 1 ≤ (L : ℤ) := by have := i.isLt; omega
      exact ⟨(hw i).1, lt_of_le_of_lt (le_mul_of_one_le_left (hw i).1 hL) (hw i).2⟩
    · exact ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩
  · intro e he hne hd
    let x (i : Fin L) := e (.inl i)
    let g (l : Fin L) (h : Fin r) := e (.inr (l, h))
    let f (l : Fin L) (h : Fin r) := g l h * σ l h
    let y (l : Fin L) := dyadicWord (f l)
    have hx (i : Fin L) : |x i| ≤ 1 := he _
    have hf (l : Fin L) (h : Fin r) : |f l h| ≤ 1 := by
      rcases hσ l h with H|H <;> simpa [f,H,g] using he (.inr (l,h))
    have hz (l : Fin L) : y l = 0 → ∀ h, g l h = 0 := by
      intro hy h
      have H : f l h = 0 := congrFun (eq_zero_of_dyadicWord (hf l) hy) h
      rcases hσ l h with Hs|Hs <;> simpa [f,Hs] using H
    have heq : (p : ℤ) ∣ ∑ i, w i * (x i + (B.mulVec y) i) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hd
      change (p : ℤ) ∣ (∑ i, x i * w i) + ∑ l, ∑ h, g l h * b l h at hd
      rw [show y = fun l => dyadicWord (f l) from rfl, encode_eq]
      apply Int.ModEq.dvd_iff _ |>.mp hd
      apply Int.ModEq.add_left
      apply Int.ModEq.sum; intro l _; apply Int.ModEq.sum; intro h _
      change g l h * b l h ≡ (g l h * σ l h) * (a l h) [ZMOD (p : ℤ)]
      rw [mul_assoc]; exact (Int.mod_modEq _ _).mul_left _
    have hxy := hperiod x y hx (fun l => abs_dyadicWord_lt (hf l)) heq
    have Hx : x = -(B.mulVec y) := eq_neg_of_add_eq_zero_left hxy
    have hyne : y ≠ 0 := by
      intro hy0
      have hx0 : x = 0 := by simpa [hy0] using Hx
      apply hne; ext i
      rcases i with i|⟨l,h⟩
      · exact congrFun hx0 i
      · exact hz l (congrFun hy0 l) h
    have hbnd (i : Fin L) : |(B.mulVec y) i| ≤ 1 := by simpa [Hx] using hx i
    obtain ⟨l, d, hd1, hyd, hraw⟩ := (hcore y hbnd).resolve_left hyne
    have hfcal : |∑ h, g l h * ((p : ℤ) + b l h)| ≤ 4*(p : ℤ) := by
      have HW : |dyadicWord (f l)| ≤ 1 := by change |y l| ≤ 1; simp [hyd,hd1]
      have H := hcal l (f l) (hf l) HW
      have hco (h : Fin r) : f l h * orientedLift p (a l h) (σ l h) =
          g l h * ((p : ℤ) + b l h) := by
        change (g l h * σ l h) * (σ l h * _) = _
        rw [mul_assoc, ← mul_assoc (σ l h), signed_one_sq (hσ l h), one_mul]
      simpa only [hco] using H
    have hPay : |∑ j, ∑ h, g j h * ((p : ℤ) + b j h)| ≤ 4*(p : ℤ) := by
      rw [Fintype.sum_eq_single l]; exact hfcal
      intro j hj
      have H : y j = 0 := by simp [hyd, Pi.single_eq_of_ne hj]
      simp [hz j H]
    have hnode : (s:ℤ) + 6 ≤ |∑ i, x i| := by simpa [Hx] using hraw
    have herr := tiny_error hp' w hw x hx
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (s:ℤ)*p ≤ |(∑ i, x i*((p:ℤ)+w i)) + ∑ l, ∑ h, g l h*((p:ℤ)+b l h)|
    rw [show (∑ i, x i*((p:ℤ)+w i)) = (∑ i, x i)*(p:ℤ) + ∑ i, x i*w i by
      simp only [mul_add, sum_add_distrib, sum_mul]]
    let R := (∑ i, x i) * (p:ℤ)
    let E := ∑ i, x i * w i
    let P := ∑ l, ∑ h, g l h * ((p : ℤ) + b l h)
    have hR : ((s:ℤ)+6)*p ≤ |R| := by
      change _ ≤ |_ * _|; rw [abs_mul, abs_of_pos hp']; exact mul_le_mul_of_nonneg_right hnode hp'.le
    have hTotal : |R| ≤ |(R + E) + P| + |P| + |E| := calc
      |R| = |(((R+E)+P)-P)-E| := by rw [add_sub_cancel_right, add_sub_cancel_right]
      _ ≤ |((R+E)+P)-P| + |E| := abs_sub _ _
      _ ≤ |(R+E)+P| + |P| + |E| := add_le_add (abs_sub (R+E+P) P) (le_refl |E|)
    change (s:ℤ)*p ≤ |(R + E) + P|
    change |E| ≤ _ at herr; change |P| ≤ _ at hPay
    linarith only [hR, hTotal, herr, hPay, hp']

/-- Local block interface, with ordinary natural-number representatives indexed by `Fin`. -/
theorem localBlock {L r p s : ℕ} (hp : 0 < p)
    (B : Matrix (Fin L) (Fin L) ℤ) (hcore : Core ((s : ℤ) + 6) B)
    (w : Fin L → ℤ) (hw : ∀ i, 0 ≤ w i ∧ (L : ℤ)*w i < p)
    (hperiod : ∀ (x y : Fin L → ℤ), (∀i, |x i|≤1) → (∀i, |y i|< (2:ℤ)^r) →
      (p:ℤ) ∣ ∑ i, w i*(x i+(B.mulVec y) i) → x+B.mulVec y=0) :
    ∃ (c : Fin ((r+1)*L) → ℕ), (∀ i, c i < p) ∧ ∀ e : Fin ((r+1)*L) → ℤ,
      (∀ i, |e i| ≤ 1) → e ≠ 0 → (p:ℤ) ∣ (∑ i, e i*(c i:ℤ)) →
      (s:ℤ)*p ≤ |∑ i, e i*((p:ℤ)+c i)| := by
  obtain ⟨c, hc⟩ := structured_height hp B hcore w hw hperiod
  apply height_reindex _ hc
  simp; ring

end E1Counter
