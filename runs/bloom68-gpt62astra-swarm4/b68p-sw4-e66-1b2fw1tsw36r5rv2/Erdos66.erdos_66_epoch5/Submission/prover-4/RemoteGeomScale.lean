import Submission.RemoteGeomCount

/-! Exact cancellations of the physical radices against the density boost. The
charges in the resulting inequalities contain K and R but no field size p. -/
namespace Erdos66.Geom.Remote
open Finset
abbrev singleU (p R : ℕ → ℕ) (f : ℕ) := p f * (R f)^2
abbrev pairV (R : ℕ → ℕ) (f : ℕ) := 4*(R f)^2
abbrev four (_ : ℕ) := 4
abbrev boost (A : Layout) (p : ℕ → ℕ) (u : ℕ) := span p (A.lo u) (A.hi u)
abbrev os (A : Layout) (s t : ℕ) (g : ℕ → ℕ) := span g (A.lo s) (min (A.hi s) (A.lo t))
abbrev ts (A : Layout) (s t : ℕ) (g : ℕ → ℕ) := span g (Zidx A s t) (A.hi t)
abbrev codeW (A : Layout) (f : ℕ) := 4*(A.K f)^2
/-- These are *squared* charges. -/
abbrev rawCharge (A : Layout) (s t : ℕ) := (os A s t A.K)^2 * (ov A s t (codeW A))^2 * ts A s t (codeW A)
abbrev headCharge (A : Layout) (s : ℕ) := (boost A A.K s)^2
abbrev oldCharge (A : Layout) (s t : ℕ) (R : ℕ → ℕ) :=
  os A s t (fun f => (A.K f)^2*(R f)^2) * (ov A s t (codeW A))^2
abbrev bigCharge (A : Layout) (s t : ℕ) (R : ℕ → ℕ) :=
  (ov A s t (twoCost A (pairV R)))^2 * ts A s t (twoCost A (pairV R))

variable {A : Layout} {s t S : ℕ} {p R : ℕ → ℕ}
lemma split_old (h : Windows A s t) (g : ℕ → ℕ) : boost A g s = os A s t g * ov A s t g := by
  rcases le_total (A.lo t) (A.hi s) with hl|hl
  · rw [os,min_eq_right hl]; exact (prod_Ico_consecutive g h.lo hl).symm
  · simp only [os,min_eq_left hl,ov,span,Ico_eq_empty_of_le hl,prod_empty,mul_one,boost]

lemma split_big (h : Windows A s t) (g : ℕ → ℕ) : boost A g t = ov A s t g * ts A s t g := by
  rcases le_total (A.lo t) (A.hi s) with hl|hl
  · rw [ts,Zidx,max_eq_left hl]; exact (prod_Ico_consecutive g hl h.hi).symm
  · simp only [ts,Zidx,max_eq_right hl,ov,span,Ico_eq_empty_of_le hl,prod_empty,one_mul,boost]

lemma prefix_span {l u : ℕ} (hl : l ≤ u) : P A.M l * span A.M l u = P A.M u :=
  prod_range_mul_prod_Ico _ hl

lemma prefix_mono {l u : ℕ} (hl : l ≤ u) : P A.M l ≤ P A.M u := Nat.le_of_dvd (P_pos A.hM _) (P_dvd hl)

lemma to_Z (h : Windows A s t) : D A s * os A s t A.M * ov A s t A.M * gap A s t = Z A s t := by
  rw [Nat.mul_assoc (D A s),←split_old h,show D A s * boost A A.M s = C A s from prefix_span h.ws]
  rcases le_total (A.lo t) (A.hi s) with hl|hl
  · simp only [Z,Zidx,max_eq_left hl,gap,span,Ico_eq_empty_of_le hl,prod_empty,mul_one,C]
  · rw [Z,Zidx,max_eq_right hl]; exact prefix_span hl

lemma to_C (h : Windows A s t) : Z A s t * ts A s t A.M = C A t := prefix_span (max_le h.hi h.wt)

/-- Exact identity before the loss from rounding interval endpoints. -/
lemma raw_cancel (h : Windows A s t) (hm : ∀ f, A.M f=(p f*R f)^2) :
    (lowerCost A s t (singleU p R) (pairV R)*boost A p s*boost A p t)^2 *
      ts A s t (twoCost A (pairV R)) = rawCharge A s t * Z A s t * C A t := by
  rw [split_old h p, split_big h p,←to_C h,←to_Z h]
  simp only [lowerCost,oldOnly,os,ov,ts,span,oneCost,singleU,twoCost,pairV,codeW,rawCharge,
    hm,prod_mul_distrib,mul_pow,prod_pow]
  ring

lemma boost_square (ht : A.lo t ≤ A.hi t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f) :
    D A t * (boost A p t)^2 ≤ C A t := by
  rw [C,←prefix_span (A:=A) ht,boost,span,←prod_pow]
  apply Nat.mul_le_mul_left; apply prod_le_prod'; intro i _; rw [hm]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (hr i)) _

lemma head_cancel (hs : A.lo s ≤ A.hi s) (hm : ∀ f, A.M f=(p f*R f)^2) :
    headBound A s S (singleU p R) * boost A p s = boost A A.K s * ((S/C A s+2)*C A s) := by
  conv_rhs => arg 2; arg 2; rw [C,←prefix_span (A:=A) hs]
  simp only [headBound,oneCost,singleU,boost,span,hm,mul_pow,prod_mul_distrib,prod_pow]; ring

lemma old_cancel (hm : ∀ f, A.M f=(p f*R f)^2) :
    (oldBound A s t (singleU p R) four)^2 = oldCharge A s t R * os A s t A.M := by
  simp only [oldBound,oldOnly,os,ov,span,singleU,oneCost,twoCost,four,oldCharge,codeW,hm,
    mul_pow,prod_mul_distrib,prod_pow]; ring

theorem old_scale (h : Windows A s t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f) :
    (oldBound A s t (singleU p R) four * boost A p t)^2 * D A s ≤ oldCharge A s t R * C A t := by
  rw [mul_pow,old_cancel hm]
  have h₁ : D A s * os A s t A.M ≤ D A t :=
    (prefix_span (le_min h.ws h.lo)).le.trans (prefix_mono (min_le_right ..))
  calc _ = oldCharge A s t R * ((D A s * os A s t A.M)*(boost A p t)^2) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h₁).trans (boost_square h.wt hm hr))

lemma rounded (S d : ℕ) : (S/d+2)*d ≤ S+2*d := by
  rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem raw_scale (h : Windows A s t) (hm : ∀ f, A.M f=(p f*R f)^2) (hZ : Z A s t ≤ 2*S) :
    (rawBound A s t S (singleU p R) (pairV R)*boost A p s*boost A p t)^2 ≤
      30 * rawCharge A s t * S * max S (C A t) := by
  let pre := lowerCost A s t (singleU p R) (pairV R)
  let suf := ts A s t (twoCost A (pairV R))
  let l := S/Z A s t+2; let j := S/C A t+2
  have hroot := Nat.sqrt_le' (2*l*(suf*j))
  have hl : l * Z A s t ≤ 5*S := (rounded ..).trans (by omega)
  have hj : j * C A t ≤ 3*max S (C A t) := (rounded ..).trans (by omega)
  calc
    _ = (pre*boost A p s*boost A p t)^2 * (Nat.sqrt (2*l*(suf*j)))^2 := by unfold rawBound tailCost; ring
    _ ≤ (pre*boost A p s*boost A p t)^2 * (2*l*(suf*j)) := Nat.mul_le_mul_left _ hroot
    _ = 2*((pre*boost A p s*boost A p t)^2*suf)*l*j := by ring
    _ = 2*rawCharge A s t * ((l*Z A s t)*(j*C A t)) := by rw [show (pre*boost A p s*boost A p t)^2*suf = _ from raw_cancel h hm]; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hj)).trans_eq (by ring)

theorem head_scale (h : Windows A s t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f)
    (hs : C A s ≤ 2*S) (hS : S ≤ D A t) :
    (headBound A s S (singleU p R)*boost A p s*boost A p t)^2 ≤ 25*headCharge A s*S*C A t := by
  rw [head_cancel h.ws hm]
  have h₁ : (S/C A s+2)*C A s ≤ 5*S := (rounded ..).trans (by omega)
  have h₂ := (Nat.mul_le_mul_right ((boost A p t)^2) hS).trans (boost_square h.wt hm hr)
  calc _ ≤ (boost A A.K s * (5*S) * boost A p t)^2 := by gcongr
       _ = (25*headCharge A s*S)*(S*(boost A p t)^2) := by unfold headCharge; ring
       _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem big_scale (h : Windows A s t) (hm : ∀ f, A.M f=(p f*R f)^2) (hr : ∀ f, 0<R f)
    (hZ : Z A s t ≤ 2*S) : (bigBound A s t S (pairV R)*boost A p s)^2 * D A s ≤
      10*bigCharge A s t R*S := by
  let l := S/Z A s t+2
  let suf := ts A s t (twoCost A (pairV R))
  have hroot := Nat.sqrt_le' (2*l*(suf*1))
  have h₁ := (boost_square h.ws hm hr).trans (prefix_mono (le_max_left (A.hi s) (A.lo t)))
  have hl : l * Z A s t ≤ 5*S := (rounded ..).trans (by omega)
  calc
    _ = (ov A s t (twoCost A (pairV R)))^2 * ((Nat.sqrt (2*l*(suf*1)))^2*(D A s*(boost A p s)^2)) := by unfold bigBound tailCost; ring
    _ ≤ (ov A s t (twoCost A (pairV R)))^2 * ((2*l*(suf*1))*Z A s t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hroot h₁)
    _ = (2*bigCharge A s t R)*(l*Z A s t) := by unfold bigCharge; dsimp only [suf]; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hl).trans_eq (by ring)

end Erdos66.Geom.Remote
