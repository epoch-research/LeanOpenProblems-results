import Submission.HamSweep

/-! # Linear pencils for the discrete ham-sandwich parity sweep -/

namespace Erdos104.HamLinear
open Finset Matrix
open scoped Classical
noncomputable section

variable {U : Type*} {k : ℕ}

def row (x : U → ℕ → ℝ) (k : ℕ) (z : U) : Fin k → ℝ := fun j => x z j

def frame (x : U → ℕ → ℝ) (h : Fin k → U) : Matrix (Fin k) (Fin k) ℝ := fun i => row x k (h i)

def GP (x : U → ℕ → ℝ) (n : ℕ) : Prop := ∀ k ≤ n, ∀ h : Fin k → U,
  Function.Injective h → (frame x h).det ≠ 0

lemma GP.mono {x : U → ℕ → ℝ} {n m : ℕ} (hg : GP x n) (hm : m ≤ n) : GP x m :=
  fun k hkn h => hg k (hkn.trans hm) h

def coeff (x : U → ℕ → ℝ) (h : Fin k → U) (l : ℕ) : Fin k → ℝ :=
  (frame x h)⁻¹.mulVec (fun i => x (h i) l)

def residual (x : U → ℕ → ℝ) (h : Fin k → U) (l : ℕ) (z : U) := x z l - row x k z ⬝ᵥ coeff x h l

lemma evaluation (x : U → ℕ → ℝ) (h : Fin k → U) (hd : (frame x h).det ≠ 0)
    (l : ℕ) (i : Fin k) : residual x h l (h i) = 0 := by
  have h0 : (frame x h).mulVec (coeff x h l) = fun i => x (h i) l := by
    rw [coeff,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hi := congrFun h0 i
  exact sub_eq_zero.mpr hi.symm

lemma unique (x : U → ℕ → ℝ) (h : Fin k → U) (hd : (frame x h).det ≠ 0)
    (l : ℕ) (a : Fin k → ℝ) (ha : ∀ i, x (h i) l = row x k (h i) ⬝ᵥ a) :
    a = coeff x h l := by
  let M := frame x h
  have hb : M.mulVec a = fun i => x (h i) l := funext (fun i => (ha i).symm)
  change a = M⁻¹.mulVec (fun i => x (h i) l)
  rw [←hb,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]

lemma snoc_injective (h : Fin k → U) (hh : Function.Injective h) (a : U) (hnew : ∀ i, h i ≠ a) :
    Function.Injective (Fin.snoc h a : Fin (k+1) → U) := by
  intro i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp
  · simp [Ne.symm (hnew _)]
  · simp [hnew _]
  · simp [hh.eq_iff]

lemma dot_snoc (x : U → ℕ → ℝ) (z : U) (a : Fin k → ℝ) (t : ℝ) :
    row x (k+1) z ⬝ᵥ (Fin.snoc a t) = row x k z ⬝ᵥ a + x z k * t := by
  simp only [dotProduct,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,row,Fin.val_castSucc,
    Fin.val_last]

/-- One more independent row cannot satisfy the normalized affine interpolation. -/
lemma residual_ne (x : U → ℕ → ℝ) (h : Fin k → U) (hg : GP x (k+1)) (hh : Function.Injective h)
    (a : U) (ha : ∀ i, h i ≠ a) : residual x h k a ≠ 0 := by
  intro hz
  let H : Fin (k+1) → U := Fin.snoc h a
  let c : Fin (k+1) → ℝ := Fin.snoc (coeff x h k) (-1)
  have h1 : ∀ i : Fin (k+1), residual x h k (H i) = 0 := by
    intro i; induction i using Fin.lastCases
    · simpa [H] using hz
    · simpa [H] using evaluation x h (hg _ (by omega) h hh) k _
  have h2 : (frame x H).mulVec c = 0 := by
    funext i
    change row _ _ _ ⬝ᵥ (Fin.snoc _ (-1)) = 0
    rw [dot_snoc,mul_neg_one]
    linarith only [show x (H i) k - row x k (H i) ⬝ᵥ coeff x h k = 0 from h1 i]
  have hinj := mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero
    (hg _ le_rfl H (snoc_injective h hh a ha)))
  have hc : c = 0 := hinj (by rw [h2,mulVec_zero])
  have hlast := congrFun hc (Fin.last k)
  simpa [c] using hlast

/-- The released coefficient `t` parameterizes the whole interpolation line. -/
def pencil (x : U → ℕ → ℝ) (h : Fin k → U) (t : ℝ) : Fin (k+1) → ℝ :=
  Fin.snoc (coeff x h (k+1) - t • coeff x h k) t

lemma pencil_eval (x : U → ℕ → ℝ) (h : Fin k → U) (t : ℝ) (z : U) :
    x z (k+1) - row x (k+1) z ⬝ᵥ pencil x h t = residual x h (k+1) z - t * residual x h k z := by
  simp only [pencil,dot_snoc,dotProduct_sub,dotProduct_smul,residual,smul_eq_mul]; ring

def level (x : U → ℕ → ℝ) (h : Fin k → U) (z : U) : ℝ := residual x h (k+1) z / residual x h k z

def meets (x : U → ℕ → ℝ) (h : Fin k → U) (a : U) := pencil x h (level x h a)

lemma through (x : U → ℕ → ℝ) (h : Fin k → U) (hd : (frame x h).det ≠ 0) (a : U) (i : Fin k) :
    x (h i) (k+1) = row x (k+1) (h i) ⬝ᵥ meets x h a := by
  apply sub_eq_zero.mp
  change _ - _ ⬝ᵥ pencil _ _ _ = 0
  rw [pencil_eval,evaluation x h hd,evaluation x h hd,mul_zero,sub_zero]

lemma through_new (x : U → ℕ → ℝ) (h : Fin k → U) (a : U) (ha : residual x h k a ≠ 0) :
    x a (k+1) = row x (k+1) a ⬝ᵥ meets x h a := by
  apply sub_eq_zero.mp
  change _ - _ ⬝ᵥ pencil _ _ _ = 0
  rw [pencil_eval,level,div_mul_cancel₀ _ ha,sub_self]

lemma meet_coeff (x : U → ℕ → ℝ) (h : Fin k → U) (hg : GP x (k+1)) (hh : Function.Injective h)
    (a : U) (ha : ∀ i, h i ≠ a) : meets x h a = coeff x (Fin.snoc h a) (k+1) := by
  apply unique _ _ (hg _ le_rfl _ (snoc_injective _ hh _ ha))
  intro i; induction i using Fin.lastCases
  · simpa using through_new x h a (residual_ne _ _ hg hh _ ha)
  · simpa using through x h (hg _ (by omega) _ hh) a _

lemma level_inj (x : U → ℕ → ℝ) (h : Fin k → U) (hg : GP x (k+2)) (hh : Function.Injective h)
    {a z : U} (ha : ∀ i, h i ≠ a) (hz : ∀ i, h i ≠ z) (he : level x h a = level x h z) : a=z := by
  by_contra hne
  have h1 := hg.mono (m := k+1) (by omega)
  have hm : meets x h a = meets x h z := congrArg (pencil x h) he
  have hnew : ∀ i, (Fin.snoc h a : Fin (k+1) → U) i ≠ z := by
    intro i; induction i using Fin.lastCases <;> simp [hne,hz]
  apply residual_ne x (Fin.snoc h a) (show GP x ((k+1)+1) from hg) (snoc_injective h hh a ha) z hnew
  apply sub_eq_zero.mpr
  rw [←meet_coeff x h h1 hh a ha,hm]; exact through_new x h z (residual_ne _ _ h1 hh _ hz)

/-- Integer sign for parity bookkeeping, including the zero of a selected row. -/
def sg (t : ℝ) : ℤ := if t < 0 then -1 else if t=0 then 0 else 1
@[simp] lemma sg_zero : sg 0 = 0 := by simp [sg]
lemma sg_unit {a : ℝ} (h : a ≠ 0) : sg a=1 ∨ sg a = -1 := by simp [sg,h]; exact le_or_gt _ _
@[simp] lemma sg_eq_zero {a : ℝ} : sg a = 0 ↔ a = 0 := by unfold sg; split_ifs <;> simp_all <;> linarith

lemma sg_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : sg (a*b) = (if a<0 then -(sg b) else sg b) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · simp [sg,ha,hb,(mul_pos_of_neg_of_neg ha hb).ne',not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le]
  · simp [sg,ha,hb, mul_neg_of_neg_of_pos ha hb,not_lt.mpr hb.le,hb.ne']
  · simp [sg,hb,not_lt.mpr ha.le,mul_neg_of_pos_of_neg ha hb]
  · simp [sg,not_lt.mpr ha.le,not_lt.mpr hb.le,hb.ne',(mul_pos ha hb).ne',not_lt.mpr (mul_pos ha hb).le]

lemma central_eq (x : U → ℕ → ℝ) (h : Fin k → U) (hg : GP x (k+2)) (hh : Function.Injective h)
    {a : U} (ha : ∀ i, h i ≠ a) (z : U) :
    HamSweep.central (fun j => sg (residual x h k j)) (level x h) a z =
      sg (x z (k+1) - row x (k+1) z ⬝ᵥ meets x h a) := by
  classical
  have hgp := hg.mono (m := k+1) (by omega)
  have hd := hg k (by omega) h hh
  by_cases he : a=z
  · subst z; simp [through_new x h a (residual_ne _ _ hgp hh a ha)]
  by_cases hz : ∃ i, h i = z
  · obtain ⟨i,rfl⟩ := hz
    rw [through x h hd a i,sub_self]; simp [HamSweep.central,he,evaluation x h hd]
  push Not at hz
  have hS := residual_ne x h hgp hh z hz
  have hR : level x h z ≠ level x h a := fun eq => he (level_inj x h hg hh hz ha eq).symm
  have hF : residual x h (k+1) z - level x h a * residual x h k z =
      (level x h z - level x h a) * residual x h k z := by rw [sub_mul,show level x h z * _ = residual x h (k+1) z from div_mul_cancel₀ _ hS]
  simp only [HamSweep.central,he,if_false,meets,pencil_eval,hF,sg_mul (sub_ne_zero.mpr hR) hS, sub_neg]

/-- All regular traversals of the same set of `k+1` constraints give the same
normalized dual vector, even when the last (crossing) label changes color slot. -/
lemma swap_meets (x : U → ℕ → ℝ) (h : Fin k → U) (hg : GP x (k+1)) (hh : Function.Injective h)
    (a : U) (ha : ∀ i, h i ≠ a) (r : Fin k) :
    meets x h a = meets x (Function.update h r a) (h r) := by
  classical
  let h' := Function.update h r a
  have hh' : Function.Injective h' := by
    intro i j he
    by_cases hi : i=r <;> by_cases hj : j=r
    · exact hi.trans hj.symm
    · simp only [h',hi,Function.update_self,Function.update_of_ne hj] at he
      exact (ha j he.symm).elim
    · simp only [h',hj,Function.update_self,Function.update_of_ne hi] at he
      exact (ha i he).elim
    · exact hh (by simpa only [h',Function.update_of_ne hi,Function.update_of_ne hj] using he)
  have hb : ∀ i, h' i ≠ h r := by
    intro i; by_cases hi : i=r
    · simp [h',hi,Ne.symm (ha r)]
    · simpa [h',hi] using (fun he => hi (hh he) : h i ≠ h r)
  rw [meet_coeff x h hg hh a ha]; symm
  apply unique _ _ (hg _ le_rfl _ (snoc_injective _ hh _ ha)); intro i
  have hd := hg k (by omega) h' hh'
  have hz := through_new x h' (h r) (residual_ne _ _ hg hh' _ hb)
  induction i using Fin.lastCases with
  | last => simpa [h'] using through x h' hd (h r) r
  | cast i => by_cases he : i=r
              · simpa [he] using hz
              · simpa [h',he] using through x h' hd (h r) i

section Parity

open HamSweep

/-- A transversal selects a label in each class; labels are allowed to have distinct
types. `p` places all the original labels in one ground set of row vectors. -/
def chosen {n : ℕ} {A : Fin n → Type*} (p : (r : Fin n) → A r → U) (h : Old A) (r : Fin n) : U :=
  p r (h r)

def good {n : ℕ} {A : Fin n → Type*} [∀ r, Fintype (A r)] (x : U → ℕ → ℝ)
    (p : (r : Fin n) → A r → U) (h : Old A) : Prop :=
  ∀ r, ∑ a : A r, sg (residual x (chosen p h) n (p r a)) = 0

/-- The number of balanced rainbow transversals of odd-size families in general
linear position is odd. The columns of `x`, up to and including column `n`, give the
`n+1` homogeneous coordinates; all square *initial* minors used must be nonsingular. -/
theorem parity (n : ℕ) (x : U → ℕ → ℝ) (hg : GP x (n+1))
    {A : Fin n → Type*} [∀r, Fintype (A r)] [∀r, DecidableEq (A r)] (p : (r : Fin n) → A r → U)
    (hin : ∀ r, Function.Injective (p r))
    (hsep : ∀ r t, ∀ a : A r, ∀ b : A t, p r a = p t b → r=t)
    (hodd : ∀ r, Odd (Fintype.card (A r))) : (∑ h : Old A, bit (good x p h)) = 1 := by
  classical
  induction n with
  | zero => simp [good,bit]
  | succ k ih =>
    let L := Fin.last k
    let B (r : Fin k) := A r.castSucc
    let N := A L
    letI (r : Fin k) : Fintype (B r) := inferInstanceAs (Fintype (A r.castSucc))
    letI (r : Fin k) : DecidableEq (B r) := inferInstanceAs (DecidableEq (A r.castSucc))
    letI : Fintype N := inferInstanceAs (Fintype (A L))
    letI : DecidableEq N := inferInstanceAs (DecidableEq (A L))
    let q (r : Fin k) : B r → U := p r.castSucc
    let g : Lab B N → U := Sum.elim (fun y => q y.1 y.2) (p L)
    have gj : Function.Injective g := by
      rintro (⟨r,a⟩|a) (⟨t,b⟩|b) heq
      · change p r.castSucc a = p t.castSucc b at heq
        have eq : r=t := Fin.castSucc_injective _ (hsep _ _ _ _ heq)
        subst t; have eq' := hin _ heq; cases eq'; rfl
      · exact (Fin.castSucc_ne_last r (hsep r.castSucc L a b heq)).elim
      · exact (Fin.castSucc_ne_last t (hsep L t.castSucc a b heq).symm).elim
      · exact congrArg Sum.inr (hin L heq)
    let H (h : Old B) := chosen q h
    have hi (h) : Function.Injective (H h) := fun i j ee =>
      Fin.castSucc_injective _ (hsep _ _ _ _ ee)
    let src h z := sg (residual x (H h) k (g z))
    let time h z := level x (H h) (g z)
    have hg' := hg.mono (m := k+1) (by omega)
    have oldLabel (h : Old B) (r : Fin k) : g (.inl ⟨r,h r⟩) = H h r := rfl
    have selected (h : Old B) (z : Lab B N) (hm : src h z ≠ 0) : ∀ i, H h i ≠ g z := by
      intro i he
      apply hm; change sg (residual x (H h) k (g z)) = 0
      rw [←he,evaluation _ _ (hg k (by omega) (H h) (hi h)) k i,sg_zero]
    have hn (h : Old B) (a : N) : ∀ i, H h i ≠ g (.inr a) := by
      intro i he; exact Fin.castSucc_ne_last i (hsep i.castSucc L _ _ he)
    have ho (h : Old B) (r : Fin k) (a : B r) (ha : a ≠ h r) : ∀ i, H h i ≠ g (.inl ⟨r,a⟩) := by
      intro i he; have ee := Fin.castSucc_injective _ (hsep i.castSucc r.castSucc _ _ he)
      subst i; exact ha (hin r.castSucc he).symm
    have mid (h : Old B) (z : Lab B N) (hnz : ∀ i, H h i ≠ g z) :
        central (src h) (time h) z = fun u =>
          sg (x (g u) (k+1) - row x (k+1) (g u) ⬝ᵥ meets x (H h) (g z)) := by
      funext u
      rw [← central_eq x (H h) hg (hi h) hnz]
      simp only [central,src,time,gj.eq_iff]
    have pair (h : Old B) (r : Fin k) (a : B r) (ha : a ≠ h r) :
        central (src h) (time h) (.inl ⟨r,a⟩) =
        central (src (Function.update h r a)) (time (Function.update h r a)) (.inl ⟨r,h r⟩) := by
      let h' := Function.update h r a
      have hneq : h r ≠ h' r := by simpa [h'] using ha.symm
      rw [mid _ _ (ho _ _ _ ha),mid h' _ (ho _ _ _ hneq)]
      have H' : Function.update (H h) r (g (.inl ⟨r,a⟩)) = H h' := by
        funext i; by_cases he : i=r
        · subst i; simp [H,chosen,h',g,q]
        · simp [H,chosen,h',Function.update_of_ne he]
      have eq := swap_meets x (H h) hg' (hi h) (g (.inl ⟨r,a⟩)) (ho h r a ha) r
      rw [H'] at eq
      simp only [oldLabel,eq]
    have hs := sweep_step src time (hodd L)
      (fun h a ha z hz ee => gj (level_inj x (H h) hg (hi h) (selected h a ha) (selected h z hz) ee))
      (fun h r => by dsimp [src]; rw [oldLabel,evaluation _ _ (hg k (by omega) _ (hi h)) k r,sg_zero])
      (fun h r a ha => sg_unit (residual_ne x (H h) hg' (hi h) _ (ho h r a ha)))
      (fun h a => sg_unit (residual_ne x (H h) hg' (hi h) _ (hn h a))) pair
    have ih' : (∑ h : Old B, bit (bal (src h))) = 1 := ih hg' q (fun r => hin _)
      (fun _ _ _ _ eq => Fin.castSucc_injective _ (hsep _ _ _ _ eq)) (fun r => hodd _)
    rw [←ih',hs]
    let ev (h : Old B) (a : N) := central (src h) (time h) (.inr a)
    have compat (h : Old B) (a : N) : good x p (Fin.snoc h a) ↔ bal (ev h a) ∧ ns (ev h a)=0 := by
      have Hnew : (Fin.snoc (H h) (g (.inr a)) : Fin (k+1) → U) = chosen p (Fin.snoc h a) := by
        funext i; induction i using Fin.lastCases <;> simp [chosen,g,L,N,H,q]
      have hs' := mid h (.inr a) (hn h a)
      rw [meet_coeff x (H h) hg' (hi h) _ (hn h a),Hnew] at hs'
      change good _ _ _ ↔ bal (central _ _ _) ∧ ns (central _ _ _) = 0
      rw [hs']
      constructor
      · intro hh; exact ⟨fun r => hh r.castSucc,hh L⟩
      · rintro ⟨hh,hL⟩ i; exact Fin.lastCases hL (fun r => hh r) i
    change (∑ h : Old A, bit (good _ _ h)) = ∑ h : Old B, ∑ a : N, bit (bal (ev h a) ∧ ns (ev h a) = 0)
    rw [sum_comm (f := fun h a => bit (bal (ev h a) ∧ ns (ev h a) = 0)), ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.snocEquiv A) _ _ (fun (z : N × Old B) =>
      congrArg bit (propext (compat z.2 z.1).symm))).symm

/-- A generic odd roster admits an exactly balanced hyperplane with nonzero normal. -/
theorem generic_hyperplane (n : ℕ) (x : U → ℕ → ℝ) (hg : GP x (n+1))
    {A : Fin n → Type*} [∀r, Fintype (A r)] [∀r, DecidableEq (A r)] (p : (r : Fin n) → A r → U)
    (hin : ∀ r, Function.Injective (p r))
    (hsep : ∀ r t, ∀ a : A r, ∀ b : A t, p r a = p t b → r=t)
    (hodd : ∀ r, Odd (Fintype.card (A r))) : ∃ w : Fin (n+1) → ℝ, w ≠ 0 ∧
      ∀ r, ∑ a : A r, sg (row x (n+1) (p r a) ⬝ᵥ w) = 0 := by
  classical
  have hg' : ∃ h : Old A, good x p h := by
    by_contra! hh
    have hp := parity n x hg p hin hsep hodd
    simp [hh,bit] at hp
  obtain ⟨h,hh⟩ := hg'
  let c := coeff x (chosen p h) n
  let w : Fin (n+1) → ℝ := Fin.snoc (-c) 1
  refine ⟨w,fun h0 => ?_,?_⟩
  · have h1 := congrFun h0 (Fin.last n); simp [w] at h1
  intro r
  convert hh r using 1
  apply sum_congr rfl; intro a _
  rw [show w = Fin.snoc (-c) 1 by rfl,dot_snoc,dotProduct_neg,mul_one]
  congr 1; dsimp [residual,c]; abel

end Parity
end
end Erdos104.HamLinear
