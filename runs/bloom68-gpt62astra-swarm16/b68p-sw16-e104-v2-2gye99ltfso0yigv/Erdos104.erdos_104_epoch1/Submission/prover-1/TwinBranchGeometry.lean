import Submission.TwinRows
import Submission.TwinPlaneProduct

/-! # Plane partition: TwinBranchGeometry -/
noncomputable section
open Erdos104.TwinPlane Erdos104.TwinRows
attribute [local instance low] Classical.propDecidable
namespace Erdos104.TwinBranch
def splitPt (a : Plane) : Pt ℂ := (⟨a 0, a 1⟩, ⟨a 0, -a 1⟩)
def cart (z : Pt ℂ) : Plane := ![z.1.re,z.1.im]
@[simp] theorem cart_splitPt (a : Plane) : cart (splitPt a) = a := by
  funext i; fin_cases i <;> rfl
theorem splitPt_injective : Function.Injective splitPt :=
  Function.LeftInverse.injective cart_splitPt
@[simp] theorem splitPt_add (a b : Plane) : splitPt (a+b) = splitPt a + splitPt b := by
  apply Prod.ext <;> apply Complex.ext <;> simp [splitPt, add_comm]
@[simp] theorem splitPt_sub (a b : Plane) : splitPt (a-b) = splitPt a - splitPt b := by
  apply Prod.ext <;> apply Complex.ext <;> simp [splitPt, add_comm]
  ring
def D (p a : Plane) : ℝ := (a 0 - p 0)^2 + (a 1 - p 1)^2
@[simp] theorem d_split (a p : Plane) : d (splitPt a) (splitPt p) = (D p a : ℂ) := by
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im,d,splitPt,D,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring
theorem gap_pos_iff {p a : Plane} : 0 < D p a ↔ a ≠ p := by
  constructor
  · rintro h rfl; simp [D] at h
  · contrapose!; intro h
    have h₀ : a 0 = p 0 := by dsimp [D] at h; nlinarith [sq_nonneg (a 1-p 1),sq_nonneg (a 0-p 0)]
    have h₁ : a 1 = p 1 := by dsimp [D] at h; nlinarith [sq_nonneg (a 0-p 0),sq_nonneg (a 1-p 1)]
    funext i; fin_cases i <;> assumption
abbrev Branch := Bool × Bool
def ε (s : Bool) : ℝ := if s then -1 else 1
def turn (p a : Plane) : Plane := ![-(a 1-p 1),a 0-p 0]
def rate (p : Plane) (s : Bool) (a : Plane) : ℝ :=
  ε s * Real.sqrt (D p a * (4-D p a)) / (2*D p a)
def center (p : Plane) (s : Bool) (a : Plane) : Plane :=
  fun i => (a i+p i)/2 + turn p a i * rate p s a
def g (c c' : Plane) (k : Branch) (a : Plane) : Plane :=
  fun i => (c i+c' i)/2 + turn c a i * rate c k.1 a + turn c' a i * rate c' k.2 a
def Reach (p a : Plane) : Prop := 0 < D p a ∧ D p a ≤ 4
def Admitted (c c' : Plane) (k : Branch) (a : Plane) : Prop :=
  Reach c a ∧ Reach c' a ∧ g c c' k a ≠ c ∧ g c c' k a ≠ c'
def RealFits (a b c c' : Plane) : Prop := ∃ q r : Plane,
  Star (splitPt a) (splitPt b) (splitPt c) (splitPt c') (splitPt q) (splitPt r)
private theorem rate_identity {p a : Plane} (s : Bool) (h : Reach p a) :
    D p a * (1/4 + (rate p s a)^2) = 1 := by
  obtain ⟨hp,hu⟩ := h
  have he : ε s ^ 2 = 1 := by cases s <;> norm_num [ε]
  have hr := Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hu))
  rw [rate, div_pow, mul_pow, he, one_mul, hr]
  field_simp [hp.ne']; ring
theorem center_units {p a : Plane} (s : Bool) (h : Reach p a) :
    d (splitPt (center p s a)) (splitPt a) = 1 ∧
    d (splitPt (center p s a)) (splitPt p) = 1 := by
  have he := rate_identity s h
  simp only [d_split, Complex.ofReal_eq_one]
  dsimp [D,center,turn] at he ⊢
  constructor <;> linear_combination he
theorem reach_of_units {p a q : Plane} (hap : a ≠ p)
    (ha : d (splitPt q) (splitPt a) = 1) (hp : d (splitPt q) (splitPt p) = 1) : Reach p a := by
  simp only [d_split, Complex.ofReal_eq_one, D] at ha hp
  refine ⟨gap_pos_iff.mpr hap, ?_⟩
  dsimp [D]
  nlinarith [sq_nonneg (2*q 0-a 0-p 0),sq_nonneg (2*q 1-a 1-p 1)]
private theorem center_flip (p a : Plane) : a+p-center p false a = center p true a := by
  funext i; simp [center,rate,ε]; ring
theorem center_choices {p a : Plane} {q : Pt ℂ} (h : Reach p a)
    (ha : d q (splitPt a) = 1) (hp : d q (splitPt p) = 1) :
    ∃ s : Bool, q = splitPt (center p s a) := by
  obtain ⟨ua,up⟩ := center_units false h
  rcases alternatives (splitPt_injective.ne (gap_pos_iff.mp h.1)) ua up ha hp with hh|hh
  · exact ⟨false,hh⟩
  · exact ⟨true, hh.trans (by rw [← splitPt_add, ← splitPt_sub, center_flip])⟩
theorem center_sum (c c' : Plane) (k : Branch) (a : Plane) :
    center c k.1 a + center c' k.2 a = a + g c c' k a := by
  funext i; simp [center,g]; ring
private theorem complete_star {a b c c' q r : Pt ℂ} (ha : d q a = 1) (hc : d q c = 1)
    (ha' : d r a = 1) (hc' : d r c' = 1) (ho : q+r = a+b) : Star a b c c' q r := by
  have hb : b = q+r-a := by rw [ho]; abel
  refine ⟨ha,?_,hc,ha',?_,hc',ho⟩ <;> rw [hb]
  · convert ha' using 1; dsimp [d]; ring
  · convert ha using 1; dsimp [d]; ring
theorem branch_star {c c' a : Plane} (k : Branch) (h : Reach c a) (h' : Reach c' a) :
    Star (splitPt a) (splitPt (g c c' k a)) (splitPt c) (splitPt c')
      (splitPt (center c k.1 a)) (splitPt (center c' k.2 a)) := by
  obtain ⟨ha,hc⟩ := center_units k.1 h
  obtain ⟨ha',hc'⟩ := center_units k.2 h'
  exact complete_star ha hc ha' hc' (by rw [← splitPt_add,center_sum,splitPt_add])
theorem star_iff {a b c c' : Plane} {q r : Pt ℂ} (h : Reach c a) (h' : Reach c' a) :
    Star (splitPt a) (splitPt b) (splitPt c) (splitPt c') q r ↔
      ∃ k : Branch, b = g c c' k a ∧ q = splitPt (center c k.1 a) ∧
        r = splitPt (center c' k.2 a) := by
  constructor
  · intro hs
    obtain ⟨s,rfl⟩ := center_choices h hs.qa hs.qc
    obtain ⟨t,rfl⟩ := center_choices h' hs.ra hs.rc
    refine ⟨(s,t),?_,rfl,rfl⟩
    apply add_left_cancel (a := a)
    apply splitPt_injective
    exact (splitPt_add _ _).trans (hs.opp.symm.trans ((splitPt_add _ _).symm.trans
      (congrArg splitPt (center_sum c c' (s,t) a))))
  · rintro ⟨k,rfl,rfl,rfl⟩; exact branch_star k h h'
theorem realFits_iff {a b c c' : Plane} :
    (RealFits a b c c' ∧ a ≠ c ∧ a ≠ c' ∧ b ≠ c ∧ b ≠ c') ↔
      ∃ k : Branch, Admitted c c' k a ∧ b = g c c' k a := by
  constructor
  · rintro ⟨⟨q,r,hs⟩,hac,hac',hbc,hbc'⟩
    have h := reach_of_units hac hs.qa hs.qc
    have h' := reach_of_units hac' hs.ra hs.rc
    obtain ⟨k,hb,-,-⟩ := (star_iff h h').mp hs
    exact ⟨k,⟨h,h',hb ▸ hbc,hb ▸ hbc'⟩,hb⟩
  · rintro ⟨k,⟨h,h',hb,hb'⟩,rfl⟩
    exact ⟨⟨_,_,branch_star k h h'⟩,gap_pos_iff.mp h.1,gap_pos_iff.mp h'.1,hb,hb'⟩
theorem reverse_branch {a c c' : Plane} {k : Branch} (ha : Admitted c c' k a) :
    ∃ l : Branch, Admitted c c' l (g c c' k a) ∧ a = g c c' l (g c c' k a) := by
  apply realFits_iff.mp
  exact ⟨⟨_,_,(branch_star k ha.1 ha.2.1).symm⟩,ha.2.2.1,ha.2.2.2,
    gap_pos_iff.mp ha.1.1,gap_pos_iff.mp ha.2.1.1⟩
theorem continuousAt_g {c c' a : Plane} (k : Branch) (h : D c a ≠ 0) (h' : D c' a ≠ 0) :
    ContinuousAt (g c c' k) a := by
  have hd (p : Plane) : Continuous (D p) := by unfold D; fun_prop
  have hr (p : Plane) (s : Bool) (hp : D p a ≠ 0) : ContinuousAt (rate p s) a := by
    unfold rate
    exact (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      ((hd p).continuousAt.mul (continuousAt_const.sub (hd p).continuousAt)))).div
      (continuousAt_const.mul (hd p).continuousAt) (mul_ne_zero (by norm_num) hp)
  have ht (p : Plane) (i : Fin 2) : Continuous (fun z => turn p z i) := by
    fin_cases i <;> dsimp [turn] <;> fun_prop
  apply continuousAt_pi.mpr; intro i
  exact (continuousAt_const.add ((ht c i).continuousAt.mul (hr c k.1 h))).add
    ((ht c' i).continuousAt.mul (hr c' k.2 h'))
theorem continuousOn_admitted (c c' : Plane) (k : Branch) :
    ContinuousOn (g c c' k) {a | Admitted c c' k a} := fun _ ha =>
  (continuousAt_g k ha.1.1.ne' ha.2.1.1.ne').continuousWithinAt
theorem inverse_four (c c' b : Plane) : ∃ pre : Finset Plane, pre.card ≤ 4 ∧
    ∀ k a, Admitted c c' k a → g c c' k a = b → a ∈ pre := by
  classical
  by_cases hex : ∃ k a, Admitted c c' k a ∧ g c c' k a = b
  · obtain ⟨k,a,h,rfl⟩ := hex
    let q := splitPt (center c k.1 a)
    let r := splitPt (center c' k.2 a)
    have H : Star (splitPt (g c c' k a)) (splitPt a) (splitPt c) (splitPt c') q r :=
      (branch_star k h.1 h.2.1).symm
    let u := cart (splitPt c+r-q)
    let v := cart (splitPt c'+q-r)
    let w := cart (splitPt c+splitPt c'-splitPt a)
    refine ⟨{a,u,v,w},?_,?_⟩
    · calc
        _ ≤ _ := Finset.card_insert_le ..
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le ..) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) _) _
        _ = 4 := by simp
    · intro l z hz he
      have G := (branch_star l hz.1 hz.2.1).symm
      rw [he] at G
      rcases H.choices (splitPt_injective.ne h.2.2.1) (splitPt_injective.ne h.2.2.2) G.fits
        with hh|hh|hh|hh
      · simp [splitPt_injective hh]
      · have hz' : z = u := (cart_splitPt z).symm.trans (congrArg cart hh)
        simp [hz']
      · have hz' : z = v := (cart_splitPt z).symm.trans (congrArg cart hh)
        simp [hz']
      · have hz' : z = w := (cart_splitPt z).symm.trans (congrArg cart hh)
        simp [hz']
  · exact ⟨∅,by simp,fun k a h he => (hex ⟨k,a,h,he⟩).elim⟩
end Erdos104.TwinBranch
