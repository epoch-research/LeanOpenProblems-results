import Submission.H.Axis

/-! Two distinct centers of contraction give a dense group of exact periods. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace MoveAux
variable {f g : Field1} {u v w b p q : ℝ}

/-- Periods common to all positive radii. -/
def periods (f : Field1) : AddSubgroup ℝ where
  carrier := {p | ∀ x r : ℝ, 0 < r → f (x+p) r = f x r}
  zero_mem' := by intro x r _; rw [add_zero]
  add_mem' := by
    intro p q hp hq x r hr
    rw [← add_assoc, hq _ _ hr, hp _ _ hr]
  neg_mem' := by
    intro p hp x r hr
    simpa using (hp (x + -p) r hr).symm

lemma onto (hu : u ≠ 0) (b x r : ℝ) (hr : 0 < r) :
    ∃ y s : ℝ, 0 < s ∧ u*y+b = x ∧ |u| * s = r := by
  refine ⟨(x-b)/u, r/|u|, div_pos hr (abs_pos.mpr hu), ?_, mul_div_cancel₀ _ (abs_ne_zero.mpr hu)⟩
  rw [mul_div_cancel₀ _ hu, sub_add_cancel]

lemma scale (h : Move f f u b) (hp : p ∈ periods f) : u*p ∈ periods f := by
  obtain ⟨hu,d,_,h⟩ := h
  intro x r hr
  obtain ⟨y,s,hs,rfl,rfl⟩ := onto hu b x r hr
  rw [show u*y+b+u*p = u*(y+p)+b by ring, h _ _ hs, h _ _ hs, hp _ _ hs]

/-- Compare the two orders of composition: the two factors cancel exactly. -/
lemma comm (h : Move f f u ((1-u)*p)) (k : Move f f v ((1-v)*q)) :
    (1-u)*(1-v)*(p-q) ∈ periods f := by
  obtain ⟨hu,d,_,h⟩ := h
  obtain ⟨hv,e,_,k⟩ := k
  intro x r hr
  obtain ⟨y,s,hs,rfl,rfl⟩ := onto hv ((1-v)*q) x r hr
  obtain ⟨t,w,hw,rfl,rfl⟩ := onto hu ((1-u)*p) y s hs
  rw [show v*(u*t+(1-u)*p)+(1-v)*q+(1-u)*(1-v)*(p-q) =
      u*(v*t+(1-v)*q)+(1-u)*p by ring,
    k _ _ hs, h _ _ hw, mul_left_comm |v| |u|,
    h _ _ (mul_pos (abs_pos.mpr hv) hw), k _ _ hw, mul_left_comm d e]

lemma constant (hf : Smooth f) (hpq : p ≠ q) (hu : |u| < 1) (hv : |v| < 1)
    (h : Move f f u ((1-u)*p)) (k : Move f f v ((1-v)*q)) : Hom f := by
  have hbot : periods f ≠ ⊥ := by
    intro he
    have hp := comm h k
    rw [he, AddSubgroup.mem_bot] at hp
    have U := sub_ne_zero.mpr ((le_abs_self u).trans_lt hu).ne'
    have V := sub_ne_zero.mpr ((le_abs_self v).trans_lt hv).ne'
    exact mul_ne_zero (mul_ne_zero U V) (sub_ne_zero.mpr hpq) hp
  have hd : _root_.Dense (periods f : Set ℝ) := by
    apply AddSubgroup.dense_of_no_min _ hbot
    rintro ⟨s,⟨hs,hs'⟩,hmin⟩
    have hm : |u| * s ∈ periods f := by
      rcases le_total 0 u with h₀ | h₀
      · rw [abs_of_nonneg h₀]; exact scale h hs
      · rw [abs_of_nonpos h₀, neg_mul]; exact (periods f).neg_mem (scale h hs)
    exact (mul_lt_of_lt_one_left hs' hu).not_ge (hmin ⟨hm, mul_pos (abs_pos.mpr h.1) hs'⟩)
  apply hf.form
  intro x r hr
  exact closure_minimal (s := (periods f : Set ℝ)) (t := {y | f y r = f 0 r})
    (fun y hy => by simpa using hy 0 r hr) (isClosed_eq (hf.cont r hr) continuous_const) (hd x)

lemma transfer (hf : Hom f) (h : Move g f u b) : Hom g := by
  obtain ⟨hu,d,hd,h⟩ := h
  have H (x r : ℝ) (hr : 0 < r) : d*g x r = f 0 1 * (|u| * r)^2 :=
    (h x r hr).symm.trans (hf.2 _ _ (mul_pos (abs_pos.mpr hu) hr))
  constructor
  · apply pos_of_mul_pos_right _ hd.le
    rw [H 0 1 one_pos, mul_one]
    exact mul_pos hf.1 (sq_pos_of_pos (abs_pos.mpr hu))
  intro x r hr
  apply mul_left_cancel₀ hd.ne'
  rw [H x r hr, ← mul_assoc, H 0 1 one_pos, mul_one, mul_pow, mul_assoc]

/-- Return via the second projection, giving a dilation fixing the intersection. -/
lemma loop (h : Move f g u ((1-u)*p)) (k : Move f g v ((1-v)*p)) :
    Move f f (u/v) ((1-u/v)*p) := by
  obtain ⟨hu,d,hd,h⟩ := h
  obtain ⟨hv,e,he,k⟩ := k
  refine ⟨div_ne_zero hu hv, d/e, div_pos hd he, ?_⟩
  intro x r hr
  have H := k (u/v*x+(1-u/v)*p) _ (mul_pos (abs_pos.mpr (div_ne_zero hu hv)) hr)
  rw [show v*(u/v*x+(1-u/v)*p)+(1-v)*p = u*x+(1-u)*p by field_simp; ring,
    ← mul_assoc, abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hv), h x r hr] at H
  apply mul_left_cancel₀ he.ne'
  rw [abs_div, ← H, ← mul_assoc, mul_div_cancel₀ _ he.ne']

lemma contract (huv : |u| ≠ |v|) (h : Move f g u ((1-u)*p)) (k : Move f g v ((1-v)*p)) :
    ∃ t : ℝ, |t| < 1 ∧ Move f f t ((1-t)*p) := by
  rcases lt_or_gt_of_ne huv with hl | hl
  · exact ⟨u/v, by rw [abs_div]; exact (div_lt_one (abs_pos.mpr k.1)).mpr hl, loop h k⟩
  · exact ⟨v/u, by rw [abs_div]; exact (div_lt_one (abs_pos.mpr h.1)).mpr hl, loop k h⟩

lemma three (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h : Move f g u ((1-u)*p)) (k : Move f g v ((1-v)*p)) (j : Move f g w ((1-w)*p)) :
    ∃ t : ℝ, |t| < 1 ∧ Move f f t ((1-t)*p) := by
  by_cases h₁ : |u| = |v|
  · have h₂ : |u| ≠ |w| := by
      intro he
      exact hvw (neg_injective (((abs_eq_abs.mp h₁).resolve_left huv).symm.trans
        ((abs_eq_abs.mp he).resolve_left huw)))
    exact contract h₂ h j
  exact contract h₁ h k

lemma ratio_ne {x y : ℝ} (huv : u ≠ v) (hxy : x ≠ y)
    (hx : (u-x)/(v-x) ≠ 0) (hy : (u-y)/(v-y) ≠ 0) :
    (u-x)/(v-x) ≠ (u-y)/(v-y) := by
  intro he
  have e := (div_eq_div_iff (div_ne_zero_iff.mp hx).2 (div_ne_zero_iff.mp hy).2).mp he
  apply mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr hxy)
  linarith only [e]

lemma centered {x a b : ℝ} (huv : u ≠ v) (h : Move f g ((u-x)/(v-x)) ((a-b)/(v-x))) :
    Move f g ((u-x)/(v-x)) ((1-(u-x)/(v-x))*((b-a)/(u-v))) := by
  have h₁ := sub_ne_zero.mpr huv
  have h₂ := (div_ne_zero_iff.mp h.1).2
  rw [show (1-(u-x)/(v-x))*((b-a)/(u-v)) = (a-b)/(v-x) by field_simp; ring]
  exact h

lemma dilation {i : R} {l b : Line z} {x y w : ℝ} (ha : Align z)
    (hl : l.Active) (hb : b.Active) (hlb : l.role ≠ b.role) (hli : l.role ≠ i) (hbi : b.role ≠ i)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) (hx : Seen z i x) (hy : Seen z i y) (hw : Seen z i w) :
    ∃ t : ℝ, |t| < 1 ∧ Move l.θ l.θ t ((1-t)*l.inter b) := by
  have h := Line.ne hlb
  have proj (m : ℝ) (hm : Seen z i m) := centered h (ha l b hl hb i m hm hli hbi)
  have X := proj x hx
  have Y := proj y hy
  have W := proj w hw
  exact three (ratio_ne h hxy X.1 Y.1) (ratio_ne h hxw X.1 W.1) (ratio_ne h hyw Y.1 W.1) X Y W

lemma other : ∀ i j : R, ∃ k : R, i ≠ k ∧ j ≠ k := by decide

end MoveAux

open MoveAux in
theorem homogenize (ho : Opened z) (ha : Align z)
    (hs3 : ∃ i m m' m'', m ≠ m' ∧ m ≠ m'' ∧ m' ≠ m'' ∧ Seen z i m ∧ Seen z i m' ∧ Seen z i m'')
    (hs : ∀ i, ∃ m, Seen z i m) : Flat z := by
  obtain ⟨i,x,y,w,hxy,hxw,hyw,hx,hy,hw⟩ := hs3
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨k,hik,hjk⟩ := other i j
  obtain ⟨m,B,hB⟩ := hs j
  obtain ⟨l,hl,hlj,_⟩ := (hB 1 one_pos).witness
  obtain ⟨hf,hopen⟩ := ho l hl
  obtain ⟨b,b',hb,hb',hbk,hb'k,hne⟩ := hopen k (hlj.trans_ne hjk)
  have D (t : Line z) (ht : t.Active) (htk : t.role = k) :=
    dilation ha hl ht ((hlj.trans_ne hjk).trans_eq htk.symm) (hlj.trans_ne hji)
      (htk.trans_ne hik.symm) hxy hxw hyw hx hy hw
  obtain ⟨u,hu,h⟩ := D b hb hbk
  obtain ⟨v,hv,h'⟩ := D b' hb' hb'k
  have H := constant hf hne hu hv h h'
  intro t ht
  obtain ⟨k,htk,hlk⟩ := other t.role l.role
  obtain ⟨m,hm⟩ := hs k
  exact transfer H (ha t l ht hl k m hm htk hlk)

end Erdos104.H
