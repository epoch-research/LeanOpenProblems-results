import Submission.GaugeDiagram
import Submission.HeightCut

/-! # Two high chord roles in a single actual marked triple -/

namespace Erdos104.TwoHigh
open GaugeLayer Finset
variable {F I E : Type*} [Field F] (D : Diagram F I E) {h : F → ℤ}

/-- Raw ratios are taken from the three actual spokes of a single marked circle. -/
abbrev raw (e : E) (a b : Fin 3) := D.u e a / D.u e b

lemma raw_ne (e : E) (a b : Fin 3) : raw D e a b ≠ 0 := div_ne_zero (D.u_ne e a) (D.u_ne e b)

lemma chord_raw (e : E) (a b : Fin 3) :
    D.chord (D.site e a) (D.site e b) = 2 - raw D e a b - (raw D e a b)⁻¹ := by
  have wi (i : Fin 3) : D.w (D.site e i) - D.W e = (D.u e i)⁻¹ :=
    eq_inv_of_mul_eq_one_right (D.inc e i)
  have hd : (D.z (D.site e a) - D.z (D.site e b)) = D.u e a - D.u e b := by unfold Diagram.u; ring
  have hw : (D.w (D.site e a) - D.w (D.site e b)) = (D.u e a)⁻¹ - (D.u e b)⁻¹ := by
    rw [←wi,←wi]; ring
  rw [Diagram.chord,hd,hw]
  change _ = 2-D.u e a/D.u e b-(D.u e a/D.u e b)⁻¹
  field_simp [D.u_ne e a, D.u_ne e b]; ring

lemma chord_bounds (rh : HeightCut.Rules h) (u : F) (hu : u≠0) :
    h u ≤ h (2-u-u⁻¹) ∧ h (2-u-u⁻¹) ≤ 2*h u := by
  have two : h 2 = 0 := by
    have hb := rh.add_le 1 1
    rw [one_add_one_eq_two,rh.one_eq] at hb
    exact le_antisymm (by simpa using hb) (rh.nonneg _)
  have sub (x y : F) : h (x-y) ≤ h x + h y := by
    simpa [sub_eq_add_neg, rh.neg_eq] using rh.add_le x (-y)
  have eqn : u^2 = (2 - (2-u-u⁻¹))*u - 1 := by field_simp; ring
  have hsq := sub ((2-(2-u-u⁻¹))*u) 1
  rw [←eqn,rh.sq_eq,two_nsmul,rh.one_eq] at hsq
  have hm := rh.mul_le (2-(2-u-u⁻¹)) u
  have hsub := sub 2 (2-u-u⁻¹)
  have ha := sub 2 u
  have hb := sub (2-u) u⁻¹
  rw [two] at ha hsub
  rw [rh.inv_eq] at hb
  omega

/-- `High` only refers to the geometrically intrinsic chord, not a choice of its root. -/
def High (h : F → ℤ) (H : ℤ) (R : ℕ) (e : E) (a b : Fin 3) : Prop :=
  H < (R : ℤ)*h (D.chord (D.site e a) (D.site e b))

lemma swap {e : E} {a b : Fin 3} {H : ℤ} {R : ℕ} (hg : High D h H R e a b) :
    High D h H R e b a := by
  unfold High Diagram.chord at *
  rwa [show (D.z (D.site e b) - D.z (D.site e a)) * (D.w (D.site e b) - D.w (D.site e a)) =
      (D.z (D.site e a) - D.z (D.site e b)) * (D.w (D.site e a) - D.w (D.site e b)) by ring]

lemma scale (rh : HeightCut.Rules h) {e : E} {a b : Fin 3} {H : ℤ} {R S : ℕ}
    (hg : High D h H R e a b) (hrs : R ≤ S) : High D h H S e a b :=
  hg.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) (rh.nonneg _))

lemma second (rh : HeightCut.Rules h) {e : E} {a b : Fin 3} (c : Fin 3) {H : ℤ} {R : ℕ}
    (hg : High D h H R e a b) : High D h H (4*R) e a c ∨ High D h H (4*R) e b c := by
  let x (i j : Fin 3) := h (D.chord (D.site e i) (D.site e j))
  have hb (i j : Fin 3) : h (raw D e i j) ≤ x i j ∧ x i j ≤ 2*h (raw D e i j) := by
    dsimp [x]; rw [chord_raw]; exact chord_bounds rh _ (raw_ne D e i j)
  have eqn : raw D e a b = raw D e a c * (raw D e b c)⁻¹ := by
    unfold raw; field_simp [D.u_ne e a, D.u_ne e b, D.u_ne e c]
  have hs := rh.mul_le (raw D e a c) (raw D e b c)⁻¹
  rw [←eqn,rh.inv_eq] at hs
  change H < (R : ℤ)*x a b at hg
  change H < ((4*R:ℕ):ℤ)*x a c ∨ H < ((4*R:ℕ):ℤ)*x b c
  push_cast
  rcases le_total (x a c) (x b c) with hle | hle
  · right
    have hb' : x a b ≤ 4*x b c := by linarith only [(hb a b).2,hs,(hb a c).1,(hb b c).1,hle]
    exact hg.trans_le (by simpa [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg R : (0:ℤ) ≤ R))
  · left
    have hb' : x a b ≤ 4*x a c := by linarith only [(hb a b).2,hs,(hb a c).1,(hb b c).1,hle]
    exact hg.trans_le (by simpa [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg R : (0:ℤ) ≤ R))

lemma three (rh : HeightCut.Rules h) {e : E} {H : ℤ} {R : ℕ}
    (hg : ∃ a b, a≠b ∧ High D h H R e a b) :
    ∃ a b c : Fin 3, a≠b ∧ a≠c ∧ b≠c ∧ High D h H (4*R) e a b ∧ High D h H (4*R) e a c := by
  obtain ⟨a,b,hab,hh⟩ := hg
  have hc : ∃ c : Fin 3, a≠c ∧ b≠c := by
    exact (by decide : ∀ a b : Fin 3, a≠b → ∃ c : Fin 3, a≠c ∧ b≠c) a b hab
  obtain ⟨c,hac,hbc⟩ := hc
  have hab' := scale D rh hh (show R ≤ 4*R by omega)
  rcases second D rh c hh with ha | hb
  · exact ⟨a,b,c,hab,hac,hbc,hab',ha⟩
  · exact ⟨b,a,c,hab.symm,hbc,hac,swap D hab',hb⟩

/-- Choose fixed high roles on an actual subroster of at least `1/27` of the marks. -/
theorem fix_roles (rh : HeightCut.Rules h) {H : ℤ} {R : ℕ} (J : Finset E) (hJ : J.Nonempty)
    (hg : ∀e∈J, ∃ a b, a≠b ∧ High D h H R e a b) : ∃ a b c : Fin 3, ∃ B ⊆ J,
      a≠b ∧ a≠c ∧ b≠c ∧ J.card ≤ 27*B.card ∧
      ∀e∈B, High D h H (4*R) e a b ∧ High D h H (4*R) e a c := by
  classical
  choose! a b c h using fun e he ↦ three D rh (hg e he)
  let f e : Fin 3 × Fin 3 × Fin 3 := (a e,b e,c e)
  let fiber t := J.filter (fun e ↦ f e = t)
  obtain ⟨⟨x,y,z⟩,ht,hmax⟩ := (J.image f).exists_max_image (fun t ↦ (fiber t).card) (hJ.image f)
  obtain ⟨e,he,het⟩ := mem_image.mp ht
  have vals {e : E} (g : f e = (x,y,z)) : a e = x ∧ b e = y ∧ c e = z := Prod.mk_inj.mp g |>.imp_right Prod.mk_inj.mp
  obtain ⟨hx,hy,hz⟩ := vals het
  obtain ⟨h1,h2,h3,-,-⟩ := h e he
  refine ⟨x,y,z,fiber (x,y,z),filter_subset _ _,hx ▸ hy ▸ h1,hx ▸ hz ▸ h2,hy ▸ hz ▸ h3,?_,?_⟩
  · have hc := J.card_le_mul_card_image (fiber (x,y,z)).card (f:=f) hmax
    have hc' : (J.image f).card ≤ 27 := by simpa using (J.image f).card_le_univ
    exact hc.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (fiber (x,y,z)).card hc')
  · intro j hj
    obtain ⟨hj',ht'⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂,h₃⟩ := vals ht'
    simpa [h₁,h₂,h₃] using (h j hj').2.2.2

end Erdos104.TwoHigh
