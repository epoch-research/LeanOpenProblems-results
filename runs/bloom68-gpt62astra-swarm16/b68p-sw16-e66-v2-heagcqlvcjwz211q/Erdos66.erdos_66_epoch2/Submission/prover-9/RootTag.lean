import FormalConjecturesUtil

/-! # Symmetric color collisions on a fixed sum of curvature labels -/
namespace Erdos66.RootTag
open Finset
variable {F : Type*} [Field F] {I C : Type*}

def IsRoot (a b u v z : F) : Prop := a*z^2 + (u-a*z)^2/b = v

def Collision (H : F → C) (a b u v : F) : Prop :=
  ∃ z w, IsRoot a b u v z ∧ IsRoot a b u v w ∧ z ≠ w ∧ H z = H w

theorem root_iff {a b s u v z : F} (_ha : a ≠ 0) (hb : b ≠ 0)
    (hs : s ≠ 0) (hab : a+b=s) :
    IsRoot a b u v z ↔ a*(s*z-u)^2 = b*(s*v-u^2) := by
  have id : a*(s*z-u)^2 - b*(s*v-u^2) = s*b*(a*z^2 + (u-a*z)^2/b -v) := by
    subst s
    field_simp
    ring
  rw [IsRoot, ←sub_eq_zero (a := (_+_ : F)) (b := v), ←sub_eq_zero (a := a*_ ) (b := b*_), id]
  simp [hs,hb]

theorem not_collision_zero {H : F → C} {a b s u v : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hab : a+b=s) (hzero : s*v-u^2=0) :
    ¬Collision H a b u v := by
  intro ⟨z,w,hz,hw,hn,_⟩
  have eqsq {x} (hx : IsRoot a b u v x) : s*x-u=0 := by
    have hx' := (root_iff ha hb hs hab).mp hx
    simpa [hzero,ha] using hx'
  exact hn (mul_left_cancel₀ hs ((sub_eq_zero.mp (eqsq hz)).trans (sub_eq_zero.mp (eqsq hw)).symm))

theorem collision_witness {H : F → C} {a b s u v ν g : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hab : a+b=s)
    (hg : g ≠ 0) (hd : s*v - u^2 = ν*g^2) (h : Collision H a b u v) :
    ∃ t : F, a*t^2 = ν*b ∧ H (u/s+(g/s)*t) = H (u/s-(g/s)*t) := by
  obtain ⟨z,w,hz,hw,hne,hC⟩ := h
  have hz' := (root_iff ha hb hs hab).mp hz
  have hw' := (root_iff ha hb hs hab).mp hw
  obtain hz_eq | hz_eq := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha (hz'.trans hw'.symm))
  · exact False.elim (hne (mul_left_cancel₀ hs (sub_left_inj.mp hz_eq)))
  · refine ⟨(s*z-u)/g, ?_, ?_⟩
    · rw [div_pow, ←mul_div_assoc, hz', hd]
      field_simp
    · have e₁ : u/s+(g/s)*((s*z-u)/g)=z := by field_simp; ring
      have e₂ : u/s-(g/s)*((s*z-u)/g)=w := by rw [hz_eq]; field_simp; ring
      simpa only [e₁,e₂] using hC

theorem scale_inj {a a' b b' s ν t : F} (hs : s ≠ 0) (hν : ν ≠ 0)
    (hab : a+b=s) (ha'b' : a'+b'=s) (hr : a*t^2=ν*b) (hr' : a'*t^2=ν*b') : a=a' := by
  have hbr : b*a'=b'*a := mul_left_cancel₀ hν (by rw [←mul_assoc,←mul_assoc,←hr,←hr']; ring)
  exact mul_left_cancel₀ hs (by linear_combination a * (Eq.symm ha'b') - a' * (Eq.symm hab) - hbr)

theorem card_bad_le [DecidableEq F] (P : Finset I) (A B : I → F) (H : F → C)
    (s u v ν g : F) (hs : s ≠ 0) (hν : ν ≠ 0) (hg : g ≠ 0) (hd : s*v-u^2 = ν*g^2)
    (haba : ∀ i ∈ P, A i ≠ 0 ∧ B i ≠ 0 ∧ A i+B i = s) (hinj : Set.InjOn A P)
    (S : Finset F) (hS : ∀ i ∈ P, ∀ t : F, A i*t^2=ν*B i → t ∈ S ∨ -t ∈ S) :
    letI := Classical.propDecidable
    (P.filter (fun i ↦ Collision H (A i) (B i) u v)).card ≤
        (S.filter (fun t ↦ H (u/s+(g/s)*t) = H (u/s-(g/s)*t))).card := by
  classical
  let bad := P.filter (fun i ↦ Collision H (A i) (B i) u v)
  let lines := S.filter (fun t ↦ H (u/s+(g/s)*t) = H (u/s-(g/s)*t))
  have exists_t (i : I) (hi : i ∈ bad) : ∃ t ∈ lines, A i*t^2=ν*B i := by
    obtain ⟨hip,h⟩ := mem_filter.mp hi
    obtain ⟨ha,hb,hab⟩ := haba i hip
    obtain ⟨t,heq,hline⟩ := collision_witness ha hb hs hab hg hd h
    rcases hS i hip t heq with ht|ht
    · exact ⟨t,mem_filter.mpr ⟨ht,hline⟩,heq⟩
    · refine ⟨-t,mem_filter.mpr ⟨ht,?_⟩,by simpa using heq⟩
      simpa only [mul_neg,←sub_eq_add_neg,sub_neg_eq_add] using hline.symm
  choose f hf hrel using exists_t
  apply @card_le_card_of_injective _ _ bad lines (fun i ↦ ⟨f i i.2,hf i i.2⟩)
  intro i j heq
  have hf' : f i i.2 = f j j.2 := congrArg Subtype.val heq
  have hi := (mem_filter.mp i.2).1
  have hj := (mem_filter.mp j.2).1
  have ha : A i=A j := scale_inj hs hν (haba _ hi).2.2 (haba _ hj).2.2
        (hrel i i.2) (hf' ▸ hrel j j.2)
  exact Subtype.ext (hinj hi hj ha)

theorem choose_square_class [Fintype F] [DecidableEq F] {r d : F}
    (hr : ¬IsSquare r) (hd : d ≠ 0) :
    ∃ ν ∈ ({1, r} : Finset F), ∃ g : F, g ≠ 0 ∧ d=ν*g^2 := by
  classical
  by_cases h : IsSquare d
  · obtain ⟨g, hg⟩ := h.exists_sq
    exact ⟨1, by simp, g, by intro e; simp [e] at hg; exact hd hg, by simpa using hg⟩
  · have hrχ := quadraticChar_neg_one_iff_not_isSquare.mpr hr
    have hdχ := quadraticChar_neg_one_iff_not_isSquare.mpr h
    have hr₀ : r ≠ 0 := by rintro rfl; exact hr IsSquare.zero
    have hχ : quadraticChar F (d*r)=1 := by rw [map_mul, hdχ, hrχ]; norm_num
    have hsq := (quadraticChar_one_iff_isSquare (mul_ne_zero hd hr₀)).mp hχ
    obtain ⟨g,hg⟩ := hsq.exists_sq
    refine ⟨r, by simp, g/r, div_ne_zero (fun e ↦ ?_) hr₀, ?_⟩
    · rw [e,zero_pow (by decide)] at hg
      exact mul_ne_zero hd hr₀ hg
    · field_simp
      linear_combination hg

theorem collision_of_many [Fintype F] [DecidableEq F] {H : F → C} (k : C)
    {a b u v : F} (ha : a ≠ 0) (P : F → Prop) [DecidablePred P]
    (hP : ∀ x, P x → x^2/a+(u-x)^2/b=v ∧ H (x/a)=k)
    (hmany : 1 < (univ.filter P).card) : Collision H a b u v := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp hmany
  obtain ⟨hx',hkx⟩ := hP x (mem_filter.mp hx).2
  obtain ⟨hy',hky⟩ := hP y (mem_filter.mp hy).2
  have hroot (t : F) (ht : t^2/a+(u-t)^2/b=v) : IsRoot a b u v (t/a) := by
    unfold IsRoot
    convert ht using 1
    field_simp
  exact ⟨x/a,y/a,hroot x hx',hroot y hy', fun he ↦ hn ((div_left_inj' ha).mp he),
    hkx.trans hky.symm⟩

end Erdos66.RootTag
