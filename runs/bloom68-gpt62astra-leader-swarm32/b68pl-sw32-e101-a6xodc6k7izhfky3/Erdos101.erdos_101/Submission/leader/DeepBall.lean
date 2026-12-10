import FormalConjecturesUtil

/-! DeepBall. -/

namespace Erdos101.DeepBall
open Finset Matrix
open scoped BigOperators Classical WithZero
variable {F I : Type*} [Field F] [Fintype I] [Nonempty I]

noncomputable def box (v : Valuation F ℤᵐ⁰) (x : I → F) := univ.sup' univ_nonempty fun i ↦ v (x i)
lemma coord (v : Valuation F ℤᵐ⁰) (x : I → F) (i : I) : v (x i) ≤ box v x := le_sup' (fun j ↦ v (x j)) (mem_univ i)
lemma pivot (v : Valuation F ℤᵐ⁰) (x : I → F) : ∃ j, v (x j)=box v x := by
  obtain ⟨j,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun j ↦ v (x j)); exact ⟨j,h.symm⟩
lemma box_ne (v : Valuation F ℤᵐ⁰) {x : I → F} (hx : x≠0) : box v x ≠ 0 := by
  intro h; apply hx; ext i
  have hh := coord v x i; rw [h,nonpos_iff_eq_zero,Valuation.zero_iff] at hh; exact hh

def Near (v : Valuation F ℤᵐ⁰) (t : ℤᵐ⁰) (a b : I → F) : Prop :=
  ∀ i j, v (a i*b j - a j*b i) ≤ box v a * (t * box v b)

lemma pin_close (v : Valuation F ℤᵐ⁰) (t : ℤᵐ⁰) (ht : t<1) (a x : I → F) (ha : a≠0) (hx : x≠0)
    (i : I) (hi : v (a i)=box v a) (h : Near v t a x) :
    v (x i)=box v x ∧ ∀ j, v (x j - (a j/a i)*x i) ≤ t*v (x i) := by
  have hai : v (a i) ≠ 0 := hi.trans_ne (box_ne v ha)
  have hn : a i ≠ 0 := by simpa [Valuation.zero_iff] using hai
  have hsmall (j) : v (x j - (a j/a i)*x i) ≤ t*box v x := by
    apply (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hai)).mp
    rw [←map_mul, show a i*(x j - a j/a i *x i) = a i*x j - a j*x i by field_simp,hi]; exact h i j
  have hxi : v (x i)=box v x := by
    apply (coord v x i).eq_of_not_lt; intro h_lt
    obtain ⟨j,hj⟩ := pivot v x
    have h1 : v (x j-a j/a i*x i) < box v x := (hsmall j).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (box_ne v hx)) ht)
    have h2 : v (a j/a i*x i)<box v x := by
      rw [map_mul,map_div₀]; refine (mul_le_of_le_one_left' ?_).trans_lt h_lt
      exact (div_le_one₀ (zero_lt_iff.mpr hai)).mpr (hi ▸ coord v a j)
    apply (v.map_add_lt h1 h2).ne
    rw [sub_add_cancel,hj]
  exact ⟨hxi,fun j ↦ hxi ▸ hsmall j⟩

lemma near_of_close (v : Valuation F ℤᵐ⁰) (t : ℤᵐ⁰) (a x : I → F) (i : I)
    (h : ∀ j, v (x j - (a j/a i)*x i) ≤ t*v (x i)) : Near v t a x := by
  intro j l
  rw [show a j*x l-a l*x j = a j*(x l-a l/a i*x i)-a l*(x j-a j/a i*x i) by ring]
  apply v.map_sub_le <;> rw [map_mul]
  · exact mul_le_mul' (coord v a j) ((h l).trans (mul_le_mul' le_rfl (coord v x i)))
  · exact mul_le_mul' (coord v a l) ((h j).trans (mul_le_mul' le_rfl (coord v x i)))

noncomputable def pin {I : Type*} [Fintype I] (i : I) (s : F) (a : I → F) : Matrix I I F :=
  1 + Matrix.of (fun j l ↦ if l=i then (if j=i then s-1 else -(a j/a i)) else 0)

omit [Nonempty I] in
lemma pin_apply (i : I) (s : F) (a x : I → F) (j : I) :
    ((pin i s a)*ᵥ x) j = if j=i then s*x i else x j - (a j/a i)*x i := by
  classical
  rw [pin,Matrix.add_mulVec,Matrix.one_mulVec]
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
  by_cases hj : j=i <;> simp [hj] <;> ring

omit [Nonempty I] in
lemma pin_isUnit (i : I) (s : F) (hs : s≠0) (a : I → F) : IsUnit (pin i s a) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp; intro x y h
  have hi := congrFun h i
  simp [pin_apply,hs] at hi
  ext j; have hj := congrFun h j; by_cases he : j=i
  · exact he ▸ hi
  · simpa only [pin_apply,if_neg he,hi,sub_left_inj] using hj

theorem ball_mask (v : Valuation F ℤᵐ⁰) (s : F) (hs : s≠0) (hs' : v s < 1) (a : I → F) (ha : a≠0) :
    ∃ (G : (Matrix I I F)ˣ) (i : I), ∀ x : I → F, x ≠ 0 →
      (Near v (v s) a x ↔ v ((G.val*ᵥx) i) = box v (G.val*ᵥx)) := by
  classical
  obtain ⟨i,hi⟩ := pivot v a
  refine ⟨(pin_isUnit i s hs a).unit,i,?_⟩; intro x hx
  rw [IsUnit.unit_spec]
  have hi' : v (((pin i s a)*ᵥx) i) = v s * v (x i) := by simp [pin_apply]
  constructor
  · intro h
    obtain ⟨_,hc⟩ := pin_close v (v s) hs' a x ha hx i hi h
    apply (coord ..).antisymm
    apply sup'_le _ _; intro j _
    by_cases hj : j=i
    · rw [hj]
    · rw [hi',pin_apply,if_neg hj]; exact hc j
  · intro he
    apply near_of_close v (v s) a x i
    intro j; by_cases hj : j=i
    · have hai : a i ≠ 0 := by exact fun h ↦ box_ne v ha (hi.symm.trans (by simp [h]))
      simp [hj,hai]
    · have hb := (coord v ((pin i s a)*ᵥx) j).trans_eq (he.symm.trans hi')
      simpa only [pin_apply,if_neg hj] using hb


lemma Near.refl (v : Valuation F ℤᵐ⁰) (t : ℤᵐ⁰) (a : I → F) : Near v t a a := by
  intro i j; rw [mul_comm (a i),sub_self,v.map_zero]; exact zero_le
lemma Near.symm {v : Valuation F ℤᵐ⁰} {t : ℤᵐ⁰} {a b : I → F} (hab : Near v t a b) : Near v t b a := by
  intro i j
  rw [mul_comm (b i),mul_comm (b j)]; exact (hab j i).trans_eq (by ac_rfl)
lemma Near.trans {v : Valuation F ℤᵐ⁰} {t : ℤᵐ⁰} {a b c : I → F} (hab : Near v t a b) (hbc : Near v t b c) (hb : b≠0) : Near v t a c := by
  obtain ⟨i,hi⟩ := pivot v b
  intro j l
  apply (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (hi.trans_ne (box_ne v hb)))).mp
  rw [←map_mul,show b i*(a j*c l-a l*c j)=a j*(b i*c l-b l*c i)-a l*(b i*c j-b j*c i)+c i*(a j*b l-a l*b j) by ring,hi]
  apply v.map_add_le
  · apply v.map_sub_le
    · rw [map_mul]; exact (mul_le_mul' (coord v a j) (hbc i l)).trans_eq (by ac_rfl)
    · rw [map_mul]; exact (mul_le_mul' (coord v a l) (hbc i j)).trans_eq (by ac_rfl)
  · rw [map_mul]; exact (mul_le_mul' (coord v c i) (hab j l)).trans_eq (by ac_rfl)

omit [Fintype I] [Nonempty I] in
def wedge (a b : I → F) : I × I → F := fun p ↦ a p.1*b p.2-a p.2*b p.1

lemma near_iff (v : Valuation F ℤᵐ⁰) (t : ℤᵐ⁰) (a b : I → F) :
    Near v t a b ↔ box v (wedge a b) ≤ box v a * (t*box v b) := by
  constructor
  · intro h; apply Finset.sup'_le _ _; intro u _; exact h u.1 u.2
  · intro h i j; exact (coord v (wedge a b) (i,j)).trans h
lemma near_one (v : Valuation F ℤᵐ⁰) (a b : I → F) : Near v 1 a b := by
  intro i j; rw [one_mul]; apply v.map_sub_le <;> rw [map_mul]
  · exact mul_le_mul' (coord v a i) (coord v b j)
  · exact mul_le_mul' (coord v a j) (coord v b i)

noncomputable def contact (v : Valuation F ℤᵐ⁰) (a b : I → F) : ℤ :=
  (box v a).log + (box v b).log - (box v (wedge a b)).log

lemma contact_iff (v : Valuation F ℤᵐ⁰) (a b : I → F) (ha : a≠0) (hb : b≠0) (hw : wedge a b≠0) (l : ℤ) :
    l ≤ contact v a b ↔ Near v (WithZero.exp (-l)) a b := by
  rw [near_iff,←WithZero.log_le_log (box_ne v hw) (mul_ne_zero (box_ne v ha) (mul_ne_zero WithZero.exp_ne_zero (box_ne v hb)))]
  rw [WithZero.log_mul (box_ne v ha) (mul_ne_zero WithZero.exp_ne_zero (box_ne v hb)),WithZero.log_mul WithZero.exp_ne_zero (box_ne v hb),WithZero.log_exp,contact]; omega

lemma contact_nonneg (v : Valuation F ℤᵐ⁰) (a b : I → F) (ha : a≠0) (hb : b≠0) (hw : wedge a b≠0) : 0 ≤ contact v a b := by
  rw [contact_iff v a b ha hb hw 0]; simpa only [neg_zero,WithZero.exp_zero] using near_one v a b

lemma box_scale (v : Valuation F ℤᵐ⁰) (s : F) (x : I → F) : box v (s • x) = v s * box v x := by
  obtain ⟨i,hi⟩ := pivot v x
  apply le_antisymm
  · apply Finset.sup'_le _ _; intro j _; rw [Pi.smul_apply,smul_eq_mul,map_mul]; exact mul_le_mul' le_rfl (coord v x j)
  · rw [←hi,←map_mul]; exact coord v (s • x) i

lemma arrow (v : Valuation F ℤᵐ⁰) (a b c : I → F) (g h : F) (hg : g≠0)
    (rel : a = g • b + h • c) (hbc : wedge b c≠0) :
    contact v a c - contact v b c = (box v a).log - (box v b).log - (v g).log := by
  have he : wedge a c = g • wedge b c := by ext ⟨i,j⟩; simp [wedge,rel]; ring
  have hvg : v g≠0 := by simpa only [ne_eq,Valuation.zero_iff] using hg
  simp only [contact,he,box_scale,WithZero.log_mul hvg (box_ne v hbc)]; ring

end Erdos101.DeepBall
