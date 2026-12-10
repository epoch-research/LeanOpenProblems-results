import FormalConjecturesUtil

/-! # Specializing low-rank constraints to an ordinary planar frame

All named site coordinates belong to a regular coordinate ring `R`. A nonzero linear
relation among their lifted rows in an extension field need not have coefficients in
`R`, or regular coefficients at the ordinary point. Nevertheless some nonzero relation
survives at every ordinary specialization: eliminate pivot columns using only pivots
that are nonzero at the ordinary point.
-/

namespace Erdos104.SnapshotForms

variable {R L F I : Type*} [CommRing R] [Field L] [Field F]

/-- Semicontinuity of linear relations, allowing infinitely many tests and arbitrary
    (including singular) proper snapshots. No finite presentation hypothesis. -/
theorem specialize (f : R →+* L) (g : R →+* F) (hf : Function.Injective f) {d : ℕ}
    (x : I → Fin d → R) (c : Fin d → L) (hc : c ≠ 0)
    (h : ∀ i, ∑ j, f (x i j)*c j = 0) :
    ∃ c' : Fin d → F, c' ≠ 0 ∧ ∀ i, ∑ j, g (x i j)*c' j = 0 := by
  classical
  induction d with
  | zero => exact (hc (Subsingleton.elim _ _)).elim
  | succ d ih =>
    by_cases hz : ∀ i, g (x i 0) = 0
    · refine ⟨Fin.cons 1 (fun _ ↦ 0), ?_, ?_⟩
      · exact fun hc ↦ one_ne_zero (congrFun hc 0)
      · intro i
        simp [Fin.sum_univ_succ, hz]
    · obtain ⟨i0, hi0⟩ := not_forall.mp hz
      have hr : x i0 0 ≠ 0 := fun hx ↦ hi0 (by rw [hx,map_zero])
      have hl : f (x i0 0) ≠ 0 := fun hx ↦ hr (hf (hx.trans (map_zero _).symm))
      let t (j : Fin d) := c j.succ
      let b (i : I) (j : Fin d) := x i0 0 * x i j.succ - x i 0 * x i0 j.succ
      have ht : t ≠ 0 := by
        intro hx
        have h0 := h i0
        rw [Fin.sum_univ_succ] at h0
        have he : ∀ j : Fin d, c j.succ = 0 := fun j ↦ congrFun hx j
        simp only [he,mul_zero,Finset.sum_const_zero,add_zero] at h0
        apply hc
        funext i
        exact Fin.cases (mul_eq_zero.mp h0 |>.resolve_left hl) he i
      have hb : ∀ i, ∑ j, f (b i j)*t j = 0 := by
        intro i
        simp only [b,t,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
        have ha := h i
        have hd := h i0
        rw [Fin.sum_univ_succ] at ha hd
        linear_combination f (x i0 0) * ha - f (x i 0) * hd
      obtain ⟨t',ht',hb'⟩ := ih b t ht hb
      let s := ∑ j : Fin d, g (x i0 j.succ)*t' j
      refine ⟨Fin.cons (-s / g (x i0 0)) t',?_,?_⟩
      · intro he
        exact ht' <| funext (fun j ↦ congrFun he j.succ)
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        have hv := hb' i
        simp only [b,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at hv
        dsimp [s]
        field_simp
        linear_combination hv

/-- Coefficient order is `zw,z,w,1`, as in `MarkLimit.quad`. -/
def form {K : Type*} [CommRing K] (c : Fin 4 → K) (z w : K) :=
  c 0*z*w + c 1*z + c 2*w + c 3

/-- Specialization without extending the snapshot map to a field homomorphism
    on the field of definition of the generic form. -/
theorem specialize_form (f : R →+* L) (g : R →+* F) (hf : Function.Injective f)
    (z w : I → R) (c : Fin 4 → L) (hc : c ≠ 0) (h : ∀ i, form c (f (z i)) (f (w i)) = 0) :
    ∃ c' : Fin 4 → F, c' ≠ 0 ∧ ∀ i, form c' (g (z i)) (g (w i)) = 0 := by
  let A (i : I) := ![z i * w i, z i, w i, 1]
  obtain ⟨c',hc',h'⟩ := specialize f g hf A c hc (fun i ↦ by
    simpa only [A,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_fin_one,Matrix.head_cons,Matrix.tail_cons,map_mul,map_one,one_mul,
      mul_comm,mul_left_comm,mul_assoc,form,add_assoc] using h i)
  refine ⟨c',hc',fun i ↦ ?_⟩
  simpa only [A,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_fin_one,Matrix.head_cons,Matrix.tail_cons,map_mul,map_one,one_mul,
      mul_comm,mul_left_comm,mul_assoc,form,add_assoc] using h' i

open Complex
open scoped ComplexConjugate

/-- A circle (allowing radius zero) or a real affine line. -/
def Supported (p : I → ℂ) : Prop :=
  (∃ q : ℂ, ∃ r : ℝ, 0 ≤ r ∧ ∀ i, dist (p i) q = r) ∨
    (∃ b c d : ℝ, (b ≠ 0 ∨ c ≠ 0) ∧ ∀ i, b*(p i).re+c*(p i).im+d=0)

private theorem support_real (p : I → ℂ) (a b c d : ℝ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (h : ∀ i, a*((p i).re^2+(p i).im^2)+b*(p i).re+c*(p i).im+d=0) : Supported p := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => exact Or.inl ⟨0,0,le_rfl,fun i ↦ isEmptyElim i⟩
  | inr he =>
    let j : I := Classical.ofNonempty
    by_cases ha : a = 0
    · subst a
      right
      refine ⟨b,c,d,?_,fun i ↦ by simpa using h i⟩
      rcases hn with h'|h'|h'|h'
      · contradiction
      · exact Or.inl h'
      · exact Or.inr h'
      · contrapose! h'
        simpa [h'.1,h'.2] using h j
    · left
      let q : ℂ := ⟨-b/(2*a),-c/(2*a)⟩
      refine ⟨q,dist (p j) q,dist_nonneg,fun i ↦ ?_⟩
      have hsq : dist (p i) q ^2 = dist (p j) q ^2 := by
        simp only [dist_eq_norm, Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,q]
        field_simp
        linear_combination 4*a*(h i - h j)
      nlinarith [dist_nonneg (x := p i) (y := q), dist_nonneg (x := p j) (y := q)]

/-- A possibly nonreal, non-Hermitian bilinear form on `(z,conj z)` still gives a
    genuine generalized real circle through all of the sites. -/
theorem support_form (p : I → ℂ) (c : Fin 4 → ℂ) (hc : c ≠ 0)
    (h : ∀ i, form c (p i) (conj (p i)) = 0) : Supported p := by
  let a := c 0
  let b := c 1
  let d := c 2
  let e := c 3
  have h₁ (i : I) : a.re*((p i).re^2+(p i).im^2)+(b.re+d.re)*(p i).re+
      (d.im-b.im)*(p i).im+e.re=0 := by
    have hv := congrArg Complex.re (h i)
    simp only [form,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.zero_re] at hv
    dsimp [a,b,d,e]; linarith only [hv]
  have h₂ (i : I) : a.im*((p i).re^2+(p i).im^2)+(b.im+d.im)*(p i).re+
      (b.re-d.re)*(p i).im+e.im=0 := by
    have hv := congrArg Complex.im (h i)
    simp only [form,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.zero_im] at hv
    dsimp [a,b,d,e]; linarith only [hv]
  by_cases hr : a.re ≠ 0 ∨ b.re+d.re ≠ 0 ∨ d.im-b.im ≠ 0 ∨ e.re ≠ 0
  · exact support_real p _ _ _ _ hr h₁
  · apply support_real p _ _ _ _ ?_ h₂
    by_contra! hi
    push Not at hr
    apply hc
    have ha : a=0 := Complex.ext hr.1 hi.1
    have hb : b=0 := Complex.ext (by dsimp; linarith only [hr.2.1,hi.2.2.1])
      (by dsimp; linarith only [hr.2.2.1,hi.2.1])
    have hd : d=0 := Complex.ext (by dsimp; linarith only [hr.2.1,hi.2.2.1])
      (by dsimp; linarith only [hr.2.2.1,hi.2.1])
    have he : e=0 := Complex.ext hr.2.2.2 hi.2.2.2
    funext i
    fin_cases i <;> assumption

/-- End-to-end: generic common support implies actual circle/line support of the
    chosen ordinary sites, even if the generic coefficients have poles at the frame. -/
theorem support_snapshot (f : R →+* L) (g : R →+* ℂ) (hf : Function.Injective f)
    (z w : I → R) (c : Fin 4 → L) (hc : c ≠ 0) (h : ∀ i, form c (f (z i)) (f (w i)) = 0)
    (ordinary : ∀ i, g (w i) = conj (g (z i))) : Supported (g ∘ z) := by
  obtain ⟨r,hr,he⟩ := specialize_form f g hf z w c hc h
  apply support_form _ r hr
  intro i
  change form r (g (z i)) (conj (g (z i))) = 0
  rw [← ordinary]
  exact he i

end Erdos104.SnapshotForms
