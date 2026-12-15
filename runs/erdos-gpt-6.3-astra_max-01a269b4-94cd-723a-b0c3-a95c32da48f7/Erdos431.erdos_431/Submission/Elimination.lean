import Submission.Vertical

/-! The one-coordinate elimination estimate. Each increase of degree in the
parameter cube costs only a polynomial in the old list bounds (with degree
exponential in the dimension). In particular there is no loss depending on
the actual sizes of the dilation parameters. -/

namespace Erdos431.Cube
noncomputable section
open Finset
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {K ι : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
  {a b d : ℕ} {W E : Finset K}

/-- A small family of shifts covering the whole group by translates of W-W. -/
theorem shifts (hW : W.Nonempty) :
    ∃ T : Finset K, #T * #W ≤ Fintype.card K ∧
      ∃ t u v : K → K, ∀ x : K, t x ∈ T ∧ u x ∈ W ∧ v x ∈ W ∧ x = t x + u x - v x := by
  classical
  let F (p : K × K) := p.1 + p.2
  let P (S : Finset K) := Set.InjOn F ↑(S ×ˢ W)
  have hne : (univ.filter P).Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image _ card hne
  have hp := (mem_filter.mp ht).2
  have hsub (x : K) : ∃ t ∈ T, ∃ u ∈ W, ∃ v ∈ W, x = t+u-v := by
    by_cases h : x ∈ T
    · obtain ⟨u,hu⟩ := hW
      exact ⟨x,h,u,hu,u,hu,by ring⟩
    by_contra! hc
    have hins : P (insert x T) := by
      rintro ⟨i,u⟩ h1 ⟨j,v⟩ h2 eq
      obtain ⟨hi,hu⟩ := mem_product.mp h1
      obtain ⟨hj,hv⟩ := mem_product.mp h2
      change i + u = j + v at eq
      dsimp only at hi hj hu hv
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with hj|hj
      · subst j; simp [add_left_cancel eq]
      · exact False.elim (hc j hj v hv u hu (eq_sub_iff_add_eq.mpr eq))
      · subst j; exact False.elim (hc i hi u hu v hv (eq_sub_iff_add_eq.mpr eq.symm))
      · exact hp (mem_product.mpr ⟨hi,hu⟩) (mem_product.mpr ⟨hj,hv⟩) eq
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,hins⟩)
    rw [card_insert_of_notMem h] at this; omega
  choose t ht u hu v hv he using hsub
  refine ⟨T,?_,t,u,v,fun x ↦ ⟨ht x,hu x,hv x,he x⟩⟩
  rw [← card_product, ← card_image_of_injOn hp]
  exact card_le_univ _

theorem Vertical.wsum {A : Vertex ι → K → K} (r : Finset ι)
    (hV : ∀ i, Vertical W (A i) a) :
    Vertical W (fun x ↦ coeff (fun i ↦ A i x) r) (a^(2^Fintype.card ι)) := by
  classical
  intro J _ e he D u hu z hz
  let f (y : K) (i : Vertex ι) := (walsh r i : K) * ∑ j, e j * A i (u y j)
  have h (i : Vertex ι) : Few D (fun y ↦ f y i) (a ^ (2*Fintype.card J+1)) :=
    ((hV i) e he D u hu z hz).comp (fun x ↦ walsh r i * x)
  have hh := few_sum (f := f) h
  rw [show Fintype.card (Vertex ι) = 2 ^ Fintype.card ι by simp [Vertex],
    ← pow_mul, mul_comm, pow_mul] at hh
  apply hh.congr
  intro y _
  simp only [f,coeff,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem Vertical.restrict {f : K → K} (hf : Vertical W f a) (he : E ⊆ W) :
    Vertical E f a := by
  intro J _ e hes D u hu z hz
  exact hf e hes _ _ (fun x hx j ↦ he (hu x hx j)) z hz

private theorem corr3 {f t u v X : K → K} (hf : Vertical W f a)
    (hX : ∀ y ∈ E, X y ∈ W) (hu : ∀ y ∈ E, u y ∈ W) (hv : ∀ y ∈ E, v y ∈ W)
    (he : ∀ y ∈ E, X y = t y + u y - v y) (ht : Few E t b) :
    Few E (fun y ↦ f (X y) - f (u y) + f (v y)) (b * a^7) := by
  let w : Fin 3 → K := ![1,-1,1]
  let r (y : K) : Fin 3 → K := ![X y,u y,v y]
  have h (y : K) : ∑ j, w j * r y j = X y - u y + v y := by
    simp [Fin.sum_univ_three,w,r]; ring
  have hh := hf.bound w (by intro j; fin_cases j <;> simp [w]) E r
    (by intro y hy j; fin_cases j <;> simp [r,hX y hy,hu y hy,hv y hy])
    (ht.congr (by intro y hy; rw [h,he y hy]; ring))
  norm_num at hh
  apply hh.congr
  intro y hy
  simp [Fin.sum_univ_three,w,r]; ring

private theorem bothSigns {J : Type} [Fintype J] {f : K → K} (hf : Vertical W f a)
    (e : J → K) (he : ∀ j, e j = 1 ∨ e j = -1) (u v : K → J → K)
    (hu : ∀ y ∈ E, ∀ i, u y i ∈ W) (hv : ∀ y ∈ E, ∀ i, v y i ∈ W)
    (hh : Few E (fun y ↦ ∑ i, e i * (u y i - v y i)) b) :
    Few E (fun y ↦ ∑ i, e i * (f (u y i) - f (v y i)))
      (b * a^(4*Fintype.card J+1)) := by
  let w (j : J × Bool) := if j.2 then e j.1 else -e j.1
  let r (y : K) (j : J × Bool) := if j.2 then u y j.1 else v y j.1
  have eq (g : K → K) (y : K) : ∑ j, w j * g (r y j) =
      ∑ i, e i * (g (u y i) - g (v y i)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ ↦ by simp [w,r]; ring
  have hh' := hf.bound w (by rintro ⟨j,d⟩; cases d <;> rcases he j with h|h <;> simp [w,h]) E r
    (by intro y hy; rintro ⟨j,d⟩; cases d <;> simp [r, hu y hy j, hv y hy j])
    (hh.congr (fun y _ ↦ (eq id y).symm))
  rw [show 2*Fintype.card (J × Bool)+1 = 4*Fintype.card J+1 by simp; ring] at hh'
  exact hh'.congr fun y _ ↦ eq f y

variable [NeZero (2:K)]

def tests (d : ℕ) (F : Vertex ι → K) (s : Finset ι) :=
  if d < #s then coeff F s else 0

theorem tests_eq {F G : Vertex ι → K} (h : tests d F = tests d G) :
    Low d (fun i ↦ F i - G i) := by
  intro s hs
  have he : coeff F s = coeff G s := by simpa [tests,hs] using congrFun h s
  unfold coeff at *
  simp [mul_sub,sum_sub_distrib,he]

def listBound (m a b : ℕ) : ℕ :=
  ((b*a^7)^m * (b^m * (a^m)^(4*m+1))^m)^m

theorem elimination {A : Vertex ι → K → K} {S : Vertex ι → Finset K}
    (hV : ∀ i, Vertical (S i) (A i) a) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw : W.Nonempty) (hsize : Fintype.card K ≤ b * #W)
    (hW : ∀ z ∈ W, (∀ i, z ∈ S i) ∧ Low d (fun i ↦ A i z))
    (p₀ z : K) (p : ι → K) (X : K → Vertex ι → K)
    (hX : ∀ y ∈ E, ∀ i, X y i ∈ S i)
    (hx : ∀ y ∈ E, ∀ i, X y i = z + (p₀ + ∑ j, if i j then p j else 0) * y) :
    Few E (fun y ↦ tests (d+1) (fun i ↦ A i (X y i)))
      (listBound (2^Fintype.card ι) a b) := by
  classical
  obtain ⟨T,ht,t,u,v,htuv⟩ := shifts hw
  let m := 2 ^ Fintype.card ι
  have hm : Fintype.card (Vertex ι) = m := by simp [Vertex,m]
  let U (y : K) (i : Vertex ι) := u (X y i)
  let V (y : K) (i : Vertex ι) := v (X y i)
  have hu (y : K) (_hy : y ∈ E) (i : Vertex ι) : U y i ∈ W := (htuv _).2.1
  have hv (y : K) (_hy : y ∈ E) (i : Vertex ι) : V y i ∈ W := (htuv _).2.2.1
  have hT (i : Vertex ι) : Few E (fun y ↦ t (X y i)) b :=
    Few.of_mem (S := T) (fun y _ ↦ (htuv _).1)
      (Nat.le_of_mul_le_mul_right (ht.trans hsize) (card_pos.mpr hw))
  let C (y : K) (i : Vertex ι) := A i (X y i) - A i (U y i) + A i (V y i)
  have hC (i : Vertex ι) : Few E (fun y ↦ C y i) (b*a^7) :=
    corr3 (f := A i) (u := fun y ↦ U y i) (v := fun y ↦ V y i) (hV i)
      (fun y hy ↦ hX y hy i) (fun y hy ↦ (hW _ (hu y hy i)).1 i)
      (fun y hy ↦ (hW _ (hv y hy i)).1 i) (fun y _ ↦ (htuv _).2.2.2) (hT i)
  have hcl : Few E C ((b*a^7)^m) := by rw [← hm]; exact few_pi hC
  let F (r : Finset ι) (x : K) := coeff (fun i ↦ A i x) r
  have hF (r : Finset ι) : Vertical W (F r) (a^m) :=
    Vertical.wsum (A := A) r fun i ↦ Vertical.restrict (hV i) (fun x h ↦ (hW x h).1 i)
  let B := b^m * (a^m)^(4*m+1)
  have hb' : 1 ≤ B := by unfold B; exact Nat.mul_pos (pow_pos hb _) (pow_pos (pow_pos ha _) _)
  unfold listBound
  change Few E _ (((b*a^7)^m * B^m)^m)
  conv => arg 3; arg 2; rw [show m = Fintype.card (Finset ι) by simp [m]]
  apply few_pi
  intro s
  by_cases hs : d+1 < #s
  · let e (r : Finset ι) (i : Vertex ι) := (walsh s i : K)*walsh r i
    let L (y : K) (r : Finset ι) := if #r ≤ d then
      ∑ i, e r i * (F r (U y i) - F r (V y i)) else 0
    have hL (r : Finset ι) : Few E (fun y ↦ L y r) B := by
      by_cases hr : #r ≤ d
      · simp only [L,if_pos hr]
        have hes (i : Vertex ι) : e r i = 1 ∨ e r i = -1 := by
          rcases walsh_sign (K := K) s i with h|h <;>
            rcases walsh_sign (K := K) r i with h'|h' <;> simp [e,h,h']
        have hh : Few E (fun y ↦ ∑ i, e r i * (U y i - V y i)) (b^m) := by
          have h0 : Few E (fun y i ↦ t (X y i)) (b^m) := by rw [← hm]; exact few_pi hT
          apply (h0.comp (fun g ↦ -(∑ i, e r i * g i))).congr
          intro y hy
          have h1 : ∑ i, e r i * X y i = 0 := by
            simp_rw [hx y hy]; exact horizontal (by omega) z y p₀ p
          have h2 (i : Vertex ι) : U y i - V y i = X y i - t (X y i) := by
            have hi := (htuv (X y i)).2.2.2
            unfold U V; linear_combination -hi
          simp_rw [h2, mul_sub, sum_sub_distrib, h1, zero_sub]
        have h := bothSigns (hF r) (e r) hes U V hu hv hh
        rwa [hm] at h
      · simp only [L,if_neg hr]; exact (few_const E (0:K)).mono hb'
    have hl : Few E (fun y ↦ ∑ r, L y r) (B^m) := by
      rw [show m = Fintype.card (Finset ι) by simp [m]]
      exact few_sum (f := L) hL
    let n := (2:K)^Fintype.card ι
    have hn : n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    apply ((hcl.pair hl).comp (fun g ↦ coeff g.1 s + g.2 / n)).congr
    intro y hy
    simp only [tests,if_pos hs]
    have he : ∑ r, L y r = ∑ i, walsh s i * (n * A i (U y i) - n * A i (V y i)) := by
      have hsL (r : Finset ι) :
          L y r = ∑ i, if #r ≤ d then
            e r i * (F r (U y i) - F r (V y i)) else 0 := by
        by_cases hr : #r ≤ d <;> simp [L,hr]
      simp_rw [hsL]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      unfold n
      rw [((hW _ (hu y hy i)).2.expand i),((hW _ (hv y hy i)).2.expand i),
        ← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun r _ ↦ by unfold e F; split <;> ring
    rw [he, sum_div]
    unfold coeff C
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    field_simp; ring
  · simp only [tests, if_neg hs]
    apply (few_const E (0:K)).mono
    exact Nat.mul_pos
      (pow_pos (Nat.mul_pos hb (pow_pos ha _)) _) (pow_pos hb' _)

end
end Erdos431.Cube
