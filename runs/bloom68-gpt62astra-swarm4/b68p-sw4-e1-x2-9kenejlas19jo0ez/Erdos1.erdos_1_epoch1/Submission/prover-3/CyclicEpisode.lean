import Mathlib

/-! A cyclic group with an explicit balanced-ternary-free list of labels.
Only elementary arithmetic of a recursively composed dyadic episode is used. -/
namespace E1Episode

private def load {I : Type} [Fintype I] (w z : I → ℤ) : ℤ := ∑ i, w i * z i

private structure Episode (I : Type) [Fintype I] where
  B : ℤ
  U : ℤ
  w : I → ℤ
  dim_pos : 0 < Fintype.card I
  scale : B = 2 ^ Fintype.card I
  evenB : Even B
  oddU : Odd U
  Upos : 0 < U
  UB : U < B
  barrier : ∀ (h o : ℤ) (z : I → ℤ), (∀ i, |z i| ≤ 1) → 0 ≤ h →
    B * o = U * h + load w z →
      0 ≤ o ∧ o ≤ h ∧ (h = 0 → ∀ i, z i = 0) ∧ (o = h → ∑ i, z i = h)

private def base : Episode Unit where
  B := 2
  U := 1
  w := fun _ ↦ 1
  dim_pos := by simp
  scale := by simp
  evenB := by decide
  oddU := by decide
  Upos := by decide
  UB := by decide
  barrier := by
    intro h o z hz hh heq
    simp [load] at heq ⊢
    have hab := abs_le.mp (hz PUnit.unit)
    refine ⟨by omega, by omega, ?_, by omega⟩
    intro h0 i
    cases i
    omega

private lemma split_integral (B U h o a x y : ℤ) (hb : 0 < B) (he : Even B) (hu : Odd U)
    (hc : IsCoprime B U)
    (eq : (2*B^2)*o = (B^2+U^2)*h + ((B^2-U^2)*a+2*U*x+2*B*y)) :
    ∃ j v : ℤ, h = 2*j+a ∧ B*v = U*j+x ∧ B*(o-j-a) = U*v+y := by
  have hm := congrArg (fun q : ℤ ↦ (q : ZMod 2)) eq
  push_cast at hm
  have ht : (2 : ZMod 2) = 0 := by decide
  simp [he.intCast_zmod_two, hu.intCast_zmod_two, ht] at hm
  have hden : (2:ℤ) ∣ h-a := (ZMod.intCast_zmod_eq_zero_iff_dvd (h-a) 2).mp (by
    push_cast
    linear_combination -hm - (a:ZMod 2) * ht)
  rcases hden with ⟨j,hj⟩
  have e2 : B^2*(o-j-a) = U*(U*j+x)+B*y := by
    rw [show h = 2*j+a by omega] at eq
    linarith only [eq]
  have dvd : B ∣ U*(U*j+x) := ⟨B*(o-j-a)-y, by linear_combination -e2⟩
  obtain ⟨v,hv⟩ := hc.dvd_of_dvd_mul_left dvd
  refine ⟨j,v,by omega, hv.symm, ?_⟩
  apply mul_left_cancel₀ hb.ne'
  rw [hv] at e2
  linear_combination e2

private def advance {I : Type} [Fintype I] (e : Episode I) : Episode (Unit ⊕ (I ⊕ I)) where
  B := 2*e.B^2
  U := e.B^2+e.U^2
  w := Sum.elim (fun _ ↦ e.B^2-e.U^2)
    (Sum.elim (fun i ↦ 2*e.U*e.w i) (fun i ↦ 2*e.B*e.w i))
  dim_pos := by simp
  scale := by
    simp only [Fintype.card_sum, Fintype.card_unique, pow_add, pow_one, e.scale]
    ring
  evenB := ⟨e.B^2, by ring⟩
  oddU := (e.evenB.pow_of_ne_zero (by decide : 2 ≠ 0)).add_odd (e.oddU.pow (n := 2))
  Upos := by nlinarith [e.Upos, e.UB, sq_nonneg e.U, sq_nonneg (e.B-1)]
  UB := by nlinarith [mul_pos (sub_pos.mpr e.UB) (show 0 < e.B+e.U by linarith [e.Upos, e.UB])]
  barrier := by
    classical
    intro h o z hz hh heq
    let a := z (Sum.inl ())
    let x (i:I) := z (.inr (.inl i))
    let y (i:I) := z (.inr (.inr i))
    have H : (2*e.B^2)*o = (e.B^2+e.U^2)*h +
        ((e.B^2-e.U^2)*a + 2*e.U*load e.w x + 2*e.B*load e.w y) := by
      simpa [load, Fintype.sum_sum_type, a, x, y, Finset.mul_sum, mul_assoc, add_assoc] using heq
    have cop : IsCoprime (2:ℤ) e.U := by
      obtain ⟨s,hs⟩ := e.oddU
      exact ⟨-s,1,by rw [hs]; ring⟩
    have hcop : IsCoprime e.B e.U := e.scale ▸ cop.pow_left
    obtain ⟨j,v,hj,hv,hs⟩ := split_integral _ _ _ _ _ _ _
      (lt_trans e.Upos e.UB) e.evenB e.oddU hcop H
    have ha := abs_le.mp (hz (.inl ()))
    change -1 ≤ a ∧ a ≤ 1 at ha
    have hj0 : 0 ≤ j := by omega
    have hk0 : 0 ≤ j+a := by omega
    obtain ⟨hv0,hvj,zx,gx⟩ := e.barrier j v x (fun i ↦ hz (.inr (.inl i))) hj0 hv
    obtain ⟨ht0,htv,zy,gy⟩ := e.barrier v (o-j-a) y (fun i ↦ hz (.inr (.inr i))) hv0 hs
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h0 i
      cases i with
      | inl u => cases u; change a=0; omega
      | inr i => cases i with
                 | inl l => exact zx (by omega) l
                 | inr l => exact zy (by omega) l
    · intro oh
      have sx := gx (by omega)
      have sy := gy (by omega)
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      change a + ((∑ i, x i) + ∑ i, y i) = h
      omega

private theorem exist_episodes (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (e : Episode I), (k+4:ℤ)*(e.B-e.U) ≤ 2*e.B := by
  induction k with
  | zero => exact ⟨Unit, inferInstance, base, by decide⟩
  | succ k ih =>
    obtain ⟨I,iI,e,H⟩ := ih
    let := iI
    refine ⟨Unit ⊕ (I ⊕ I),inferInstance,advance e,?_⟩
    change _ * (2*e.B^2-(e.B^2+e.U^2)) ≤ 2*(2*e.B^2)
    push_cast
    have hin := mul_le_mul_of_nonneg_right H (show 0 ≤ e.B+e.U by linarith [e.UB,e.Upos])
    nlinarith only [hin, sq_nonneg (e.B-e.U)]

private theorem balanced {I : Type} [Fintype I] (e : Episode I) (z : I → ℤ)
    (hz : ∀ i, |z i| ≤ 1) (hb : ∑ i, z i = 0) (hdiv : (e.B-e.U) ∣ load e.w z) : z = 0 := by
  obtain ⟨t,ht⟩ := hdiv
  have he : e.B*t = e.U*t+load e.w z := by rw [ht]; ring
  by_cases ht0 : 0 ≤ t
  · obtain ⟨_,_,h0,h1⟩ := e.barrier t t z hz ht0 he
    have t0 := (h1 rfl).symm.trans hb
    exact funext (h0 t0)
  · let zz : I → ℤ := fun i ↦ -(z i)
    have e2 : e.B*(-t) = e.U*(-t)+load e.w zz := by
      simpa [load, zz, add_comm] using congrArg Neg.neg he
    obtain ⟨_,_,h0,h1⟩ := e.barrier (-t) (-t) zz (by simpa [zz] using hz) (by omega) e2
    have hh := h1 rfl
    simp [zz, hb] at hh
    omega

/-- For each `k` there are weakly dissociated labels in an explicitly cyclic group
with group order at most `2/(k+4)` times the size of the Boolean cube. -/
theorem exists_cyclic_weak (k : ℕ) :
    ∃ (d q : ℕ) (_ : NeZero q) (a : Fin (d+1) → ZMod q),
      (k+4)*q ≤ 2*2^(d+1) ∧
      ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
        (∑ i, z i • a i) = 0 → z = 0 := by
  classical
  obtain ⟨I,iI,e,H⟩ := exist_episodes k
  let := iI
  let d := Fintype.card I-1
  have hd : Fintype.card I = d+1 := by dsimp [d]; have := e.dim_pos; omega
  let q := (e.B-e.U).toNat
  have hq : (q:ℤ) = e.B-e.U := Int.toNat_of_nonneg (sub_nonneg.mpr e.UB.le)
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; simp at hq; linarith [e.UB]
  let eqv := Fintype.equivFinOfCardEq hd
  let a (j : Fin (d+1)) : ZMod q := (e.w (eqv.symm j) : ℤ)
  refine ⟨d,q,⟨hq0⟩,a,?_,?_⟩
  · have HH : ((k:ℤ)+4)*q ≤ 2*(2:ℤ)^(d+1) := by rwa [hq, ←hd, ←e.scale]
    exact_mod_cast HH
  · intro z hz hb hg
    let x := z ∘ eqv
    have xb : ∑ i, x i = 0 := (eqv.sum_comp z).trans hb
    have ex : ((load e.w x : ℤ) : ZMod q) = 0 := by
      rw [load]
      push_cast
      rw [← (eqv.sum_comp (fun j ↦ z j • a j))] at hg
      simpa [x, a, zsmul_eq_mul, mul_comm] using hg
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (load e.w x) q).mp ex
    rw [hq] at hdiv
    have zx := balanced e x (fun i ↦ hz (eqv i)) xb hdiv
    funext j
    simpa [x] using congrFun zx (eqv.symm j)

#print axioms exists_cyclic_weak
end E1Episode
