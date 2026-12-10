import FormalConjecturesUtil

/-! Equal values of a radix projection of floor carries form full progressions
inside their common denominator classes. -/

namespace Erdos138

private theorem floor_interp_stride (a d den t u v b₀ b₁ b₂ : ℤ)
    (hd : 0 < den) (htu : t ≤ u) (huv : u ≤ v) (htv : t < v)
    (hb₀ : (a+t*d)/den = b₀) (hb₂ : (a+v*d)/den = b₂)
    (hBI : (v-t)*(b₁-b₀) = (u-t)*(b₂-b₀)) :
    (a+u*d)/den = b₁ := by
  obtain ⟨h₀l,h₀r⟩ := (Int.ediv_eq_iff_of_pos hd).mp hb₀
  obtain ⟨h₂l,h₂r⟩ := (Int.ediv_eq_iff_of_pos hd).mp hb₂
  have hI : (v-t)*(a+u*d-b₁*den) =
      (v-u)*(a+t*d-b₀*den)+(u-t)*(a+v*d-b₂*den) := by
    linear_combination -den*hBI
  have H₀ : 0 ≤ a+t*d-b₀*den := by omega
  have H₂ : 0 ≤ a+v*d-b₂*den := by omega
  have hl : 0 ≤ a+u*d-b₁*den := by
    apply nonneg_of_mul_nonneg_right (a:=v-t) _ (by omega)
    rw [hI]
    exact add_nonneg (mul_nonneg (by omega) H₀) (mul_nonneg (by omega) H₂)
  have H₀' : 0 ≤ (den-1)-(a+t*d-b₀*den) := by omega
  have H₂' : 0 ≤ (den-1)-(a+v*d-b₂*den) := by omega
  have hI' : (v-t)*((den-1)-(a+u*d-b₁*den)) =
      (v-u)*((den-1)-(a+t*d-b₀*den))+(u-t)*((den-1)-(a+v*d-b₂*den)) := by
    linear_combination -hI
  have hr : 0 ≤ (den-1)-(a+u*d-b₁*den) := by
    apply nonneg_of_mul_nonneg_right (a:=v-t) _ (by omega)
    rw [hI']
    exact add_nonneg (mul_nonneg (by omega) H₀') (mul_nonneg (by omega) H₂')
  exact (Int.ediv_eq_iff_of_pos hd).2 ⟨by omega,by omega⟩

/-- The common minimal stride of all equal-value fibers, when a repeated
value fixes the rational slopes of the affine floors. -/
theorem floorCarry_stride {k m : ℕ} (w : Fin k → ℕ) (C : Fin m → Fin k → ℕ)
    (a d den : Fin m → ℕ) (hden : ∀ i, 0 < den i)
    (hC : ∀ i (t : Fin k), C i t = (a i + t.val * d i) / den i)
    (r s : Fin k) (hrs : r < s) (_hws : w r = w s)
    (heq : ∀ t u : Fin k, w t = w u ↔ ∀ i,
      ((s.val-r.val : ℕ):ℤ)*((C i u:ℤ)-C i t) =
        ((u.val:ℤ)-t.val)*((C i s:ℤ)-C i r)) :
    ∃ h : ℕ, 0<h ∧ h≤k ∧ (∃ z : Fin m → ℤ, ∀ i,
      ((s.val-r.val : ℕ):ℤ) * z i = (h:ℤ)*((C i s:ℤ)-C i r)) ∧
      (∀ t v : Fin k, t ≤ v → w t = w v → h ∣ (v.val - t.val)) ∧
      (∀ t u v : Fin k, t ≤ u → u ≤ v → w t = w v → h ∣ (u.val-t.val) →
        w u = w t) := by
  classical
  let q := s.val-r.val
  let v₀ (i : Fin m) : ℤ := (C i s:ℤ)-C i r
  let P (n : ℕ) := ∃ z : Fin m → ℤ, ∀ i, (q:ℤ)*z i = (n:ℤ)*v₀ i
  have hq : 0 < q := Nat.sub_pos_of_lt hrs
  have H : ∃ n, 0<n ∧ P n := ⟨q,hq,v₀,fun i ↦ rfl⟩
  let h := Nat.find H
  have hhpos := (Nat.find_spec H).1
  obtain ⟨z,hz⟩ := (Nat.find_spec H).2
  have hf : ∀ n, P n → h ∣ n := by
    intro n hn
    obtain ⟨zn,hzn⟩ := hn
    apply Nat.dvd_of_mod_eq_zero
    by_contra hnzero
    have hcand : P (n % h) := by
      refine ⟨fun i ↦ zn i-(n/h:ℕ)*z i, fun i ↦ ?_⟩
      have hrel : ((n % h : ℕ):ℤ) + ((n/h : ℕ):ℤ)*(h:ℤ)=(n:ℤ) :=
        by exact_mod_cast Nat.mod_add_div' n h
      change (q:ℤ)*(zn i-((n/h:ℕ):ℤ)*z i)=((n%h : ℕ):ℤ)*v₀ i
      calc
        _ = (q:ℤ)*zn i-((n/h:ℕ):ℤ)*((q:ℤ)*z i) := by ring
        _ = (n:ℤ)*v₀ i - ((n/h:ℕ):ℤ)*((h:ℤ)*v₀ i) := by rw [hzn,hz]
        _ = _ := by linear_combination -v₀ i * hrel
    exact Nat.find_min H (Nat.mod_lt n hhpos) ⟨Nat.pos_of_ne_zero hnzero, hcand⟩
  have hh : h≤q := Nat.find_min' H ⟨hq,v₀,fun i ↦ rfl⟩
  refine ⟨h,hhpos,hh.trans ((Nat.sub_le ..).trans s.isLt.le),⟨z,hz⟩,?_,?_⟩
  · intro t v htv hw
    apply hf (v.val-t.val)
    refine ⟨fun i ↦ (C i v:ℤ)-C i t, fun i ↦ ?_⟩
    dsimp
    rw [Nat.cast_sub (Fin.le_iff_val_le_val.mp htv)]
    exact (heq t v).mp hw i
  · intro t u v htu huv hw hdiv
    rcases eq_or_lt_of_le htu with rfl | htul
    · rfl
    have htv : t.val < v.val := lt_of_lt_of_le htul huv
    obtain ⟨l,hl⟩ := hdiv
    have hlu : (u.val:ℤ)-(t.val:ℤ)=(h:ℤ)*(l:ℤ) := by
      rw [←Nat.cast_sub (Fin.le_iff_val_le_val.mp htu)]
      exact_mod_cast hl
    apply Eq.symm (heq t u |>.mpr ?_)
    intro i
    have he : (q:ℤ)*((C i v:ℤ)-C i t) = ((v.val:ℤ)-t.val)*v₀ i :=
      (heq t v).mp hw i
    have hstep : (q:ℤ) * ((l:ℤ)*z i) = ((u.val:ℤ)-t.val)*v₀ i := by
      rw [hlu]
      linear_combination (l:ℤ)*hz i
    have hinterp : ((v.val:ℤ)-t.val) * (((C i t:ℤ)+(l:ℤ)*z i)-C i t) =
        ((u.val:ℤ)-t.val)*((C i v:ℤ)-C i t) := by
      apply mul_left_cancel₀ (a:=(q:ℤ)) (by exact_mod_cast hq.ne')
      linear_combination ((v.val:ℤ)-t.val)*hstep - ((u.val:ℤ)-t.val)*he
    have hci (b : Fin k) : ((a i:ℤ)+(b.val:ℤ)*(d i:ℤ))/(den i:ℤ) = (C i b:ℤ) := by
      rw [hC,Int.natCast_ediv]
      push_cast
      rfl
    have hi := floor_interp_stride (a i) (d i) (den i) t.val u.val v.val (C i t)
      ((C i t:ℤ)+(l:ℤ)*z i) (C i v) (by exact_mod_cast hden i)
      (by exact_mod_cast htu) (by exact_mod_cast huv) (by exact_mod_cast htv)
      (hci t) (hci v) hinterp
    rw [hci] at hi
    rw [hi]
    convert hstep using 1; ring

end Erdos138
