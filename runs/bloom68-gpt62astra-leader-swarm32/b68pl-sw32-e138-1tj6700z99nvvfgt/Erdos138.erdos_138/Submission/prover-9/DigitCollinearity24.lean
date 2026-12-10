import FormalConjecturesUtil
/-! # Exact progressions cut out by a single digit window -/

namespace Erdos138.DigitGeometry

/-- The integer lattice in a narrow slanted strip: the discrepancy `a + t*d - M*q`
    lies in `[b,b+w)`. -/
private def InStrip (a d M b w t q : ℤ) : Prop :=
  b ≤ a + t * d - M * q ∧ a + t * d - M * q < b + w

/-- In a strip of width `w`, triples with time span `≤ M/w` have zero determinant. -/
private theorem strip_det_zero {a d M b w t₀ t₁ t₂ y₀ y₁ y₂ : ℤ}
    (hM : 0 < M) (ht₀ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂) (hsep : t₀ < t₂)
    (hArea : (t₂-t₀)*w ≤ M)
    (h₀ : InStrip a d M b w t₀ y₀)
    (h₁ : InStrip a d M b w t₁ y₁)
    (h₂ : InStrip a d M b w t₂ y₂) :
    (t₂-t₀)*(y₁-y₀) = (t₁-t₀)*(y₂-y₀) := by
  let u (i j : ℤ) := a+i*d-M*j-b
  have h0' : 0 ≤ u t₀ y₀ ∧ u t₀ y₀ < w := by
    rcases h₀ with ⟨hl,hr⟩; dsimp [u]; omega
  have h1' : 0 ≤ u t₁ y₁ ∧ u t₁ y₁ < w := by
    rcases h₁ with ⟨hl,hr⟩; dsimp [u]; omega
  have h2' : 0 ≤ u t₂ y₂ ∧ u t₂ y₂ < w := by
    rcases h₂ with ⟨hl,hr⟩; dsimp [u]; omega
  let A := (t₂-t₀)*u t₁ y₁
  let B := (t₂-t₁)*u t₀ y₀ + (t₁-t₀)*u t₂ y₂
  have hA₀ : 0 ≤ A := mul_nonneg (by omega) h1'.1
  have hB₀ : 0 ≤ B := add_nonneg (mul_nonneg (by omega) h0'.1) (mul_nonneg (by omega) h2'.1)
  have hA₁ : A < M := (mul_lt_mul_of_pos_left h1'.2 (by omega)).trans_le hArea
  have hB₁ : B < M := by
    have h := add_le_add (mul_le_mul_of_nonneg_left (show u t₀ y₀ ≤ w-1 by omega) (sub_nonneg.mpr ht₂))
      (mul_le_mul_of_nonneg_left (show u t₂ y₂ ≤ w-1 by omega) (sub_nonneg.mpr ht₀))
    dsimp [B]; linarith only [h,hArea,hsep]
  let z := (t₂-t₀)*(y₁-y₀) - (t₁-t₀)*(y₂-y₀)
  have hz : M*z = B-A := by dsimp [A,B,u,z]; ring
  have z0 : z = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with he|he
    · have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hM.le
      rw [hz, mul_neg_one] at this; omega
    · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ z by omega) hM.le
      rw [hz, mul_one] at this; omega
  exact sub_eq_zero.mp z0

/-- A single digit window of an arithmetic progression sampled `p` times. -/
def Hit (p n r a d t : ℕ) : Prop :=
  t < p ∧ (a+t*d)/n %p = r

def upper (p n a d t : ℕ) : ℕ := (a+t*d)/(p*n)

private theorem inStrip_hit {p n r a d t : ℕ} (_hp : 0 < p) (hn : 0 < n)
    (ht : Hit p n r a d t) :
    InStrip a d ((p:ℤ)*n) ((r:ℤ)*n) n t (upper p n a d t) := by
  rcases ht with ⟨_,h⟩
  let x := a+t*d
  have eq : x = upper p n a d t*(p*n) + r*n + x%n := by
    have e1 := Nat.mod_add_div x n
    have e2 := Nat.mod_add_div (x/n) p
    change x/n%p=r at h
    rw [h] at e2
    have eu : upper p n a d t = x/n/p := by
      simp only [upper,x,Nat.div_div_eq_div_mul, Nat.mul_comm n p]
    rw [eu]
    calc x = x % n + n*(x/n) := e1.symm
         _ = x % n + n*(r+p*(x/n/p)) := congrArg (fun y => x%n+n*y) e2.symm
         _ = _ := by ring
  have hx := Nat.mod_lt x hn
  have hz := congrArg (fun i : ℕ => (i:ℤ)) eq
  push_cast at hz
  have hz2 : (a:ℤ)+t*d = (upper p n a d t : ℤ)*(p*n) +r*n + ((x%n : ℕ):ℤ) := by
    simpa only [x,Nat.cast_add,Nat.cast_mul,Int.natCast_emod] using hz
  have hxm : ((x%n : ℕ) : ℤ) < n := by exact_mod_cast hx
  have hxm' : (0 : ℤ) ≤ (x%n : ℕ) := by positivity
  constructor <;> linarith only [hz2,hxm,hxm']

/-- On any triple of equal-digit hits, the quotient above that digit varies linearly. -/
theorem quotient_collinear {p n r a d t₀ t₁ t₂ : ℕ} (hp : 0 < p) (hn : 0 < n)
    (h₀ : Hit p n r a d t₀) (h₁ : Hit p n r a d t₁) (h₂ : Hit p n r a d t₂)
    (ht₀ : t₀ ≤ t₁) (ht₂ : t₁ ≤ t₂) (hsep : t₀<t₂) :
    ((t₂:ℤ)-t₀)*((upper p n a d t₁:ℤ)-upper p n a d t₀) =
      ((t₁:ℤ)-t₀)*((upper p n a d t₂:ℤ)-upper p n a d t₀) := by
  have hbound := h₂.1
  have t_area : ((t₂:ℤ) - t₀) ≤ p := by omega
  exact strip_det_zero (by positivity) (by exact_mod_cast ht₀) (by exact_mod_cast ht₂)
    (by exact_mod_cast hsep) (mul_le_mul_of_nonneg_right t_area (by positivity))
    (inStrip_hit hp hn h₀) (inStrip_hit hp hn h₁) (inStrip_hit hp hn h₂)


private theorem primitive_direction {dt dy : ℕ} (hdt : 0 < dt) :
    ∃ s e g : ℕ, 0 < s ∧ 0 < g ∧ dt = g*s ∧ dy = g*e ∧
      ∀ u v : ℕ, dt*v = dy*u → ∃ z, u = z*s ∧ v = z*e := by
  let g := Nat.gcd dt dy
  let s := dt / g
  let e := dy / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hdt
  have h1 : dt = g*s := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
  have h2 : dy = g*e := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm
  have hs : 0 < s := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h1; omega
  have hcop : s.Coprime e := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨s,e,g,hs,hg,h1,h2,?_⟩
  intro u v h
  rw [h1,h2,mul_assoc,mul_assoc] at h
  have h' := Nat.eq_of_mul_eq_mul_left hg h
  have hdv : s ∣ e*u := ⟨v,h'.symm⟩
  obtain ⟨z,rfl⟩ := hcop.dvd_mul_left.mp hdv
  exact ⟨z, mul_comm .., Nat.eq_of_mul_eq_mul_left hs (by rw [h']; ring)⟩

private theorem interpolate {a d M b w t q s e g z : ℤ} (hz : 0 ≤ z) (hzg : z ≤ g)
    (h0 : InStrip a d M b w t q) (h1 : InStrip a d M b w (t+g*s) (q+g*e)) :
    InStrip a d M b w (t+z*s) (q+z*e) := by
  let k := s*d-M*e
  let y := a+t*d-M*q
  have h0' : b ≤ y ∧ y < b+w := h0
  have e1 : a+(t+g*s)*d-M*(q+g*e) = y+g*k := by dsimp [k,y]; ring
  have e2 : a+(t+z*s)*d-M*(q+z*e) = y+z*k := by dsimp [k,y]; ring
  rw [InStrip,e1] at h1
  rw [InStrip,e2]
  rcases le_total 0 k with hk|hk
  · have ha := mul_nonneg hz hk
    have hb := mul_le_mul_of_nonneg_right hzg hk
    omega
  · have ha := mul_nonpos_of_nonneg_of_nonpos hz hk
    have hb := mul_le_mul_of_nonpos_right hzg hk
    omega

private theorem upper_mem_of_strip {p n r a d t q : ℕ} (_hn : 0 < n) (hr : r < p) (ht : t < p)
    (h : InStrip a d ((p:ℤ)*n) ((r:ℤ)*n) n t q) :
    Hit p n r a d t ∧ upper p n a d t = q := by
  rcases h with ⟨hl,hu⟩
  have hl' : (q*p+r)*n ≤ a+t*d := by zify; linarith only [hl]
  have hu' : a+t*d < (q*p+r+1)*n := by zify; linarith only [hu]
  have he := Nat.div_eq_of_lt_le hl' hu'
  have hf : (q*p+r)/p = q ∧ (q*p+r)%p = r :=
    (Nat.div_mod_unique (by omega)).2 ⟨by ring,hr⟩
  refine ⟨⟨ht,he ▸ ?_⟩,?_⟩
  · exact hf.2
  · simpa only [upper,Nat.mul_comm p n,← Nat.div_div_eq_div_mul,he] using hf.1

/-- Between any two equal-digit hits, the hits are one full arithmetic progression,
    and upper quotients vary in a synchronized arithmetic progression. Here `n=p^i`
    captures the usual `i`th digit, but the stride `n` need not have that form. -/
theorem between_shape {p n r a d t₀ t₁ : ℕ} (hp : 0 < p) (hn : 0 < n) (ht01 : t₀ < t₁)
    (h₀ : Hit p n r a d t₀) (h₁ : Hit p n r a d t₁) :
    ∃ s e g : ℕ, 0 < s ∧ 0 < g ∧ t₁ = t₀+g*s ∧ upper p n a d t₁ = upper p n a d t₀+g*e ∧
      (∀ z ≤ g, Hit p n r a d (t₀+z*s) ∧ upper p n a d (t₀+z*s) = upper p n a d t₀+z*e) ∧
      ∀ t, t₀ ≤ t → t ≤ t₁ → Hit p n r a d t → ∃ z ≤ g, t=t₀+z*s := by
  let Q := upper p n a d
  have hmono : Monotone Q := fun i j hij => Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _)
  have hq := hmono ht01.le
  obtain ⟨s,e,g,hs,hg,hgs,hge,dir⟩ := primitive_direction (dy:=Q t₁-Q t₀) (show 0 < t₁ - t₀ by omega)
  have ht' : t₁=t₀+g*s := by omega
  have hq' : Q t₁=Q t₀+g*e := by omega
  refine ⟨s,e,g,hs,hg,ht',hq',?_,?_⟩
  · intro z hz
    have h1z := inStrip_hit hp hn h₁
    change InStrip _ _ _ _ _ _ ((Q t₁ : ℕ):ℤ) at h1z
    rw [hq',ht'] at h1z
    push_cast at h1z
    have hz' := interpolate (z:=(z:ℤ)) (by positivity) (by exact_mod_cast hz) (inStrip_hit hp hn h₀) h1z
    have hr : r < p := h₀.2 ▸ Nat.mod_lt _ hp
    have htp := h₁.1
    exact upper_mem_of_strip hn hr (by have := Nat.mul_le_mul_right s hz; omega) (by push_cast; exact hz')
  · intro t hle hle' hhit
    have hqlo := hmono hle
    have H := quotient_collinear hp hn h₀ hhit h₁ hle hle' ht01
    have hx : (t₁-t₀)*(Q t-Q t₀)=(Q t₁-Q t₀)*(t-t₀) := by
      zify [ht01.le,hqlo,hq,hle]
      convert H using 1; ring
    obtain ⟨z,hz,he⟩ := dir _ _ hx
    have hb : z*s ≤ g*s := by omega
    exact ⟨z,Nat.le_of_mul_le_mul_right hb hs,by omega⟩

/-- A complete AP parametrization of the times and of the upper quotients. Empty
    and singleton hit sets are allowed. -/
theorem digit_hit_shape (p n r a d : ℕ) (hp : 0 < p) (hn : 0 < n) :
    ∃ x s ℓ q e : ℕ, 0 < s ∧ (∀ t, Hit p n r a d t ↔ ∃ j < ℓ, t=x+j*s) ∧
      ∀ j < ℓ, upper p n a d (x+j*s) = q+j*e := by
  classical
  let S := (Finset.range p).filter fun t => (a+t*d) / n % p = r
  have mems (t : ℕ) : t ∈ S ↔ Hit p n r a d t := by simp [S,Hit]
  by_cases hS : S.Nonempty
  · let x := S.min' hS
    let y := S.max' hS
    have hx : Hit p n r a d x := (mems x).1 (S.min'_mem _)
    have hy : Hit p n r a d y := (mems y).1 (S.max'_mem _)
    have bounds {t : ℕ} (ht : Hit p n r a d t) : x ≤ t ∧ t ≤ y :=
      ⟨S.min'_le t ((mems t).2 ht), S.le_max' t ((mems t).2 ht)⟩
    by_cases hxy : x=y
    · refine ⟨x,1,1,upper p n a d x,0,by decide,?_,?_⟩
      · intro t
        simp only [Nat.lt_one_iff,exists_eq_left,zero_mul,add_zero]
        exact ⟨fun ht => by have := bounds ht; omega, fun he => he ▸ hx⟩
      · intro j hj
        have hz : j=0 := by omega
        simp [hz]
    · have hxy' : x<y := lt_of_le_of_ne (bounds hy).1 hxy
      obtain ⟨s,e,g,hs,hg,hgs,hge,hf,hr⟩ := between_shape hp hn hxy' hx hy
      refine ⟨x,s,g+1,upper p n a d x,e,hs,?_,fun j hj => (hf j (by omega)).2⟩
      intro t
      constructor
      · intro hh
        obtain ⟨j,hj,rfl⟩ := hr t (bounds hh).1 (bounds hh).2 hh
        exact ⟨j,by omega,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        exact (hf j (by omega)).1
  · refine ⟨0,1,0,0,0,by decide,fun t => ?_,by simp⟩
    simp only [Nat.not_lt_zero, false_and, exists_false, iff_false]
    exact fun ht => hS ⟨t,(mems t).2 ht⟩

end Erdos138.DigitGeometry

#print axioms Erdos138.DigitGeometry.digit_hit_shape
