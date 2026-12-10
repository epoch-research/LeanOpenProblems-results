import Submission.Proof.VelocityReflectClear

/-! # The reflected wall in two indeterminates

Multiply by `(z-s)^(3D)` for a wall of bidegree at most `(D,D)`. `pull_eval`
works over both the physical field and the generic position function field.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

def Vnum (s a : ℂ) : Plane := C (C (conj a)*T s^2 + C a) - X

def pull (D : ℕ) (s a : ℂ) (G : Plane) : Plane :=
  ∑ i ∈ range (D+1), C (clearBase D s (G.coeff i) * T s^(2*(D-i))) * Vnum s a^i

private theorem clear_mixed {L : Type*} [Field L] (t q w : L) {i D : ℕ} (hi : i ≤ D) :
    t^D*q*t^(2*(D-i))*(t^2*w)^i = t^(3*D)*(q*w^i) := by
  rw [show 3*D = D + 2*(D-i) + 2*i by omega, pow_add, pow_add, mul_pow, pow_mul]; ring

theorem pull_eval {L : Type*} [Field L] (f : ℂ →+* L) (x y : L) {D : ℕ} {G : Plane}
    (hb : Bounded D G) (s a : ℂ) (ht : x-f s ≠ 0) :
    (pull D s a G).eval₂ (eval₂RingHom f x) y = (x-f s)^(3*D) *
      G.eval₂ (eval₂RingHom (f.comp cj) (f (conj s)+(x-f s)⁻¹))
        (f (conj a) - (y-f a)/(x-f s)^2) := by
  rw [pull, eval₂_finsetSum, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hb.1), mul_sum]
  apply sum_congr rfl; intro i hi
  simp only [Vnum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X,
    coe_eval₂RingHom, eval₂_add, T, eval_clearBase f x ht (hb.2 i)]
  rw [show f (conj a)*(x-f s)^2+f a-y = (x-f s)^2*(f (conj a)-(y-f a)/(x-f s)^2) by field_simp; ring]
  exact clear_mixed _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem ev_inc : eval₂RingHom c RatFunc.X = inc := by
  apply RingHom.ext; intro p; change aeval (RatFunc.X : K) p = _; simp

private theorem ev_mob (s : ℂ) : eval₂RingHom (c.comp cj) (mob s) = reflectedBase s := by
  apply RingHom.ext; intro p; change _ = aeval (mob s) (p.map cj); rw [aeval_def, eval₂_map]; rfl

theorem map_pull {D : ℕ} {G : Plane} (hb : Bounded D G) (s a : ℂ) :
    (pull D s a G).map inc = C (gap s^(3*D)) * (G.map (reflectedBase s)).comp (affineV s a) := by
  apply Polynomial.funext; intro v
  have he := pull_eval c RatFunc.X v hb s a (gap_ne s)
  change _ = gap s^(3*D) * G.eval₂ (eval₂RingHom (c.comp cj) (mob s)) _ at he
  rw [ev_inc, ev_mob] at he
  simp only [eval_map, eval_mul, eval_C, eval_comp, affineV, eval_add, eval_X]
  convert he using 3; simp only [offset, slope, gap, div_eq_mul_inv]; ring

/-- Full generic containment is equivalent to ordinary divisibility of the cleared
polynomial for a nonvertical irreducible. The open chart loses no physical bar. -/
theorem full_iff_dvd {D : ℕ} {G : Plane} (hb : Bounded D G) (hi : Irreducible G)
    (hp : 0 < G.natDegree) (s a : ℂ) : Full G s a ↔ G ∣ pull D s a G := by
  have he : G.map inc ∣ (pull D s a G).map inc ↔ Full G s a := by
    rw [map_pull hb, dvd_C_mul (pow_ne_zero _ (gap_ne s))]; rfl
  exact ⟨fun h ↦ (hi.isPrimitive hp.ne').dvd_of_fraction_map_dvd_fraction_map (K := K) (he.mpr h),
    fun h ↦ he.mp (_root_.map_dvd (mapRingHom inc) h)⟩

/-- The opposite variables belong to the conjugate of the *same* component. -/
theorem physical_pull_zero {G : Plane} {D : ℕ} (hb : Bounded D G) {s a z v : ℂ}
    (h : Bar s a z v) (hg : value G z v = 0) : value (pull D s a G) z v = 0 := by
  obtain ⟨ht,hz,hv⟩ := h.reflect
  have he := pull_eval (RingHom.id ℂ) z v hb s a ht
  simp only [RingHom.id_apply, RingHom.id_comp, ← one_div, ← hz, ← hv] at he
  have hc : eval₂RingHom cj (conj z) = cj.comp (evalRingHom z) := by
    apply RingHom.ext; intro p; exact eval₂_at_apply ..
  change (G.map (evalRingHom z)).eval v = 0 at hg
  rw [hc, ← eval₂_map, eval₂_at_apply, hg, map_zero, mul_zero] at he
  rw [show eval₂RingHom (RingHom.id ℂ) z = evalRingHom z by apply RingHom.ext; intro t; rfl] at he
  simpa only [value, LineSweep.value, eval_map] using he

end
end Audit104.VelocityReflect
