import Mathlib

/-! Scalar resonant-coordinate certificates, including negative signed drift, closed
seam endpoints, and the integer low-denominator unwrapping step. -/

namespace Erdos138.Bootstrap

/-- Large-k paired-phase unwrapping: simultaneous approximants `i,j` cannot have
`j≠P*i`.  This uses the smallness of `P*s`, not just smallness of `s`. -/
theorem unwrap_int {P : ℕ} (hP : 1 ≤ P) {x s : ℝ} (hsmall : 2*(P:ℝ)*s<1)
    (i j : ℤ) (hi : |x-(i:ℝ)| ≤ s) (hj : |(P:ℝ)*x-(j:ℝ)| ≤ s) :
    j=(P:ℤ)*i ∧ |(P:ℝ)*(x-(i:ℝ))| ≤ s := by
  have h0 : 0 ≤ s := (abs_nonneg _).trans hi
  have hP' : (1:ℝ)≤P := by exact_mod_cast hP
  have hP0 : (0:ℝ)≤P := Nat.cast_nonneg _
  have hps : s ≤ (P:ℝ)*s := by simpa using mul_le_mul_of_nonneg_right hP' h0
  have hh : |(P:ℝ)*i-j|<1 := calc
    _ = |(P:ℝ)*((i:ℝ)-x)+((P:ℝ)*x-j)| := by congr 1; ring
    _ ≤ |(P:ℝ)*((i:ℝ)-x)| + |(P:ℝ)*x-j| := abs_add_le ..
    _ ≤ P*s+s := by rw [abs_mul,abs_of_nonneg hP0,abs_sub_comm]; gcongr
    _ < 1 := by linarith
  have hi0 : |(P:ℤ)*i-j|<1 := by exact_mod_cast hh
  have hEq : j=(P:ℤ)*i := by rw [abs_lt] at hi0; omega
  refine ⟨hEq,?_⟩; rw [hEq,Int.cast_mul,Int.cast_natCast] at hj; rwa [mul_sub]

/-- Translate the paired-coordinate estimates at `q v` to a single integer
approximant of `L v`. An epsilon `s=D/k` on the input gives `D/(Mk)` below. -/
theorem paired_integer {q L M : ℕ} (hq : 0 < q) (hL : 0 < L) (hM : 0 < M) (hdiv : q∣L) {v s : ℝ}
    (hs : 2*((M*L:ℕ):ℝ)*s<1) (a b : ℤ)
    (ha : |(q:ℝ)*v-a| ≤ s) (hb : |((M*L:ℕ):ℝ)*((q:ℝ)*v)-b| ≤ s) :
    ∃ T : ℤ, |(L:ℝ)*v-T| ≤ s/M := by
  obtain ⟨_,he⟩ := unwrap_int (P:=M*L) (by have := Nat.mul_pos hM hL; omega) hs a b ha hb
  obtain ⟨u,hu⟩ := hdiv
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hM' : (0:ℝ)<M := by positivity
  refine ⟨(u:ℤ)*a,?_⟩; rw [le_div_iff₀ hM']; push_cast
  have hfac : ((M*L:ℕ):ℝ)*((q:ℝ)*v-a) = (q:ℝ)*((L:ℝ)*v-u*a)*(M:ℝ) := by
    rw [hu]; push_cast; ring
  rw [hfac,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),abs_of_pos hM'] at he
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) hq1) hM'.le).trans he

private theorem floor_eq_of_safe {c x ξ : ℝ} (hc : ξ < Int.fract c) (hc' : Int.fract c < 1-ξ)
    (hx : |x-c| ≤ ξ) : ⌊x⌋=⌊c⌋ := by
  have h := Int.floor_add_fract c; have habs := abs_le.mp hx
  apply Int.floor_eq_iff.mpr; exact ⟨by linarith,by linarith⟩

/-- One outside slot and `k` times the signed displacement ≤ seam half-width make
all floors affine. Written in one real coordinate; use the same slot for them all. -/
theorem affine_floors_of_safe {k t : ℕ} (ht : t<k) {x θ ξ : ℝ} (b : ℤ)
    (hslow : (k:ℝ)*|θ-(b:ℝ)|≤ξ)
    (hO : ξ < Int.fract (x+(t:ℝ)*θ) ∧ Int.fract (x+(t:ℝ)*θ)<1-ξ) :
    ∀ j : ℕ, j<k → ⌊x+(j:ℝ)*θ⌋=⌊x⌋+(j:ℤ)*b := by
  let e := θ-(b:ℝ)
  have hdecomp (j : ℕ) : x+(j:ℝ)*θ = (x+j*e)+((j:ℤ)*b : ℤ) := by
    dsimp [e]; push_cast; ring
  rw [hdecomp t,Int.fract_add_intCast] at hO
  have htk : (t:ℝ)≤k := by exact_mod_cast ht.le
  have hflat (j : ℕ) (hj:j<k) : ⌊x+(j:ℝ)*e⌋=⌊x+(t:ℝ)*e⌋ := by
    have hjk : (j:ℝ)≤k := by exact_mod_cast hj.le
    apply floor_eq_of_safe hO.1 hO.2
    rw [show x+(j:ℝ)*e-(x+(t:ℝ)*e) = ((j:ℝ)-t)*e by ring,abs_mul]
    apply LE.le.trans _ hslow; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply abs_le.mpr; exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith [Nat.cast_nonneg (α:=ℝ) t]⟩
  have hbase : ⌊x⌋=⌊x+(t:ℝ)*e⌋ := by simpa using hflat 0 (by omega)
  intro j hj; rw [hdecomp j,Int.floor_add_intCast,hflat j hj,hbase]

end Erdos138.Bootstrap
