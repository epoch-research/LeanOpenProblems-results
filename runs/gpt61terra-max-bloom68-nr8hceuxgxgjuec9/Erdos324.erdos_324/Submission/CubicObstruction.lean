import Mathlib

/-!
A self-contained alternative cubic obstruction for Erdős 324.
This file does not claim a solution in degree >= 4.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace IndependentSidonAgent

def a (z : ℤ) : ℤ := z^4-2*z^3-6*z^2-4*z-1
def b (z : ℤ) : ℤ := 2*z^4+5*z^3+6*z^2+4*z+1
def c (z : ℤ) : ℤ := 2*z^4+3*z^3+3*z^2+z
def e (z : ℤ) : ℤ := z^4+6*z^3+6*z^2+2*z

def h (z : ℤ) : ℤ := a z-c z
def k (z : ℤ) : ℤ := b z-e z
def U (z : ℤ) : ℤ := a z^2-c z^2
def V (z : ℤ) : ℤ := b z^2-e z^2

def bp (z : ℤ) : ℤ :=
  -2040*z^7-4420*z^6+1950*z^5-275*z^4-14150*z^3-15570*z^2-5998*z-360

def bq (z : ℤ) : ℤ :=
  -2040*z^7-9860*z^6-14370*z^5+4925*z^4+23450*z^3+17730*z^2+5782*z+387

theorem seed_cubes (z : ℤ) : a z^3+b z^3=c z^3+e z^3 := by
  dsimp [a,b,c,e]
  ring

theorem bezout_27 (z : ℤ) : bp z*U z+bq z*V z=27 := by
  dsimp [bp,bq,U,V,a,b,c,e]
  ring

theorem h_mod (z : ℤ) : z ∣ h z+1 := by
  refine ⟨-z^3-5*z^2-9*z-5, ?_⟩
  dsimp [h,a,c]
  ring

theorem k_mod (z : ℤ) : z ∣ k z-1 := by
  refine ⟨z^3-z^2+2, ?_⟩
  dsimp [k,b,e]
  ring

theorem U_mod (z : ℤ) : z ∣ U z-1 := by
  have h1 : (z:ℤ) ∣ a z+1 := by
    refine ⟨z^3-2*z^2-6*z-4, ?_⟩
    dsimp [a]
    ring
  have h2 : (z:ℤ) ∣ c z := by
    refine ⟨2*z^3+3*z^2+3*z+1, ?_⟩
    dsimp [c]
    ring
  have ht : U z-1=(a z+1)*(a z-1)-(c z)*c z := by dsimp [U]; ring
  rw [ht]
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem V_mod (z : ℤ) : z ∣ V z-1 := by
  have h1 : z ∣ b z-1 := by
    refine ⟨2*z^3+5*z^2+6*z+4, ?_⟩
    dsimp [b]
    ring
  have h2 : z ∣ e z := by
    refine ⟨z^3+6*z^2+6*z+2, ?_⟩
    dsimp [e]
    ring
  have ht : V z-1=(b z-1)*(b z+1)-(e z)*e z := by dsimp [V]; ring
  rw [ht]
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem seed_coprime (z : ℤ) (hz : (3:ℤ) ∣ z) : (U z).gcd (V z)=1 := by
  let g : ℕ := (U z).gcd (V z)
  have hgU : (g:ℤ) ∣ U z := Int.gcd_dvd_left _ _
  have hgV : (g:ℤ) ∣ V z := Int.gcd_dvd_right _ _
  have hg27 : (g:ℤ) ∣ 27 := by
    rw [← bezout_27 z]
    exact dvd_add (dvd_mul_of_dvd_right hgU _) (dvd_mul_of_dvd_right hgV _)
  have hnot3 : ¬ (3:ℤ) ∣ (g:ℤ) := by
    intro h3
    have hu : (3:ℤ) ∣ U z := dvd_trans h3 hgU
    have hu1 : (3:ℤ) ∣ U z-1 := dvd_trans hz (U_mod z)
    have he : (3:ℤ) ∣ 1 := by
      have ht := dvd_sub hu hu1
      simpa using ht
    norm_num at he
  have hg27n : g ∣ 27 := by exact_mod_cast hg27
  have hpos : 0 < g := by
    have hn : g ≠ 0 := by
      intro hh
      rw [hh] at hg27n
      norm_num at hg27n
    omega
  have hle : g ≤ 27 := Nat.le_of_dvd (by norm_num) hg27n
  have he : g=1 := by
    interval_cases g <;> norm_num at *
  exact he

private theorem a_pos_shift (x : ℤ) (hx : 0 ≤ x) : 0 < a (x+4) := by
  dsimp [a]
  ring_nf
  positivity

private theorem e_c_diff_pos_shift (x : ℤ) (hx : 0 ≤ x) : 0 < c (x+4)-e (x+4) := by
  dsimp [c,e]
  ring_nf
  positivity

theorem seed_order (z : ℤ) (hz : 4 ≤ z) :
    0 < a z ∧ a z < e z ∧ e z < c z ∧ c z < b z := by
  let x := z-4
  have hx : 0 ≤ x := by dsimp [x]; omega
  have heq : x+4=z := by dsimp [x]; omega
  have ha := a_pos_shift x hx
  have hec := e_c_diff_pos_shift x hx
  rw [heq] at ha hec
  have h1 : e z-a z=(2*z+1)^3 := by dsimp [a,e]; ring
  have h2 : b z-c z=(2*z+1)*(z^2+z+1) := by dsimp [b,c]; ring
  have hp1 : 0 < (2*z+1)^3 := by positivity
  have hp2 : 0 < (2*z+1)*(z^2+z+1) := by positivity
  constructor
  · exact ha
  constructor
  · nlinarith only [h1,hp1]
  constructor
  · omega
  · nlinarith only [h2,hp2]

theorem seed_defect (z : ℤ) : -(h z)-k z = 3*z*(z+1)*(2*z+1) := by
  dsimp [h,k,a,b,c,e]
  ring

theorem seed_sign_identity (z : ℤ) :
    3*(h z*(V z)^2+k z*(U z)^2) =
      -(-(h z))*k z*((-(h z))^3-(k z)^3) := by
  dsimp [h,k,U,V,a,b,c,e]
  ring

theorem seed_sign (z : ℤ) (hz : 4 ≤ z) : h z*(V z)^2+k z*(U z)^2 < 0 := by
  obtain ⟨ha,hae,hec,hcb⟩ := seed_order z hz
  have hu : 0 < -(h z) := by dsimp [h]; omega
  have hv : 0 < k z := by dsimp [k]; omega
  have hdelta : 0 < -(h z)-k z := by
    rw [seed_defect]
    positivity
  have hcube : 0 < (-(h z))^3-(k z)^3 := by
    have hi : (-(h z))^3-(k z)^3 =
        (-(h z)-k z)*((-(h z))^2+(-(h z))*k z+(k z)^2) := by ring
    rw [hi]
    positivity
  have hp : 0 < (-(h z))*k z*((-(h z))^3-(k z)^3) := by positivity
  have hi := seed_sign_identity z
  nlinarith only [hi,hp]

/-- All the cubic dependence has been isolated in a quadratic polynomial. -/
theorem perturb (A B C z r s t : ℤ) :
    (A*(a z*t+r)^3+B*(a z*t+r)^2+C*(a z*t+r)) +
    (A*(b z*t+s)^3+B*(b z*t+s)^2+C*(b z*t+s)) -
    (A*(c z*t+r)^3+B*(c z*t+r)^2+C*(c z*t+r)) -
    (A*(e z*t+s)^3+B*(e z*t+s)^2+C*(e z*t+s)) =
    t*((3*A*(U z*r+V z*s)+B*(U z+V z))*t +
      (3*A*(h z*r^2+k z*s^2)+2*B*(h z*r+k z*s)+C*(h z+k z))) := by
  have hh := seed_cubes z
  dsimp only [h,k,U,V]
  linear_combination (A*t^3)*hh

/-- The perturbation identity in abstract seed variables. -/
theorem perturb_general (A B C a b c e r s t : ℤ)
    (hcubes : a^3+b^3=c^3+e^3) :
    (A*(a*t+r)^3+B*(a*t+r)^2+C*(a*t+r)) +
    (A*(b*t+s)^3+B*(b*t+s)^2+C*(b*t+s)) -
    (A*(c*t+r)^3+B*(c*t+r)^2+C*(c*t+r)) -
    (A*(e*t+s)^3+B*(e*t+s)^2+C*(e*t+s)) =
    t*((3*A*((a^2-c^2)*r+(b^2-e^2)*s)+B*((a^2-c^2)+(b^2-e^2)))*t +
      (3*A*((a-c)*r^2+(b-e)*s^2)+2*B*((a-c)*r+(b-e)*s)+C*((a-c)+(b-e)))) := by
  linear_combination (A*t^3)*hcubes

/-- The decisive divisibility no longer needs any extra congruence on r-s. -/
theorem numerator_divisible (A B C D h k u v r s : ℤ)
    (hh : D ∣ h+1) (hk : D ∣ k-1) (hu : D ∣ u-1) (hv : D ∣ v-1)
    (he : 3*A*(u*r+v*s)+B*(u+v)=D) :
    D ∣ 3*A*(h*r^2+k*s^2)+2*B*(h*r+k*s)+C*(h+k) := by
  obtain ⟨H,hH⟩ := hh
  obtain ⟨K,hK⟩ := hk
  obtain ⟨W,hW⟩ := hu
  obtain ⟨Z,hZ⟩ := hv
  have hh' : h=D*H-1 := by omega
  have hk' : k=D*K+1 := by omega
  have hu' : u=D*W+1 := by omega
  have hv' : v=D*Z+1 := by omega
  let F := 3*A*(H*r^2+K*s^2)+2*B*(H*r+K*s)+C*(H+K)
  let G := 3*A*(W*r+Z*s)+B*(W+Z)
  have he' : 3*A*(r+s)+2*B=D-D*G := by
    rw [hu',hv'] at he
    dsimp [G]
    nlinarith only [he]
  refine ⟨s-r+F-(s-r)*G, ?_⟩
  rw [hh',hk']
  dsimp [F,G]
  linear_combination (s-r)*he'

/-- A simple effective eventual-positivity lemma for integral quadratics. -/
theorem quadratic_eventually_large (P Q R L : ℤ) (hP : 1 ≤ P) :
    ∃ M : ℤ, ∀ n : ℤ, M ≤ n → L ≤ P*n^2+Q*n+R := by
  let J : ℤ := R-L
  let M : ℤ := Q^2+J^2+1
  refine ⟨M, ?_⟩
  intro n hn
  have hn0 : 0 ≤ n := by dsimp [M] at hn; nlinarith [sq_nonneg Q, sq_nonneg J]
  have hnQ : 1 ≤ n+Q := by dsimp [M] at hn; nlinarith [sq_nonneg (Q+1), sq_nonneg J]
  have hnJ : 1 ≤ n+J := by dsimp [M] at hn; nlinarith [sq_nonneg (J+1), sq_nonneg Q]
  have hmul : n ≤ n*(n+Q) := by nlinarith [mul_nonneg hn0 (by omega : 0 ≤ n+Q-1)]
  have hPmul : 0 ≤ (P-1)*n^2 := mul_nonneg (by omega) (sq_nonneg n)
  dsimp [J] at hnJ
  nlinarith


/-- Solve the single linear offset equation by an integer Bézout identity. -/
theorem choose_offsets (A B D u v : ℤ)
    (hcop : u.gcd v=1) (hu : 3*A ∣ u-1) (hv : 3*A ∣ v-1)
    (hD : 3*A ∣ D-2*B) :
    ∃ r s : ℤ, 3*A*(u*r+v*s)+B*(u+v)=D := by
  have hsum : 3*A ∣ u+v-2 := by
    have hi : u+v-2=(u-1)+(v-1) := by ring
    rw [hi]
    exact dvd_add hu hv
  have hdiv : 3*A ∣ D-B*(u+v) := by
    have hi : D-B*(u+v)=(D-2*B)-B*(u+v-2) := by ring
    rw [hi]
    exact dvd_sub hD (dvd_mul_of_dvd_right hsum B)
  obtain ⟨w,hw⟩ := hdiv
  have hbez : (1:ℤ)=u*(u.gcdA v)+v*(u.gcdB v) := by
    simpa only [hcop, Nat.cast_one] using Int.gcd_eq_gcd_ab u v
  let r := u.gcdA v*w
  let s := u.gcdB v*w
  have hlin : u*r+v*s=w := by
    calc
      u*r+v*s=(u*(u.gcdA v)+v*(u.gcdB v))*w := by dsimp [r,s]; ring
      _=w := by rw [←hbez]; ring
  refine ⟨r,s,?_⟩
  rw [hlin]
  nlinarith only [hw]

/-- An abstract seed and one divisible numerator produce ordered cubic collisions.
    The proof keeps the seed entries as variables, avoiding expansion of the
    large seed polynomials into the arbitrary cubic coefficients. -/
theorem cubic_from_seed (A B C D a0 b0 c0 e0 h0 k0 u0 v0 r s w L : ℤ)
    (hA : 0 < A) (hD : 0 < D) (hL : 0 ≤ L)
    (ha : 0 < a0) (hae : a0 < e0) (hec : e0 < c0) (hcb : c0 < b0)
    (hcubes : a0^3+b0^3=c0^3+e0^3)
    (hh : h0=a0-c0) (hk : k0=b0-e0) (hu : u0=a0^2-c0^2) (hv : v0=b0^2-e0^2)
    (hsign : h0*v0^2+k0*u0^2 < 0)
    (hden0 : 3*A*(u0*r+v0*s)+B*(u0+v0)=D)
    (hnum0 : 3*A*(h0*r^2+k0*s^2)+2*B*(h0*r+k0*s)+C*(h0+k0)=D*w) :
    ∃ x0 x1 x2 x3 : ℤ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (A*x0^3+B*x0^2+C*x0)+(A*x3^3+B*x3^2+C*x3) =
      (A*x1^3+B*x1^2+C*x1)+(A*x2^3+B*x2^2+C*x2) := by
  let T1 := -(6*A*(h0*r*v0-k0*s*u0)+2*B*(h0*v0-k0*u0))
  let T2 := -3*A*D*(h0*v0^2+k0*u0^2)
  have hT2pos : 0 < T2 := by
    have hp : 0 < (3*A*D)*(-(h0*v0^2+k0*u0^2)) :=
      mul_pos (by positivity) (by omega)
    have hi : T2=(3*A*D)*(-(h0*v0^2+k0*u0^2)) := by dsimp [T2]; ring
    rw [hi]
    exact hp
  have hT2 : 1 ≤ T2 := by omega
  obtain ⟨M0,hM0⟩ := quadratic_eventually_large T2 T1 (-w) 1 hT2
  obtain ⟨M1,hM1⟩ := quadratic_eventually_large T2 (T1+D*v0) (-w+r) L hT2
  obtain ⟨M2,hM2⟩ := quadratic_eventually_large T2 (T1-D*u0-D*v0) (-w+s-r) 1 hT2
  obtain ⟨M3,hM3⟩ := quadratic_eventually_large T2 (T1+D*u0+D*v0) (-w+r-s) 1 hT2
  let q := max M0 (max M1 (max M2 M3))
  have hq0 : M0 ≤ q := le_max_left _ _
  have hq1 : M1 ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hq2 : M2 ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hq3 : M3 ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let rr := r+D*v0*q
  let ss := s-D*u0*q
  let t := -w+T1*q+T2*q^2
  have ht : 1 ≤ t := by dsimp only [t]; nlinarith only [hM0 q hq0]
  have htr : L ≤ t+rr := by dsimp only [t,rr]; nlinarith only [hM1 q hq1]
  have htsr : 1 ≤ t+ss-rr := by dsimp only [t,rr,ss]; nlinarith only [hM2 q hq2]
  have htrs : 1 ≤ t+rr-ss := by dsimp only [t,rr,ss]; nlinarith only [hM3 q hq3]
  have hden : 3*A*(u0*rr+v0*ss)+B*(u0+v0)=D := by
    calc
      3*A*(u0*rr+v0*ss)+B*(u0+v0) =
          3*A*(u0*r+v0*s)+B*(u0+v0) := by dsimp only [rr,ss]; ring
      _ = D := hden0
  have hnum : 3*A*(h0*rr^2+k0*ss^2)+2*B*(h0*rr+k0*ss)+C*(h0+k0) = -D*t := by
    calc
      3*A*(h0*rr^2+k0*ss^2)+2*B*(h0*rr+k0*ss)+C*(h0+k0) =
        (3*A*(h0*r^2+k0*s^2)+2*B*(h0*r+k0*s)+C*(h0+k0)) +
        D*q*(6*A*(h0*r*v0-k0*s*u0)+2*B*(h0*v0-k0*u0))+
        3*A*D^2*q^2*(h0*v0^2+k0*u0^2) := by dsimp only [rr,ss]; ring
      _ = -D*t := by rw [hnum0]; dsimp only [t,T1,T2]; ring
  let x0 := a0*t+rr
  let x1 := e0*t+ss
  let x2 := c0*t+rr
  let x3 := b0*t+ss
  have hx0 : L ≤ x0 := by
    have hp : 0 ≤ (a0-1)*t := mul_nonneg (by omega) (by omega)
    dsimp only [x0]
    nlinarith only [hp,htr]
  have hx01 : x0 < x1 := by
    have hp : 0 ≤ (e0-a0-1)*t := mul_nonneg (by omega) (by omega)
    dsimp only [x0,x1]
    nlinarith only [hp,htsr]
  have hx12 : x1 < x2 := by
    have hp : 0 ≤ (c0-e0-1)*t := mul_nonneg (by omega) (by omega)
    dsimp only [x1,x2]
    nlinarith only [hp,htrs]
  have hx23 : x2 < x3 := by
    have hp : 0 ≤ (b0-c0-1)*t := mul_nonneg (by omega) (by omega)
    dsimp only [x2,x3]
    nlinarith only [hp,htsr]
  refine ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,?_⟩
  have hi := perturb_general A B C a0 b0 c0 e0 rr ss t hcubes
  rw [←hu,←hv,←hh,←hk,hden,hnum] at hi
  have hzero : D*t+ -D*t=0 := by ring
  rw [hzero,mul_zero] at hi
  change (A*x0^3+B*x0^2+C*x0)+(A*x3^3+B*x3^2+C*x3) -
    (A*x2^3+B*x2^2+C*x2) - (A*x1^3+B*x1^2+C*x1)=0 at hi
  rw [sub_sub, sub_eq_zero] at hi
  exact hi.trans (add_comm _ _)

/-- Every integral cubic with positive leading coefficient has four distinct
    colliding arguments on every nonnegative tail. -/
theorem cubic_collision_pos (A B C L : ℤ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ x0 x1 x2 x3 : ℤ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (A*x0^3+B*x0^2+C*x0)+(A*x3^3+B*x3^2+C*x3) =
      (A*x1^3+B*x1^2+C*x1)+(A*x2^3+B*x2^2+C*x2) := by
  let D := 2*B+3*A*(B^2+1)
  have hD : 0 < D := by
    have hm := mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ B^2+1 by positivity)
    dsimp only [D]
    nlinarith [sq_nonneg (B+1)]
  let z := 6*A*D
  have hz4 : 4 ≤ z := by
    have hAD : 1 ≤ A*D := by have hh : 0 < A*D := mul_pos hA hD; omega
    dsimp only [z]
    nlinarith only [hAD]
  have hz3 : (3:ℤ) ∣ z := by
    refine ⟨2*A*D, ?_⟩
    dsimp only [z]
    ring
  have hzA : 3*A ∣ z := by
    refine ⟨2*D, ?_⟩
    dsimp only [z]
    ring
  have hzD : D ∣ z := by
    refine ⟨6*A, ?_⟩
    dsimp only [z]
    ring
  have huA : 3*A ∣ U z-1 := dvd_trans hzA (U_mod z)
  have hvA : 3*A ∣ V z-1 := dvd_trans hzA (V_mod z)
  have hDA : 3*A ∣ D-2*B := by
    refine ⟨B^2+1, ?_⟩
    dsimp only [D]
    ring
  obtain ⟨r,s,hrs⟩ := choose_offsets A B D (U z) (V z)
    (seed_coprime z hz3) huA hvA hDA
  have hhD : D ∣ h z+1 := dvd_trans hzD (h_mod z)
  have hkD : D ∣ k z-1 := dvd_trans hzD (k_mod z)
  have huD : D ∣ U z-1 := dvd_trans hzD (U_mod z)
  have hvD : D ∣ V z-1 := dvd_trans hzD (V_mod z)
  have hN := numerator_divisible A B C D (h z) (k z) (U z) (V z) r s
    hhD hkD huD hvD hrs
  obtain ⟨w,hw⟩ := hN
  obtain ⟨ha,hae,hec,hcb⟩ := seed_order z hz4
  exact cubic_from_seed A B C D (a z) (b z) (c z) (e z) (h z) (k z) (U z) (V z)
    r s w L hA hD hL ha hae hec hcb (seed_cubes z) rfl rfl rfl rfl (seed_sign z hz4) hrs hw

/-- Either sign of the leading coefficient. -/
theorem cubic_collision (A B C L : ℤ) (hA : A ≠ 0) (hL : 0 ≤ L) :
    ∃ x0 x1 x2 x3 : ℤ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (A*x0^3+B*x0^2+C*x0)+(A*x3^3+B*x3^2+C*x3) =
      (A*x1^3+B*x1^2+C*x1)+(A*x2^3+B*x2^2+C*x2) := by
  by_cases hp : 0 < A
  · exact cubic_collision_pos A B C L hp hL
  · have hn : 0 < -A := by omega
    obtain ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,he⟩ := cubic_collision_pos (-A) (-B) (-C) L hn hL
    have hi (x : ℤ) : (-A)*x^3+(-B)*x^2+(-C)*x = -(A*x^3+B*x^2+C*x) := by ring
    simp only [hi] at he
    refine ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,?_⟩
    apply neg_injective
    simpa only [neg_add] using he


/-- A short parametric identity rules out quadratic polynomials as well. -/
theorem quadratic_pos (A B L : ℤ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ x0 x1 x2 x3 : ℤ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (A*x0^2+B*x0)+(A*x3^2+B*x3) = (A*x1^2+B*x1)+(A*x2^2+B*x2) := by
  let K := 2*A+1
  let R := 2*A^2+2*A+B
  let t := R^2+K+L+1
  let d := K*t+R
  have hK : 3 ≤ K := by dsimp [K]; omega
  have ht : 0 ≤ t := by dsimp [t]; nlinarith [sq_nonneg R]
  have hLt : L ≤ t := by dsimp [t]; nlinarith [sq_nonneg R]
  have htd : t+K < d := by
    have hp : 0 ≤ (K-2)*t := mul_nonneg (by omega) ht
    have hr : 0 < R^2+R+1 := by nlinarith [sq_nonneg (2*R+1)]
    dsimp only [d,t] at *
    nlinarith
  refine ⟨t,t+K,d,d+1,hLt,by omega,htd,by omega,?_⟩
  dsimp only [d,t,R,K]
  ring

theorem quadratic_collision (A B L : ℤ) (hL : 0 ≤ L) :
    ∃ x0 x1 x2 x3 : ℤ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (A*x0^2+B*x0)+(A*x3^2+B*x3) = (A*x1^2+B*x1)+(A*x2^2+B*x2) := by
  by_cases hA : A=0
  · subst A
    refine ⟨L,L+1,L+2,L+3,le_rfl,by omega,by omega,by omega,?_⟩
    ring
  · by_cases hp : 0 < A
    · exact quadratic_pos A B L hp hL
    · have hn : 0 < -A := by omega
      obtain ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,he⟩ := quadratic_pos (-A) (-B) L hn hL
      have hi (x : ℤ) : (-A)*x^2+(-B)*x = -(A*x^2+B*x) := by ring
      simp only [hi] at he
      refine ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,?_⟩
      apply neg_injective
      simpa only [neg_add] using he

/-- Every integer polynomial of degree at most three has a collision on
    every nonnegative tail. -/
theorem degree_le_three_collision (A B C D L : ℤ) (hL : 0 ≤ L) :
    ∃ x0 x1 x2 x3 : ℤ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (A*x0^3+B*x0^2+C*x0+D)+(A*x3^3+B*x3^2+C*x3+D) =
      (A*x1^3+B*x1^2+C*x1+D)+(A*x2^3+B*x2^2+C*x2+D) := by
  by_cases hA : A=0
  · subst A
    obtain ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,he⟩ := quadratic_collision B C L hL
    refine ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,?_⟩
    simp only [zero_mul, zero_add]
    linarith only [he]
  · obtain ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,he⟩ := cubic_collision A B C L hA hL
    refine ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,?_⟩
    linarith only [he]

open Polynomial

theorem polynomial_le_three_collision (f : ℤ[X]) (hdeg : f.natDegree ≤ 3) (L : ℕ) :
    ∃ x0 x1 x2 x3 : ℕ, L ≤ x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      f.eval (x0:ℤ)+f.eval (x3:ℤ)=f.eval (x1:ℤ)+f.eval (x2:ℤ) := by
  obtain ⟨x0,x1,x2,x3,hx0,hx01,hx12,hx23,he⟩ :=
    degree_le_three_collision (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) L (by positivity)
  have hx00 : 0 ≤ x0 := by omega
  have hx10 : 0 ≤ x1 := by omega
  have hx20 : 0 ≤ x2 := by omega
  have hx30 : 0 ≤ x3 := by omega
  have he0 : (x0.toNat:ℤ)=x0 := Int.toNat_of_nonneg hx00
  have he1 : (x1.toNat:ℤ)=x1 := Int.toNat_of_nonneg hx10
  have he2 : (x2.toNat:ℤ)=x2 := Int.toNat_of_nonneg hx20
  have he3 : (x3.toNat:ℤ)=x3 := Int.toNat_of_nonneg hx30
  have heval (x : ℤ) : f.eval x =
      f.coeff 3*x^3+f.coeff 2*x^2+f.coeff 1*x+f.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
    simp [Finset.sum_range_succ]
    ring
  refine ⟨x0.toNat,x1.toNat,x2.toNat,x3.toNat,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (L:ℤ) ≤ (x0.toNat:ℤ) by simpa [he0] using hx0)
  · exact_mod_cast (show (x0.toNat:ℤ) < (x1.toNat:ℤ) by simpa [he0,he1] using hx01)
  · exact_mod_cast (show (x1.toNat:ℤ) < (x2.toNat:ℤ) by simpa [he1,he2] using hx12)
  · exact_mod_cast (show (x2.toNat:ℤ) < (x3.toNat:ℤ) by simpa [he2,he3] using hx23)
  · simp only [heval,he0,he1,he2,he3]
    exact he

theorem polynomial_le_three_not_injon (f : ℤ[X]) (hdeg : f.natDegree ≤ 3) :
    ¬ {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) => f.eval (a:ℤ)+f.eval (b:ℤ)) := by
  intro hinj
  obtain ⟨x0,x1,x2,x3,_,h01,h12,h23,he⟩ := polynomial_le_three_collision f hdeg 0
  have h03 : x0 < x3 := lt_trans h01 (lt_trans h12 h23)
  have hp : (x0,x3)=(x1,x2) := hinj h03 h12 he
  exact (ne_of_lt h01) (congrArg Prod.fst hp)

end IndependentSidonAgent



