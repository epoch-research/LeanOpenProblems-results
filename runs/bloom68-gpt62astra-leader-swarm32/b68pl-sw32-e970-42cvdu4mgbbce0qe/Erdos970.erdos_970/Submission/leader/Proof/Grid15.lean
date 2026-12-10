import FormalConjecturesUtil
import Submission.Proof.Scalar7

/-! Exact real-to-integer rounding certificate for the finite costed-prime budget (500 shelves). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ShelfGrid15
abbrev J : ℕ := 500
abbrev S : ℕ := 10^8
structure Vec where
  z : ℕ  -- floor budget gauge for zeroth moment
  m : ℕ  -- first moment gauge, microscopic endpoint included
  e : ℕ  -- exponential moment gauge
  deriving Inhabited, Repr

def up (x y : ℕ) : ℕ := x/y+1

/-- Bin j runs 1…J, with cost (j+1)/J. 1/(j+J−2) is an upper prime mass.
`rate` is the gap-ratio numerator in the reset jump upper. exp(2(j+1)/J) is
bounded using squared convex interpolation by (1+(9/5)(j+1)/J)^2. -/
def advance (j : ℕ) (v : Vec) : Vec :=
  let m := j+J-2
  let d := 4*J+3*j+8
  let Q := j+1
  let H := if j=1 then 2 else 1
  let rate := d-4*(j/2-3)
  let z := up ((v.z*(J*d)+S*H*rate)*m) ((m-1)*J*d)
  let k := up (v.m*((m*J)*J*d) + Q*z*(J*d) + S*(m*Q*H*rate)) ((m-1)*J*J*d)
  let a := (5*J+9*Q)^2
  let b := (5*J)^2
  let e := up (m*(v.e*(b*J)+S*H*a)) ((m*b-a)*J)
  ⟨z,k,e⟩

def cert : ℕ → Vec
| 0 => ⟨0,0,0⟩
| j+1 => advance (j+1) (cert j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked : (cert J).m ≤ 758 * S / 1000 ∧ (cert J).e ≤ 15*S := by decide +kernel

private theorem nat_up (x y : ℕ) (hy : 0<y) : (x:ℝ)/(y:ℝ) ≤ (up x y :ℕ) := by
  have hn := Nat.lt_mul_div_succ x hy
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  dsimp [up]
  exact_mod_cast (mul_comm y (x/y+1) ▸ hn.le : x ≤ (x/y+1)*y)

/-- Exact integer shelf parameters. -/
def parM (j : ℕ) := j+J-2
def parD (j : ℕ) := 4*J+3*j+8
def parQ (j : ℕ) := j+1
def parH (j : ℕ) := if j=1 then 2 else 1
def parA (j : ℕ) := parD j - 4*(j/2-3)
def parE (j : ℕ) := (5*J+9*parQ j)^2
def parF : ℕ := (5*J)^2

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
/-- From the three linear inequalities for the scaled, grouped atomic moments to
strict explicit terminal ceilings. The scaling is by S. -/
theorem budget (z m e : ℕ → ℝ) (h0 : z 0≤0 ∧ m 0≤0 ∧ e 0≤0)
    (hu : ∀ j ∈ Finset.Icc 1 J,
      z j * (((parM j-1)*J*parD j:ℕ):ℝ) ≤ (z (j-1)*((J*parD j:ℕ):ℝ)+((S*parH j*parA j:ℕ):ℝ))*parM j ∧
      m j * (((parM j-1)*J*J*parD j:ℕ):ℝ) ≤ m (j-1)*((parM j*J*J*parD j:ℕ):ℝ) +
        (parQ j:ℝ)*z j*((J*parD j:ℕ):ℝ) + ((S*(parM j*parQ j*parH j*parA j):ℕ):ℝ) ∧
      e j * (((parM j*parF-parE j)*J:ℕ):ℝ) ≤ (parM j:ℝ)*(e (j-1)*((parF*J:ℕ):ℝ)+((S*parH j*parE j:ℕ):ℝ))) :
    m J / S ≤ 0.758 ∧ e J / S ≤ 15 := by
  have step : ∀ j ≤ J, z j ≤ ((cert j).z:ℝ) ∧ m j ≤ ((cert j).m:ℝ) ∧ e j ≤ ((cert j).e:ℝ) := by
    intro n
    induction n with
    | zero => intro; simpa [cert] using h0
    | succ n ih =>
      intro nh
      obtain ⟨hz,hm,he⟩ := ih (by omega)
      obtain ⟨az,am,ae⟩ := hu (n+1) (Finset.mem_Icc.mpr ⟨by omega,nh⟩)
      simp only [Nat.add_sub_cancel] at az am ae
      let M := parM (n+1); let D := parD (n+1); let Q := parQ (n+1)
      let H := parH (n+1); let A := parA (n+1); let P := parE (n+1); let F := parF
      have hM : 2 ≤ M := by dsimp [M,parM,J]; omega
      have hD : 0 < D := by dsimp [D,parD,J]; omega
      have hj : 0 < J := by decide
      have hd0 : 0 < (M-1)*J*D := by
        have : 0 < M-1 := by omega
        positivity
      have hd1 : 0 < (M-1)*J*J*D := by
        have : 0 < M-1 := by omega
        positivity
      have hp : P < M*F := by
        have hN : n<500 := by change n+1≤500 at nh; omega
        have hQ : Q ≤ 501 := by dsimp [Q,parQ]; omega
        have hp0 : P ≤ (5*J+9*501)^2 := by change (5*J+9*Q)^2 ≤_; gcongr
        have hMF : 499*F ≤ M*F := by
          gcongr
          dsimp [M,parM,J]; omega
        have hball : (5*J+9*501)^2 < 499*F := by norm_num [F,parF,J]
        omega
      have hd2 : 0 < (M*F-P)*J := by
        have : 0<M*F-P := by omega
        positivity
      have rz : z (n+1) ≤ ((cert (n+1)).z:ℝ) := by
        change _ ≤ (up (((cert n).z*(J*D)+S*H*A)*M) ((M-1)*J*D):ℝ)
        refine le_trans ((le_div_iff₀ (by exact_mod_cast hd0)).2 (le_trans az ?_)) (nat_up _ _ hd0)
        push_cast
        gcongr
      have rm : m (n+1) ≤ ((cert (n+1)).m:ℝ) := by
        change _ ≤ (up ((cert n).m*(M*J*J*D)+Q*(cert (n+1)).z*(J*D)+S*(M*Q*H*A)) ((M-1)*J*J*D):ℝ)
        refine le_trans ((le_div_iff₀ (by exact_mod_cast hd1)).2 (le_trans am ?_)) (nat_up _ _ hd1)
        push_cast
        gcongr
      have re : e (n+1) ≤ ((cert (n+1)).e:ℝ) := by
        change _ ≤ (up (M*((cert n).e*(F*J)+S*H*P)) ((M*F-P)*J):ℝ)
        refine le_trans ((le_div_iff₀ (by exact_mod_cast hd2)).2 (le_trans ae ?_)) (nat_up _ _ hd2)
        push_cast
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_right he
        exact mul_nonneg (Nat.cast_nonneg F) (Nat.cast_nonneg J)
      exact ⟨rz,rm,re⟩
  obtain ⟨_,hm,he⟩ := step J le_rfl
  have hm' : m J ≤ ((758*S/1000:ℕ):ℝ) := hm.trans (by exact_mod_cast checked.1)
  have he' : e J ≤ ((15*S:ℕ):ℝ) := he.trans (by exact_mod_cast checked.2)
  constructor <;> norm_num [S] at hm' he' ⊢ <;> linarith

open Real Set
/-- The polynomial price used in the third coordinate dominates the actual exp step. -/
theorem exp_gauge (x:ℝ) (hx : 0≤x) (hX : x ≤ 501/500) :
    exp (2*x) ≤ (1+(9/5)*x)^2 := by
  let t : ℝ := 501/500
  have ht : 0 < t := by norm_num [t]
  have her : exp t < 1 + (9/5)*t := by
    rw [show t=1+1/500 by norm_num [t],exp_add]
    have hδ := exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1/500 by norm_num) (show (1:ℝ)/500 < 1 by norm_num)
    calc
      _ ≤ 2.719 * (1/(1-1/500)) := mul_le_mul (by linarith [Real.exp_one_lt_d9]) hδ (exp_pos _).le (by norm_num)
      _ < _ := by norm_num
  have H := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ t)
    (show 0≤1-x/t by linarith [(div_le_one ht).2 hX]) (div_nonneg hx ht.le)
    (show 1-x/t+x/t=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,div_mul_cancel₀ x ht.ne'] at H
  have hu : exp x ≤ 1+9/5*x := by
    have h := mul_le_mul_of_nonneg_left her.le (div_nonneg hx ht.le)
    field_simp at H h
    nlinarith
  rw [show 2*x=x+x by ring,exp_add,←sq]
  exact pow_le_pow_left₀ (exp_pos _).le hu _

#print axioms exp_gauge
#print axioms checked
#print axioms budget
end Erdos970.ShelfGrid15
