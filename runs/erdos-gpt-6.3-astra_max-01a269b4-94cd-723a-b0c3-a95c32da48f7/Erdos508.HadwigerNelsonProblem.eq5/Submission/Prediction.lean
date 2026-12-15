import Submission.Harmonic

/-!
# The Gaussian rotation and observations

The rotation `rho` permits a five-way extension at each step. We observe
the values of a character in two perpendicular directions. Along with the
initial observation we may also observe its subdivisions by denominators
prime to five.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace HN.Harm

def rho : A := (3 + 4 * ii) / 5

lemma rho_mul : (5 : A) * rho = 3 + 4 * ii := by unfold rho; ring
lemma rho_rel : (2 - ii) * rho = 2 + ii := by
  unfold rho
  linear_combination -(4/5) * ii_sq

@[simp] lemma norm_rho : ‖rho‖ = 1 := by
  rw [← norm_coeA, rho]
  push_cast
  rw [norm_div]
  have h5 : ‖(5:ℂ)‖ = 5 := by simp
  have h : ‖3 + 4 * Complex.I‖ ^ 2 = 25 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  rw [coe_ii,h5]; nlinarith [norm_nonneg (3 + 4 * Complex.I)]

lemma rho_ne : rho ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rho]; norm_num)

abbrev Obs := ℂ × ℂ

def obs (z : A) (χ : X) : Obs := (ev z χ, ev (ii*z) χ)

@[fun_prop] lemma continuous_obs (z : A) : Continuous (obs z) :=
  (continuous_ev z).prodMk (continuous_ev _)

@[simp] lemma obs_act (z u : A) (χ : X) : obs z (act u χ) = obs (u*z) χ := by
  simp [obs, mul_left_comm]

@[simp] lemma obs_one (z : A) : obs z 1 = (1,1) := by simp [obs, ev]

lemma obs_div (z : A) (χ ψ : X) :
    obs z (χ / ψ) = (1,1) ↔ obs z χ = obs z ψ := by
  simp only [obs, Prod.mk.injEq, ev, AddChar.div_apply', Circle.coe_div,
    div_eq_one_iff_eq (Circle.coe_ne_zero _)]

abbrev Den := {d : ℕ // d.Coprime 5}

lemma den_ne (d : Den) : (d.val : A) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (fun h => by have := d.2; rw [h] at this; simp at this)

def base (χ : X) (d : Den) : Obs := obs (1 / (d.val : A)) χ

def traj (χ : X) (n : ℕ) : Obs := obs (rho^n) χ

@[fun_prop] lemma continuous_base : Continuous base := continuous_pi fun _ => continuous_obs _
@[fun_prop] lemma continuous_traj : Continuous traj := continuous_pi fun _ => continuous_obs _

def Predicts (K : Set X) : Prop := ∀ χ ∈ K, ∀ ψ ∈ K, base χ = base ψ → traj χ = traj ψ

end HN.Harm
