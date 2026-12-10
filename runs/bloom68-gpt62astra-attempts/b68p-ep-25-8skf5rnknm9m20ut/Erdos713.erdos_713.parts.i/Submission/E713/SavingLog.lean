import Submission.E713.Mild

/-! # Finite-order exponent calculus

`lg n m` is monotone on *natural* counts even at zero. A sum costs one
`log_n 2` in the upper exponent; every bounded constant is charged to the
same positive error. Products on a lower bound require positive factors.
-/
namespace E713.SavingProof
open MildProof Filter
noncomputable section

def lg (n x : ℕ) : ℝ := Real.logb n x

@[simp] lemma lg_zero (n : ℕ) : lg n 0 = 0 := by simp [lg]
lemma lg_nn {n : ℕ} (hn : 1 < n) (x : ℕ) : 0 ≤ lg n x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx; simp
  exact Real.logb_nonneg (by exact_mod_cast hn) (by exact_mod_cast hx)
lemma lg_mono {n x y : ℕ} (hn : 1 < n) (h : x ≤ y) : lg n x ≤ lg n y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx; simpa using lg_nn hn y
  exact Real.logb_le_logb_of_le (by exact_mod_cast hn) (by exact_mod_cast hx) (by exact_mod_cast h)
lemma lg_pow (n x k : ℕ) : lg n (x^k) = k*lg n x := by simp only [lg,Nat.cast_pow,Real.logb_pow]
lemma lg_times {n x y : ℕ} (hx : 0 < x) (hy : 0 < y) : lg n (x*y) = lg n x + lg n y := by
  simp only [lg,Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr hx : (0:ℝ)<x).ne' (Nat.cast_pos.mpr hy : (0:ℝ)<y).ne']
lemma lg_times_le {n : ℕ} (hn : 1 < n) (x y : ℕ) : lg n (x*y) ≤ lg n x + lg n y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx; simpa using lg_nn hn y
  rcases Nat.eq_zero_or_pos y with rfl | hy; simpa using lg_nn hn x
  exact (lg_times hx hy).le
lemma lg_add_le {n : ℕ} (hn : 1 < n) (x y : ℕ) : lg n (x+y) ≤ lg n 2 + max (lg n x) (lg n y) := by
  have ht : x+y ≤ 2*max x y := by omega
  exact (lg_mono hn ht).trans ((lg_times_le hn ..).trans (by rcases le_total x y with h|h <;> simp [h,lg_mono hn h]))
lemma pos_of_lg {n x : ℕ} (h : 0 < lg n x) : 0 < x := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h

structure Scale (n : ℕ) (e : ℝ) : Prop where
  hn : 1 < n
  pos : 0 < e
  small : ∀ m : ℕ, m ≤ 20000 → lg n m ≤ e
  logB : lg n (levels (n^2)) ≤ e

variable {n x y : ℕ} {e a b : ℝ}
lemma Scale.logN (s : Scale n e) : lg n n ≤ 1 := (Real.logb_self_eq_one (by exact_mod_cast s.hn : 1 < (n : ℝ))).le
lemma Scale.logB' (s : Scale n e) : lg n (levels n) ≤ e := (lg_mono s.hn
  (Nat.succ_le_succ (Nat.log_mono_right (by nlinarith only [s.hn] : n ≤ n^2)))).trans s.logB
lemma Scale.add (s : Scale n e) (hx : lg n x ≤ a) (hy : lg n y ≤ b) :
    lg n (x+y) ≤ e + max a b := (lg_add_le s.hn ..).trans (add_le_add (s.small _ (by decide)) (max_le_max hx hy))
lemma Scale.mul (s : Scale n e) (hx : lg n x ≤ a) (hy : lg n y ≤ b) :
    lg n (x*y) ≤ a+b := (lg_times_le s.hn ..).trans (add_le_add hx hy)
lemma Scale.pow (k : ℕ) (hx : lg n x ≤ a) : lg n (x^k) ≤ k*a := (lg_pow ..).le.trans (by gcongr)

open Lean Meta Elab Tactic in
/-- Produce a proof of the max-plus upper bound, recursing on the syntax of
natural-number arithmetic (without unfolding the graph counts themselves). -/
private partial def upperProof (sc n x : Expr) : MetaM Expr := do
  if x == n then return ← mkAppM ``Scale.logN #[sc]
  if x.isAppOf ``levels then
    if x.appArg! == n then return ← mkAppM ``Scale.logB' #[sc]
    if ← isDefEq x.appArg! (← mkAppM ``HPow.hPow #[n, mkNatLit 2]) then
      return ← mkAppM ``Scale.logB #[sc]
  if x.isAppOf ``OfNat.ofNat || x.isRawNatLit then
    return ← mkAppM ``Scale.small #[sc, x, ← mkDecideProof (← mkAppM ``LE.le #[x,mkNatLit 20000])]
  if x.isAppOf ``HAdd.hAdd || x.isAppOf ``HMul.hMul then
    let f := if x.isAppOf ``HAdd.hAdd then ``Scale.add else ``Scale.mul
    return ← mkAppM f #[sc, ← upperProof sc n x.appFn!.appArg!, ← upperProof sc n x.appArg!]
  if x.isAppOf ``HPow.hPow then
    return ← mkAppM ``Scale.pow #[x.appArg!, ← upperProof sc n x.appFn!.appArg!]
  return ← mkAppM ``le_refl #[← mkAppM ``lg #[n,x]]

open Lean Meta Elab Tactic in
/-- Log an inequality between counts and expand its upper side. -/
elab "logged " nam:ident " := " sc:term "; " h:term : tactic => withMainContext do
  let s ← elabTerm sc none
  let v ← elabTerm h none
  let h' ← mkAppM ``lg_mono #[← mkAppM ``Scale.hn #[s],v]
  let rhs := (← inferType h').appArg!
  let hu ← upperProof s rhs.appFn!.appArg! rhs.appArg!
  let pf ← mkAppM ``le_trans #[h',hu]
  liftMetaTactic1 fun g ↦ do return (← g.note nam.getId pf).2

lemma eventually_scale {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, Scale n e := by
  have hn : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_gt_atTop 1
  have hconst (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^(e/2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < e/2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [hn,hconst 20000,hconst (1+2/((e/2)*Real.log 2))] with n hn hc hb
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨hn,he,fun m hm ↦ (lg_mono hn hm).trans ?_,?_⟩
  · apply (Real.logb_le_iff_le_rpow h1 (by norm_num : 0 < ((20000:ℕ):ℝ))).mpr
    exact hc.trans (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith))
  · apply (Real.logb_le_iff_le_rpow h1 (by exact_mod_cast (Nat.zero_lt_succ _ : 0 < levels (n^2)))).mpr
    calc
      _ ≤ _ := levels_sq_le (by omega : 0 < n) (by positivity : 0 < e/2)
      _ ≤ (n : ℝ)^(e/2)*(n : ℝ)^(e/2) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : (0:ℝ)<n)]; congr 1; ring

end
end E713.SavingProof
