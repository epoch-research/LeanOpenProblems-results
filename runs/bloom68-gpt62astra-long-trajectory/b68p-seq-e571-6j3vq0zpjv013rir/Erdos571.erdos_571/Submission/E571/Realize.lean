import Submission.E571.Construct
import Submission.E571.Heavy
import Submission.E571.Light
import Submission.E571.Regular
import Submission.E571.Lower

/-!
# Rational recursion and matching bounds

Starting with the marked edge, the length-`k` two-apex substitution transforms the
excess exponent `s` to `1 / (k+1-s)`. The new private-vertex and private-edge
counts give exactly the same transformation for the exponent of the algebraic lower
bound. A division step reduces the denominator of any target excess to its numerator.
-/

namespace E571
open SimpleGraph Filter Asymptotics

/-- The private counts give the prescribed excess, and all the powers have the upper
bound. The power used for the lower bound will be fixed *after* this recursion. -/
private def Attains (s : ℝ) : Prop :=
  ∃ R : Rooted, 0 < R.a ∧ R.a ≤ R.b ∧ 1 - (R.a : ℝ) / R.b = s ∧
    ∀ t : ℕ, 2 ≤ t → Nonempty (R.power t).E ∧ (R.power t).graph.Connected ∧ (R.power t).Upper s

private theorem attains_zero : Attains 0 := by
  refine ⟨base, by simp, by simp, by simp, fun t ht => ?_⟩
  exact ⟨base_power_edge (by omega), base_power_connected t, base_power_upper t⟩

private theorem attains_step {s : ℝ} (hs : Attains s) (k : ℕ) (hk : 1 ≤ k) :
    Attains (1 / ((k : ℝ) + 1 - s)) := by
  rcases hs with ⟨R, ha, hab, heq, hp⟩
  have ha' : 0 < (R.a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (R.b : ℝ) := by exact_mod_cast ha.trans_le hab
  have hab' : (R.a : ℝ) ≤ R.b := by exact_mod_cast hab
  have hs₀ : 0 ≤ s := by linarith [(div_le_one hb').2 hab']
  have hs₁ : s < 1 := by linarith [div_pos ha' hb']
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 1 < (k : ℝ) + 1 - s := by linarith
  have hs'₀ : 0 < 1 / ((k : ℝ) + 1 - s) := by positivity [lt_trans zero_lt_one hd]
  have hs'₁ : 1 / ((k : ℝ) + 1 - s) < 1 := (div_lt_one (lt_trans zero_lt_one hd)).mpr hd
  refine ⟨subst R k, ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [subst_a]; omega
  · rw [subst_a, subst_b]
    have h₁ : (k - 1) * R.b ≤ k * R.b := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [subst_a, subst_b, ← heq, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hk, Nat.cast_one]
    have hd₁ : 0 < (k : ℝ) * R.b + R.a := by positivity
    have hh : (k : ℝ) + 1 - (1 - R.a / (R.b : ℝ)) = (k * R.b + R.a : ℝ) / R.b := by
      field_simp; ring
    rw [hh, one_div_div]
    field_simp; ring
  · obtain ⟨edge, connected, upper⟩ := hp t ht
    refine ⟨subst_power_edge edge, subst_power_connected hk edge, subst_power_upper ?_⟩
    exact layoutForces_of_regularForces hs'₀ hs'₁ <|
      regularForces_of_heavyStep hk hs₀ hs₁ connected upper (heavyStep _ k)

/-- Euclidean descent, allowing unreduced representations and the zero numerator. -/
private theorem attains_div (q p : ℕ) (hpq : p < q) : Attains ((p : ℝ) / q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    rcases eq_or_lt_of_le (Nat.zero_le p) with hp|hp
    · subst p; simpa using attains_zero
    let k := (q-1) / p
    let r := (q-1) % p + 1
    have hk : 1 ≤ k := Nat.div_pos (by omega) hp
    have hr₀ : 0 < r := Nat.succ_pos _
    have hr₁ : r ≤ p := by have := Nat.mod_lt (q-1) hp; omega
    have hq : q = k * p + r := by
      have h := Nat.mod_add_div (q-1) p
      dsimp [k,r]; rw [Nat.mul_comm]; omega
    have hsub := ih p hpq (p-r) (by omega)
    have hit := attains_step hsub k hk
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (hp.trans hpq)
    have he : (q : ℝ) = (k : ℝ)*p + r := by exact_mod_cast hq
    have hr : ((p-r : ℕ) : ℝ) = (p : ℝ) - r := Nat.cast_sub hr₁
    have hd : (k : ℝ) + 1 - (p-r : ℕ) / (p : ℝ) = q / p := by
      rw [hr, he]; field_simp; ring
    rwa [hd, one_div_div] at hit

private theorem witness_of_attains {s : ℝ} (h : Attains s) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (1+s)) := by
  obtain ⟨R,ha,hab,heq,hp⟩ := h
  obtain ⟨t,ht,c,hc,hl⟩ := algebraic_lower_bound_of_counts R ha hab
  have e := (R.power t).graph.overFinIso rfl
  refine ⟨_, _, (colorable_congr e).mp (graph_isBipartite _), ?_⟩
  simp only [← extremalNumber_congr_right e]
  obtain ⟨C,hC,hupper⟩ := (hp t ht).2.2
  have he : 2 - (R.a : ℝ) / R.b = 1+s := by linarith only [heq]
  rw [he] at hl
  rw [IsTheta, isBigO_iff', isBigO_iff'']
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact ⟨⟨C,hC,.of_forall hupper⟩,c,hc,hl⟩

theorem rational_witness (α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let s := α - 1
  have hs : 0 ≤ s := sub_nonneg.mpr hα
  have hs' : s < 1 := by dsimp [s]; linarith
  let p := s.num.toNat
  have hp : (p : ℤ) = s.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs)
  have hc : (s : ℝ) = (p : ℝ) / s.den := by rw [Rat.cast_def, ← hp, Int.cast_natCast]
  have hd : 0 < (s.den : ℝ) := by exact_mod_cast s.den_pos
  have hpq : p < s.den := by
    have h : (s : ℝ) < 1 := by exact_mod_cast hs'
    rw [hc, div_lt_one hd] at h
    exact_mod_cast h
  have eq : 1 + (p : ℝ) / s.den = (α : ℝ) := by rw [← hc]; simp [s]
  simpa only [eq] using witness_of_attains (attains_div s.den p hpq)

end E571
