import FormalConjecturesUtil

/-!
# The arithmetic of the guarded-corridor iteration

For the degree exponent `x = α - 1`, a corridor of length `k ≥ 1` acts by
`x ↦ 1 / (k + 1 - x)`.  Its inverse between consecutive reciprocal integers
strictly reduces the positive numerator.  The coordinate form of the induction
keeps the number of nonroots and number of edges of a rooted template integral.
-/

open Filter SimpleGraph Asymptotics
namespace Erdos571

/-- Realize every fraction `p / q` between zero and one by the corridor operations. -/
theorem corridor_fraction_induction (P : ℚ → Prop) (h0 : P 0)
    (hs : ∀ (x : ℚ), 0 ≤ x → x < 1 → P x → ∀ k : ℕ, 1 ≤ k → P (1 / ((k:ℚ) + 1 - x)))
    (p q : ℕ) (hpq : p < q) : P ((p : ℚ) / q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases hp0 : p = 0
    · simpa [hp0] using h0
    have hp : 0 < p := Nat.pos_of_ne_zero hp0
    let k := (q - 1) / p
    have hk : 1 ≤ k := Nat.div_pos (by omega) hp
    have hsmall : k * p < q := by have := Nat.div_mul_le_self (q - 1) p; dsimp [k]; omega
    have hlarge : q ≤ (k + 1) * p := by
      have hmod := Nat.mod_lt (q - 1) hp
      have hdiv := Nat.mod_add_div (q - 1) p
      rw [add_mul, one_mul, Nat.mul_comm k]
      change q ≤ p * ((q - 1) / p) + p
      omega
    let r := (k + 1) * p - q
    have hr : r < p := by dsimp [r]; rw [add_mul, one_mul]; omega
    have hpr : (0:ℚ) < p := by exact_mod_cast hp
    have hx : (r : ℚ) / p < 1 := (div_lt_one hpr).2 (by exact_mod_cast hr)
    have hh := hs ((r:ℚ)/p) (by positivity) hx (ih r hr p hr) k hk
    have heq : (1:ℚ) / ((k:ℚ)+1 - (r:ℚ)/p) = (p:ℚ) / q := by
      have hr' : (r:ℚ) = ((k:ℚ)+1) * p - q := by
        dsimp [r]; rw [Nat.cast_sub hlarge]; push_cast; rfl
      rw [hr']; field_simp; congr 1; abel
    rwa [heq] at hh

/-- The rational form, using fraction induction on the numerator of `x`. -/
theorem corridor_rational_induction (P : ℚ → Prop) (h0 : P 0)
    (hs : ∀ (x : ℚ), 0 ≤ x → x < 1 → P x → ∀ k : ℕ, 1 ≤ k → P (1 / ((k:ℚ) + 1 - x)))
    (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) : P x := by
  have hn : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx0)
  have hrepr : (x.num.toNat : ℚ) / x.den = x := hn ▸ x.num_div_den
  have hlt : x.num.toNat < x.den := by
    have h := (div_lt_one (show (0 : ℚ) < x.den by exact_mod_cast x.den_pos)).mp (hrepr ▸ hx1)
    exact_mod_cast h
  simpa only [hrepr] using corridor_fraction_induction P h0 hs x.num.toNat x.den hlt

/-- The fractional transformation agrees with the transformation of the two counts. -/
theorem corridor_step_exponent {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {a b k : ℕ} (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k) :
    (1:F) / ((k:F)+1-(1-(a:F)/b)) = 1 - ((a+(k-1)*b:ℕ):F) / ((a+k*b:ℕ):F) := by
  have hap : (0:F) < a := by exact_mod_cast ha
  have hbp : (0:F) < b := by exact_mod_cast ha.trans_le hab
  have hkp : (0:F) < k := by exact_mod_cast hk
  have hden : (k:F)+1-(1-(a:F)/b) = ((a:F)+k*b)/b := by field_simp; ring
  have hne : ((a:F)+k*b) ≠ 0 := by positivity
  rw [hden, one_div_div]
  push_cast; rw [Nat.cast_sub hk]; push_cast
  field_simp [hne]
  ring

/-- Given a seed with equal positive counts and the corridor transformation on counts,
there are integer counts for every specified *edge* exponent `α ∈ [1,2)`. -/
theorem corridor_count_induction (P : ℕ → ℕ → Prop)
    {a₀ : ℕ} (hpos₀ : 0 < a₀) (h0 : P a₀ a₀)
    (hs : ∀ a b k : ℕ, 0 < a → a ≤ b → 1 ≤ k → P a b → P (a+(k-1)*b) (a+k*b))
    (α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ α = 2 - (a:ℚ)/b := by
  let Q (x : ℚ) := ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ x = 1 - (a:ℚ)/b
  have hzero : Q 0 := ⟨a₀, a₀, hpos₀, le_rfl, h0, by simp [Nat.ne_of_gt hpos₀]⟩
  have hstep (x : ℚ) (_hx0 : 0 ≤ x) (_hx1 : x < 1) (hx : Q x) (k : ℕ) (hk : 1 ≤ k) :
      Q (1 / ((k:ℚ)+1-x)) := by
    obtain ⟨a,b,ha,hab,ht,rfl⟩ := hx
    have hb := ha.trans_le hab
    have hnew := hs a b k ha hab hk ht
    refine ⟨a+(k-1)*b, a+k*b, by omega, Nat.add_le_add_left (Nat.mul_le_mul_right b (by omega)) _, hnew, ?_⟩
    exact corridor_step_exponent ha hab hk
  obtain ⟨a,b,ha,hab,ht,he⟩ := corridor_rational_induction Q hzero hstep (α-1) (by linarith) (by linarith)
  exact ⟨a,b,ha,hab,ht,by linarith⟩

/-- Package pointwise upper bounds as big-O estimates. -/
theorem graph_bound_isBigO {W : Type*} (J : SimpleGraph W) {β C : ℝ}
    (h : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ C * (n:ℝ)^β) :
    (fun n : ℕ ↦ (extremalNumber n J : ℝ)) =O[atTop] (fun n : ℕ ↦ (n:ℝ)^β) := by
  apply IsBigO.of_bound C
  filter_upwards with n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h n

/-- Transport a two-sided power bound and a bicoloring along a finite relabeling. -/
theorem finWitnessOfBounds {W : Type*} [Fintype W] (J : SimpleGraph W) (hJ : J.IsBipartite)
    (β : ℝ)
    (hu : (fun n : ℕ ↦ (extremalNumber n J : ℝ)) =O[atTop] (fun n : ℕ ↦ (n:ℝ)^β))
    (hl : (fun n : ℕ ↦ (n:ℝ)^β) =O[atTop] (fun n : ℕ ↦ (extremalNumber n J : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^β) := by
  classical
  let e := Fintype.equivFin W
  let H := J.map e.toEmbedding
  let iso : J ≃g H := Iso.map e J
  refine ⟨Fintype.card W, H, Colorable.of_hom iso.symm.toHom hJ, ?_⟩
  simpa only [← extremalNumber_congr_right iso] using (show _ =Θ[atTop] _ from ⟨hu,hl⟩)

end Erdos571
