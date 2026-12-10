import Submission.Bounds
import Submission.DensityLower
import Submission.DensityUpper

/-!
# Realization of rational excesses

Here the *excess* is the exponent minus one. Starting at the one-edge
rooted template, an anchored subdivision with `k` internal vertices sends
`x` to `1/(k+2-x)`. In the reverse direction the new denominator is at
most the old numerator, so these operations reach every rational excess.
-/

namespace E571
open Filter SimpleGraph Asymptotics

/-- The ratio determines the exponent of the algebraic lower construction;
the upper bound must hold for every fixed positive power. -/
private def Ready (x : ℝ) : Prop :=
  ∃ P : Template, 0 < P.nu ∧ P.nu ≤ P.ne ∧ (P.nu : ℝ) = P.ne * (1-x) ∧
    ∀ t : ℕ, 0 < t → (P.power t).Upper x

private theorem ready_zero : Ready 0 := by
  refine ⟨base, ?_, ?_, ?_, base_upper⟩ <;> simp [Template.ne, Template.nu]

private theorem ready_next (k : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (h : Ready x) :
    Ready (((k:ℝ)+2-x)⁻¹) := by
  obtain ⟨P,hu,hle,hr,hU⟩ := h
  have he := hu.trans_le hle
  have hn : (transform P k).nu = k * P.ne + P.nu := transform_nu P k
  have hd : (transform P k).ne = (k+1) * P.ne + P.nu := transform_ne P k
  have hf : (transform P k).ne = (transform P k).nu + P.ne := transform_ne_eq_nu_add_ne P k
  have hne : (k:ℝ)+2-x ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hd' : ((transform P k).ne : ℝ) = P.ne * ((k:ℝ)+2-x) := by
    rw [hd]; push_cast; rw [hr]; ring
  refine ⟨transform P k, by omega, by omega, ?_, fun t ht => upperStep P k t ht (Fintype.card_pos_iff.mp he) hx₀ hx₁ (hU t ht)⟩
  have hf' : ((transform P k).ne : ℝ) = (transform P k).nu + (P.ne:ℝ) := by exact_mod_cast hf
  rw [mul_sub,mul_one,hd',mul_assoc,mul_inv_cancel₀ hne,mul_one,← hd']
  linarith

private theorem ready_frac (q p : ℕ) (hpq : p < q) : Ready ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp₀ : p = 0
    · simpa [hp₀] using ready_zero
    have hp := Nat.pos_of_ne_zero hp₀
    have hdiv := Nat.div_pos (show p ≤ q-1 by omega) hp
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hdiv.ne'
    let r := p-1-(q-1)%p
    have hmod := Nat.mod_lt (q-1) hp
    have hr : r < p := by dsimp only [r]; omega
    have eqn : (k+2)*p = q+r := by
      have h := Nat.mod_add_div (q-1) p
      rw [hk, Nat.mul_succ] at h
      rw [Nat.add_mul, Nat.mul_comm k p]
      dsimp only [r]; omega
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
    have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (hp.trans hpq)
    have heq : ((k:ℝ)+2)*p = q+(r:ℝ) := by exact_mod_cast eqn
    have heq' : (k:ℝ)+2-(r:ℝ)/p = (q:ℝ)/p := by field_simp; linarith
    have hstep := ready_next k (x:=(r:ℝ)/p) (by positivity)
      ((div_lt_one hp').mpr (by exact_mod_cast hr)) (ih p hpq r hr)
    rwa [heq',inv_div] at hstep

private theorem theta_of_ready_power (S : Shape) {x c : ℝ} (hu : S.Upper x) (hc : 0 < c)
    (hl : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1+x) ≤ (extremalNumber n S.graph : ℝ)) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n S.graph : ℝ)) (fun n : ℕ => (n:ℝ)^(1+x)) := by
  obtain ⟨C,hC,h⟩ := upper_all_orders S hu
  constructor
  · apply isBigO_iff'.mpr ⟨C,hC,.of_forall (fun n => ?_)⟩
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using h n
  · apply isBigO_iff''.mpr ⟨c,hc,?_⟩
    filter_upwards [hl] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

/-- The three-leaf star is absent in every cycle (and has a linear upper bound). -/
private theorem base_cycle_bound (m : ℕ) :
    m+3 ≤ extremalNumber (m+3) (base.power 3).graph := by
  let G := cycleGraph (m+3)
  have hf : (base.power 3).graph.Free G := by
    rintro ⟨f⟩
    let a : (base.power 3).V := .inl ()
    let g (i : Fin 3) : G.neighborSet (f a) :=
      ⟨f (.inr (i,())), f.toHom.map_adj (Or.inl ⟨(i,()),rfl,rfl⟩)⟩
    have hi : Function.Injective g := by
      intro i j he
      have he' := f.injective (congrArg Subtype.val he : f (.inr (i,())) = f (.inr (j,())))
      exact congrArg Prod.fst (Sum.inr.inj he')
    have := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin, G.card_neighborSet_eq_degree, cycleGraph_degree_three_le] at this
    omega
  have hc := G.sum_degrees_eq_twice_card_edges
  simp only [G, cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hc
  have hb := card_edgeFinset_le_extremalNumber hf
  simp only [Fintype.card_fin] at hb
  dsimp only [G] at hb
  omega

private theorem linear_case : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ)^(1:ℝ)) := by
  apply finWitness (base.power 3)
  have h := theta_of_ready_power (base.power 3) (x:=0) (c:=1) (base_upper 3 (by decide)) zero_lt_one
  simp only [add_zero, one_mul] at h
  apply h
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  rw [Real.rpow_one]
  exact_mod_cast base_cycle_bound m

theorem realization (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ)^(α:ℝ)) := by
  rcases eq_or_lt_of_le h₁ with rfl | h₁
  · simpa only [Rat.cast_one] using linear_case
  let β : ℚ := α-1
  let x : ℝ := (β:ℝ)
  have hβ : 0 < β := sub_pos.mpr h₁
  have hβ' : β < 1 := by dsimp only [β]; linarith
  have hx : 0 < x := by dsimp only [x]; exact_mod_cast hβ
  have hx' : x < 1 := by dsimp only [x]; exact_mod_cast hβ'
  have hcast : (β.num.toNat : ℝ) / β.den = x := by
    dsimp only [x]; rw [Rat.cast_def]
    congr 1; exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hβ.le)
  have hpq : β.num.toNat < β.den := by
    rw [← hcast] at hx'
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr β.den_pos)).mp hx'
  obtain ⟨P,hu,hle,hr,hU⟩ : Ready x := hcast ▸ ready_frac _ _ hpq
  have he : (0:ℝ) < P.ne := Nat.cast_pos.mpr (hu.trans_le hle)
  have hlt : P.nu < P.ne := by
    have hh : (P.nu:ℝ) < P.ne := by rw [hr]; nlinarith only [mul_pos he hx]
    exact_mod_cast hh
  have hxid : (P.nz:ℝ) / P.ne = x := by
    rw [Template.nz,Nat.cast_sub hle,hr]
    apply (div_eq_iff he.ne').mpr; ring
  obtain ⟨t,ht,c,hc,hl⟩ := lower_all_orders P hu hlt (finiteFree P hu hle)
  rw [hxid] at hl
  have hα : (α:ℝ) = 1+x := by dsimp [x,β]; push_cast; ring
  rw [hα]
  exact finWitness _ (theta_of_ready_power _ (hU t ht) hc hl)

end E571
