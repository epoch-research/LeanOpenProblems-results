import Submission.Shapes
import Submission.Lower

/-! # Realizing rational Turán exponents from the two-pole upper-bound step -/

namespace TuranReal

open Filter SimpleGraph

/-- The flower parameters are fixed before the number of petals is chosen. -/
private def Realizes (x : ℝ) : Prop :=
  ∃ r a b : ℕ, 0 < a ∧ a ≤ b ∧ x = 1 - (a : ℝ) / b ∧
    ∀ t : ℕ, 0 < t → ∃ F : Shape, Nonempty F.E ∧ Coherent F ∧
      Function.Injective (fun e : F.E => (F.src e, F.dst e)) ∧
      Nonempty (Flower F r a b t) ∧ Upper F x

private theorem realizes_zero : Realizes 0 := by
  refine ⟨1, 1, 1, by decide, le_rfl, by norm_num, ?_⟩
  intro t ht
  exact ⟨Star.shape t, Star.nonempty_edges t ht, Star.coherent t, Star.simple t,
    ⟨Star.flower t⟩, Star.upper t ht⟩

variable (step : ∀ (F : Shape) (h : ℕ) (x : ℝ), 0 ≤ x → x < 1 → Coherent F →
  Function.Injective (fun e : F.E => (F.src e, F.dst e)) → Upper F x →
  Upper (TwoPole.shape F h) (1 / ((h : ℝ) + 2 - x)))

include step in
private theorem realizes_next (h : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hx : Realizes x) :
    Realizes (1 / ((h : ℝ) + 2 - x)) := by
  obtain ⟨r, a, b, ha, hab, hex, make⟩ := hx
  refine ⟨r + 2, a + h * b, (h + 1) * b + a, by omega, ?_, ?_, ?_⟩
  · simp only [Nat.add_mul, Nat.one_mul]
    omega
  · have hd : 0 < (h : ℝ) + 2 - x := by
      linarith [Nat.cast_nonneg (α := ℝ) h]
    have hb : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
    have hd' : (0 : ℝ) < ((h : ℝ) + 1) * b + a := by positivity
    apply (div_eq_iff hd.ne').mpr
    rw [hex]
    push_cast
    field_simp [hb.ne', hd'.ne']
    ring
  · intro t ht
    obtain ⟨F, he, hc, hs, ⟨P⟩, hu⟩ := make t ht
    exact ⟨TwoPole.shape F h, TwoPole.nonempty_edges F h he, TwoPole.coherent F h he,
      TwoPole.simple F h hs, ⟨TwoPole.flower P h⟩, step F h x hx₀ hx₁ hc hs hu⟩

include step in
/-- Run the two-pole maps backwards. The fraction need not be reduced: the numerator
    of its predecessor is already strictly smaller. -/
private theorem realizes_fraction (p q : ℕ) (hpq : p < q) : Realizes ((p : ℝ) / q) := by
  induction p using Nat.strong_induction_on generalizing q with | h p ih =>
  by_cases hp : p = 0
  · simpa [hp] using realizes_zero
  have hp₀ : 0 < p := Nat.pos_of_ne_zero hp
  have hk : 1 ≤ (q - 1) / p := by
    rw [Nat.le_div_iff_mul_le hp₀, one_mul]
    omega
  obtain ⟨h, hh⟩ : ∃ h, (q - 1) / p = h + 1 := ⟨(q - 1) / p - 1, by omega⟩
  have hdiv := Nat.div_add_mod' (q - 1) p
  rw [hh] at hdiv
  have hm := Nat.mod_lt (q - 1) hp₀
  have hmul : (h + 2) * p = (h + 1) * p + p := by ring
  let s := (h + 2) * p - q
  have hs : s < p := by dsimp [s]; omega
  have hsum : s + q = (h + 2) * p := Nat.sub_add_cancel (by omega)
  have hsum' : (s : ℝ) + q = ((h : ℝ) + 2) * p := by exact_mod_cast hsum
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hden : (h : ℝ) + 2 - (s : ℝ) / p = (q : ℝ) / p := by
    field_simp [hp'.ne']
    linarith
  have hparent := ih s hs p hs
  have hnext := realizes_next step h (by positivity : 0 ≤ (s : ℝ) / p)
    ((div_lt_one hp').mpr (by exact_mod_cast hs)) hparent
  simpa only [hden, one_div_div] using hnext

include step in
private theorem realizes_rat (x : ℚ) (hx₀ : 0 ≤ x) (hx₁ : x < 1) : Realizes (x : ℝ) := by
  have hn := Rat.num_nonneg.mpr hx₀
  have hlt := Rat.num_lt_denom_iff.mpr hx₁
  have hpq : x.num.toNat < x.den := by omega
  have hnum : (x.num.toNat : ℝ) = x.num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [Rat.cast_def, ← hnum]
  exact realizes_fraction step _ _ hpq

private theorem shapeGraph_bipartite (F : Shape) : (shapeGraph F).IsBipartite := by
  refine ⟨Coloring.mk (fun u => finTwoEquiv.symm (F.side u)) ?_⟩
  rintro u v ⟨_, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ <;> simp [F.src_side, F.dst_side]

private theorem contained_of_occurs {F : Shape} {V : Type} {G : SimpleGraph V}
    (ho : Occurs F G) : shapeGraph F ⊑ G := by
  obtain ⟨f, hf⟩ := ho
  refine ⟨Hom.toCopy (⟨f, ?_⟩ : shapeGraph F →g G) f.injective⟩
  rintro u v ⟨_, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩
  · exact hf e
  · exact (hf e).symm

private theorem extremal_isBigO_of_upper {F : Shape} {x : ℝ} (hu : Upper F x) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (shapeGraph F) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + x)) := by
  obtain ⟨C, hC, force⟩ := hu
  refine Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall (fun n => ?_)⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg (shapeGraph F) (by positivity)).mpr
  intro G _ hfree
  exact le_of_not_gt fun hd => hfree (contained_of_occurs (force (Fin n) G hd))

include step in
/-- The two-pole upper-bound step suffices for the single-graph rational Turán conjecture. -/
theorem realization_of_step :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα₁ hα₂
  have hx : Realizes ((α : ℝ) - 1) := by
    simpa only [Rat.cast_sub, Rat.cast_one] using
      realizes_rat step (α - 1) (sub_nonneg.mpr hα₁) (by linarith)
  obtain ⟨r, a, b, ha, hab, hex, make⟩ := hx
  obtain ⟨t₀, lower⟩ := flower_lower r a b ha hab (ha.trans_le hab)
  obtain ⟨F, _, _, _, ⟨P⟩, hu⟩ := make (t₀ + 1) (Nat.succ_pos _)
  let e := (Fintype.equivFin F.V).symm
  let iso := Iso.comap e (shapeGraph F)
  refine ⟨_, (shapeGraph F).comap e, Colorable.of_hom iso.toHom (shapeGraph_bipartite F), ?_⟩
  simp_rw [extremalNumber_congr_right iso]
  constructor
  · simpa only [show 1 + ((α : ℝ) - 1) = α by ring] using extremal_isBigO_of_upper hu
  · simpa only [show 2 - (a : ℝ) / b = α by linarith] using lower _ (Nat.le_succ t₀) F P

end TuranReal
