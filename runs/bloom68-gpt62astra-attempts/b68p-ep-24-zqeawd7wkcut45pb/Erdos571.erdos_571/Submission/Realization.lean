import Submission.Fan
import Submission.Heavy
import Submission.Nice
import Submission.Lift
import Submission.Regular
import Submission.Transform

/-! # Rational exponents by iteration

A template realizes `1+x` if its rooted powers satisfy the upper bound at
that exponent, and the ratio of its private vertices to its edges is `1-x`.
The latter is exactly the ratio used in the polynomial lower bound. A
subdivision with `k` internal vertices per edge, followed by the two-anchor
operation, sends the fractional part `x` to `1 / (k + 2 - x)`.
-/
namespace E571
noncomputable section
open SimpleGraph Fintype Finset
open scoped Classical

/-- Upper bounds on positive clean powers, together with their lower-bound parameter. -/
structure Realizer (x : ℝ) where
  R : Type
  U : Type
  E : Type
  [fR : Fintype R]
  [fU : Fintype U]
  [fE : Fintype E]
  P : Root R U E
  positive : 0 < card U
  le_edges : card U ≤ card E
  ratio : x = 1 - (card U : ℝ) / (card E : ℝ)
  upper : ∀ h, 1 ≤ h → (P.power h).Upper (1+x)

attribute [instance] Realizer.fR Realizer.fU Realizer.fE

/-- The rooted edge: its positive powers are stars. -/
private def seedPattern : Root Unit Unit Unit where
  l _ := .inl ()
  r _ := .inr ()
  side := Sum.elim (fun _ => false) (fun _ => true)
  sl := fun _ => rfl
  sr := fun _ => rfl
  uniq := fun _ _ _ => Subsingleton.elim ..
  privEnd := fun _ => Or.inr ⟨(), rfl⟩

private lemma star_occ {W : Type} [Fintype W] (G : SimpleGraph W) (c : W → Bool)
    (hc : Proper G c) (h : ℕ) (v : W) (hv : h ≤ G.degree v) :
    (seedPattern.power h).Occ G c := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := G.neighborSet v)
    (by simpa [G.card_neighborSet_eq_degree] using hv)
  let f : Unit ⊕ (Fin h × Unit) ↪ W := {
    toFun := Sum.elim (fun _ => v) (fun t => (g t.1).val)
    inj' := by
      rintro (⟨⟩|⟨i,⟨⟩⟩) (⟨⟩|⟨j,⟨⟩⟩) he
      · rfl
      · exact False.elim ((g j).property.ne he)
      · exact False.elim ((g i).property.ne he.symm)
      · have hij : i = j := g.injective (Subtype.ext he)
        subst j; rfl }
  refine ⟨f, c v, ?_, ?_⟩
  · rintro (⟨⟩|⟨i,⟨⟩⟩)
    · rfl
    · change c (g i).val = !(c v)
      have hne : c v ≠ c (g i).val := hc (g i).property
      cases hx : c v <;> cases hy : c (g i).val <;> simp_all
  · rintro ⟨i,⟨⟩⟩
    exact (g i).property

private def baseRealizer : Realizer 0 where
  R := Unit
  U := Unit
  E := Unit
  P := seedPattern
  positive := by simp
  le_edges := le_rfl
  ratio := by norm_num
  upper := by
    intro h _
    refine ⟨h, by positivity, ?_⟩
    intro W _ G c hc hf
    have hd (x : W) : G.degree x ≤ h := le_of_lt (lt_of_not_ge (fun hn => hf (star_occ G c hc h x hn)))
    have hs : 2 * G.edgeFinset.card ≤ card W * h := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simpa using Finset.sum_le_sum (s := univ) (fun x _ => hd x)
    have he : G.edgeFinset.card ≤ h * card W := by rw [Nat.mul_comm]; omega
    simpa using (show (G.edgeFinset.card : ℝ) ≤ (h : ℝ) * card W by exact_mod_cast he)

/-- The two-anchor upper bound, from heavy paths, the fan construction and regularization. -/
theorem Pat.anchored_upper {V E : Type} [Fintype V] [Fintype E] (P : Pat V E)
    (k : ℕ) (γ : ℝ) (hγ : 1 ≤ γ) (h₂ : γ < 2) (hu : P.Upper γ) :
    UpperJ P k (1 / ((k : ℝ) + 3 - γ)) := by
  have ht : 0 < (k : ℝ) + 3 - γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  apply upperJ P k _ (one_div_pos.mpr ht)
  exact regJ P k γ hγ h₂ (nicePaths P k (heavyStep P k (fanLemma P k))) hu

private def Realizer.step {x : ℝ} (A : Realizer x) (k : ℕ) :
    Realizer (1 / ((k : ℝ) + 2 - x)) := by
  let a := card A.U
  let b := card A.E
  have ha : 0 < a := A.positive
  have hab : a ≤ b := A.le_edges
  have hb := ha.trans_le hab
  letI : Nonempty A.E := Fintype.card_pos_iff.mp hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hr : x = 1 - (a : ℝ)/b := A.ratio
  have hx : 0 ≤ x := by rw [hr]; exact sub_nonneg.mpr ((div_le_one hb').mpr hab')
  have hx' : x < 1 := by rw [hr]; linarith only [div_pos ha' hb']
  refine { R := Bool ⊕ A.R, U := A.U ⊕ A.E × Fin k, E := (A.E × Fin (k+1)) ⊕ A.U,
           P := A.P.transform k, positive := ?_, le_edges := ?_, ratio := ?_, upper := ?_ }
  · rw [Transform.card_nonroots]; exact ha.trans_le (Nat.le_add_right ..)
  · rw [Transform.card_nonroots, Transform.card_edges]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
  · rw [Transform.card_nonroots, Transform.card_edges]
    change 1 / ((k : ℝ) + 2 - x) = 1 - (↑(a + k*b) : ℝ) / (↑(a + (k+1)*b) : ℝ)
    conv_lhs => rw [hr]
    push_cast
    have hk' : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hn : 0 < (a : ℝ) + ((k:ℝ)+1)*b := by positivity
    have hm : 0 < (k : ℝ) + 2 - (1 - (a:ℝ)/b) := by linarith [div_pos ha' hb']
    trans (b : ℝ) / ((a : ℝ) + ((k : ℝ)+1)*b)
    · apply (div_eq_div_iff hm.ne' hn.ne').2
      field_simp [hb'.ne']; ring
    · field_simp [hn.ne']; ring
  · intro h hh
    apply A.P.transform_upper k h hh
    rw [show (k : ℝ) + 2 - x = (k : ℝ) + 3 - (1+x) by ring]
    exact (A.P.power h).anchored_upper k (1+x) (by linarith) (by linarith) (A.upper h hh)

/-- The inverse recursion strictly decreases the numerator. We use the ceiling of `q/p`
to choose the last path length, so that `s = ceil(q/p)*p - q` satisfies `0 ≤ s < p`. -/
theorem realize_fraction (p q : ℕ) (hpq : p < q) : Nonempty (Realizer ((p : ℝ)/q)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases hp : p = 0
    · subst p; simpa only [Nat.cast_zero, zero_div] using (show Nonempty (Realizer 0) from ⟨baseRealizer⟩)
    have hp' : 0 < p := Nat.pos_of_ne_zero hp
    let k := (q-1) / p - 1
    let s := p - 1 - (q-1)%p
    have hm := Nat.mod_lt (q-1) hp'
    have hh := Nat.mod_add_div (q-1) p
    have hdiv : 1 ≤ (q-1)/p := (Nat.le_div_iff_mul_le hp').2 (by omega)
    have hk : k+2 = (q-1)/p + 1 := by dsimp only [k]; omega
    have hs : s < p := by dsimp only [s]; omega
    have heq : (k+2)*p = q+s := by
      rw [hk, Nat.add_mul, Nat.one_mul, Nat.mul_comm ((q-1)/p) p]
      dsimp only [s]; omega
    obtain ⟨A⟩ := ih s hs p hs
    have hr : ((k : ℝ)+2) * p = q+s := by exact_mod_cast heq
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp'
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (hp'.trans hpq)
    have he : 1 / ((k : ℝ) + 2 - (s : ℝ)/p) = (p : ℝ)/q := by
      apply (div_eq_div_iff ?_ hq0.ne').2
      · field_simp
        linarith
      · apply ne_of_gt
        apply (mul_pos_iff_of_pos_right hp0).mp
        rw [sub_mul, div_mul_cancel₀ _ hp0.ne', hr]; linarith
    exact ⟨he ▸ A.step k⟩

/-- Every rational in the unit half-open interval occurs as the fractional part. -/
theorem realize_rat (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) : Nonempty (Realizer (x : ℝ)) := by
  let p := x.num.toNat
  have hp : (p : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have he : (x : ℝ) = (p : ℝ)/x.den := by rw [Rat.cast_def, ← hp, Int.cast_natCast]
  have hq : (0 : ℝ) < x.den := Nat.cast_pos.mpr x.pos
  have hx₁ : (x : ℝ) < 1 := by exact_mod_cast hx'
  rw [he, div_lt_one hq] at hx₁
  exact he.symm ▸ realize_fraction p x.den (by exact_mod_cast hx₁)

end
end E571
