import Submission.Light
import Submission.Regularize
import Submission.Seed

/-! # Generating the rational exponents

The degree exponent `η` of a two-colored witness changes to `1/(m+2-η)` when we
insert `m` vertices into each old edge and add the two unsubdivided apex stars.
These transformations generate all the rational numbers in `[0,1)` from zero.
-/

namespace Apex571
open SimpleGraph Function Power571

/-- Regularize at the *new* degree exponent; a lift of the old pattern in the regularized
host suffices to place the new colored pattern back in the original host. -/
theorem upper_transfer {V E V' E' : Type} [Fintype V] [Fintype E]
    (B : Bi V E) (B' : Bi V' E') (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η < 1)
    (hu : Upper B η) (m : ℕ)
    (extend : ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
      Proper G c → Nonempty (Lift B m G) → Occurs B' G c) :
    Upper B' (1 / ((m : ℝ)+2-η)) := by
  let γ := 1 / ((m : ℝ)+2-η)
  have hgt : 1 < (m : ℝ)+2-η := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgt₀ : 0 < (m : ℝ)+2-η := zero_lt_one.trans hgt
  obtain ⟨K,hK,reg⟩ := regularize γ (one_div_pos.mpr hgt₀) ((div_lt_one hgt₀).mpr hgt)
  obtain ⟨M,light⟩ := light_lift B η h₀ h₁ hu m K hK
  obtain ⟨C,hC,hreg⟩ := reg M
  refine ⟨C,hC,?_⟩
  intro W _ G c hc hdense
  obtain ⟨n,d,H,⟨f⟩,hn,hd,hdn,hdeg⟩ := hreg W G hdense
  let c' : Fin n → Bool := fun x => c (f x)
  have hc' : Proper H c' := fun _ _ h => hc (f.toHom.map_adj h)
  have hL := light (Fin n) H c' hc' d (by simpa using hn) hd (by simpa only [Fintype.card_fin] using hdn) hdeg
  obtain ⟨g,hg,he⟩ := extend (Fin n) H c' hc' hL
  exact ⟨g.trans f.toEmbedding, hg, fun i => f.toHom.map_adj (he i)⟩

/-- A patterned witness retains its vertex and edge counts across the iteration.  Upper
estimates are required for each positive power, with constants allowed to depend on it. -/
def Witness (η : ℝ) : Prop :=
  ∃ (r a b : ℕ) (P : Pattern r a b) (co : Colored P),
    0 < a ∧ a ≤ b ∧ η = 1 - (a : ℝ)/b ∧ ∀ t, 1 ≤ t → Upper (co.bi t) η

private theorem witness_zero : Witness 0 := by
  obtain ⟨P,co,hh⟩ := seed
  exact ⟨1,1,1,P,co,by decide,le_rfl,by norm_num,hh⟩

private theorem witness_step {η : ℝ} (hw : Witness η) (m : ℕ) :
    Witness (1 / ((m : ℝ)+2-η)) := by
  obtain ⟨r,a,b,P,co,ha,hab,hη,hup⟩ := hw
  have hb : 0 < b := ha.trans_le hab
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hη₀ : 0 ≤ η := by
    rw [hη, sub_nonneg, div_le_one hbR]; exact_mod_cast hab
  have hη₁ : η < 1 := by rw [hη]; linarith [div_pos haR hbR]
  obtain ⟨r', Q, cc, ext⟩ := pattern_step co hb m
  have hsize : (m+1)*b+a = (a+m*b)+b := by ring
  refine ⟨r', a+m*b, (m+1)*b+a, Q, cc, by omega, by omega, ?_, ?_⟩
  · rw [hη]; push_cast
    have hden : 0 < ((m : ℝ)+1)*b+a := by positivity
    have hfrac : (m : ℝ)+2-(1-(a : ℝ)/b) = (((m : ℝ)+1)*b+a)/b := by
      field_simp [hbR.ne']; ring
    rw [hfrac, one_div_div]
    field_simp [hden.ne']; ring
  · intro t ht
    exact upper_transfer (co.bi t) (cc.bi t) η hη₀ hη₁ (hup t ht) m (ext t ht)

/-- Negative continued fraction recursion, without any coprimality requirement.
For `0 < p < q`, choose `m+2` to be the ceiling of `q/p`; the predecessor
has denominator `p` and numerator `(m+2)*p-q`, which is in `[0,p)`. -/
theorem witness_ratio (q p : ℕ) (hpq : p < q) : Witness ((p : ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp₀ : p = 0
    · simpa [hp₀] using witness_zero
    have hp : 0 < p := by omega
    let u := (q-1)/p
    have hu : 0 < u := Nat.div_pos (by omega) hp
    let m := u-1
    have hmu : m+1 = u := by dsimp [m]; omega
    have hlow : (m+1)*p < q := by
      rw [hmu]; have := Nat.div_mul_le_self (q-1) p; dsimp [u]; omega
    have hhi : q ≤ (m+2)*p := by
      rw [show m+2 = u+1 by omega, Nat.add_mul, Nat.one_mul]
      have := Nat.lt_div_mul_add (a := q-1) hp; dsimp [u]; omega
    let w := (m+2)*p-q
    have hw : w < p := by
      have hsplit : (m+2)*p = (m+1)*p + p := Nat.succ_mul (m+1) p
      dsimp [w]; omega
    have hpred := ih p hpq w hw
    have hR : (w : ℝ) = ((m : ℝ)+2)*p-q := by
      dsimp [w]; rw [Nat.cast_sub hhi]; push_cast; rfl
    have hstep : 1 / ((m : ℝ)+2 - (w : ℝ)/p) = (p : ℝ)/q := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (hp.trans hpq).ne'
      rw [hR, show (m : ℝ)+2 - (((m : ℝ)+2)*p-q)/p = q / p by field_simp; ring]
      field_simp
    rw [← hstep]
    exact witness_step hpred m

end Apex571
