import Submission.Proof.SiegelScalar26
import Submission.Proof.Datum27
import Submission.Proof.Level27

/-! # An ineffective lower bound for real Dirichlet L-values -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


noncomputable section
namespace Erdos970.SiegelJoin26
open Complex Real DirichletCharacter SiegelScalar26

/-- An unrestricted primitive nonprincipal real-character datum. -/
structure Atom where
  q : ℕ
  hq : 0 < q
  χ : DirichletCharacter ℂ q
  nt : χ ≠ 1
  sq : χ ^ 2 = 1
  prim : χ.IsPrimitive

instance (i : Atom) : NeZero i.q := ⟨i.hq.ne'⟩

/-- Distinct primitive elements really have nonprincipal product, also when the levels differ. -/
lemma Atom.mul_nt {i j : Atom} (h : i ≠ j) : i.χ.mul j.χ ≠ 1 := by
  let : NeZero (i.q.lcm j.q) := ⟨Nat.lcm_ne_zero i.hq.ne' j.hq.ne'⟩
  intro he
  have he' : DirichletCharacter.changeLevel (Nat.dvd_lcm_left i.q j.q) i.χ =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right i.q j.q) j.χ := by
    unfold DirichletCharacter.mul at he
    simpa only [← map_inv, (MulChar.isQuadratic_iff_sq_eq_one.mpr j.sq).inv] using
      eq_inv_of_mul_eq_one_left he
  have hq : i.q = j.q := calc
    _ = i.χ.conductor := i.prim.symm
    _ = _ := (i.χ.conductor_changeLevel (Nat.dvd_lcm_left i.q j.q)).symm
    _ = _ := congrArg DirichletCharacter.conductor he'
    _ = _ := j.χ.conductor_changeLevel _
    _ = _ := j.prim
  obtain ⟨q,hn,χ,hχ,hχ2,hχp⟩ := i
  obtain ⟨r,hm,ψ,hψ,hψ2,hψp⟩ := j
  dsimp at hq; subst r
  have hχψ : χ = ψ := DirichletCharacter.changeLevel_injective (Nat.dvd_lcm_left q q) he'
  subst ψ; contradiction

lemma log_cross_subpower (b u : ℝ) (hb : 1 ≤ b) (hu : 0 ≤ u) {η : ℝ} (hη : 0 < η) :
    ∃ B:ℝ, 0 < B ∧ ∀ x:ℝ, 1 ≤ x → u*(b + Real.log x) ≤ B*x^η := by
  refine ⟨1 + u*(b+1/η), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx1 := Real.one_le_rpow hx hη.le
  have hh := Real.log_le_rpow_div hx0.le hη
  calc
    _ ≤ u*(b*x^η + x^η/η) := by
      gcongr
      exact le_mul_of_one_le_right (by linarith) hx1
    _ = (u*(b+1/η))*x^η := by ring
    _ ≤ _ := by gcongr; linarith


open Hyper27 CharHyper27

instance (i j : Atom) : NeZero (i.q.lcm j.q) := ⟨Nat.lcm_ne_zero i.hq.ne' j.hq.ne'⟩

/-- The actual two- and four-character convolution data as a single family. -/
noncomputable def inputs : Inputs Atom where
  q i := i.q
  q_pos i := i.hq
  value i := value (rf i.χ)
  value_pos i := (value_at_one i.χ i.nt i.sq).2
  root i β := i.χ.LFunction (β:ℂ) = 0
  cross i j := main4 i.χ j.χ
  error₁ i := (10:ℝ)^6*(i.q:ℝ)^4
  error₂ i j := (10:ℝ)^6*((i.q:ℝ)*j.q)^4
  error₁_nn _ := by positivity
  error₂_nn _ _ := by positivity
  polynomial := ⟨10^6,4,by decide,fun i ↦ by norm_num,fun i j ↦ by norm_num⟩
  root_test i {s N} hs hs' hN hsmall := by
    obtain ⟨β,⟨hβ₁,hβ₂⟩,hz⟩ := (two_datum i.χ i.nt i.sq).root ArithmeticFunction.map_zero
        (two_pos i.χ i.sq).2 (two_pos i.χ i.sq).1 (LFunction_apply_one_ne_zero i.nt) hs hs' hN hsmall
    exact ⟨β,hβ₁,hβ₂,hz⟩
  cross_test {i j} hne {s N} hs hs' hN hz he := by
    let d := four_datum i.χ j.χ i.nt j.nt i.sq j.sq (Atom.mul_nt hne)
    have h := four_pos i.χ j.χ i.sq j.sq
    have h' := d.lower ArithmeticFunction.map_zero h.2 h.1 hs hs' (by simp [hz]) hN he
    simpa only [d.residue_eq, Complex.ofReal_re] using h'
  cross_subpower i {ε} hε := by
    have hi := (value_at_one i.χ i.nt i.sq).2
    have hiq : 1 ≤ (i.q:ℝ) := by exact_mod_cast i.hq
    obtain ⟨B,hB,hB'⟩ := log_cross_subpower (3+Real.log i.q) _ (by linarith [Real.log_nonneg hiq]) hi.le hε
    refine ⟨B,hB,fun j he ↦ ?_⟩
    have hj := (value_at_one j.χ j.nt j.sq).2
    have hjq : 1 ≤ (j.q:ℝ) := by exact_mod_cast j.hq
    have hlog : Real.log (↑(i.q.lcm j.q):ℝ) ≤ Real.log i.q + Real.log j.q := by
      rw [←Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by exact_mod_cast NeZero.pos (i.q.lcm j.q))
      exact_mod_cast Nat.lcm_le_mul i.hq j.hq
    have hv := (le_abs_self _).trans (value_bound (i.χ.mul j.χ) (Atom.mul_nt he))
    calc
      main4 i.χ j.χ = (value (rf i.χ)*value (rf (i.χ.mul j.χ)))*value (rf j.χ) := by unfold main4; ring
      _ ≤ (value (rf i.χ)*(3+Real.log i.q+Real.log j.q))*value (rf j.χ) := by
        apply mul_le_mul_of_nonneg_right _ hj.le
        exact mul_le_mul_of_nonneg_left (by linarith) hi.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB' _ hjq) hj.le

/-- Siegel's lower bound at one, in the standard primitive-character interface. -/
theorem primitive_lower : Level27.PrimitiveLower := by
  intro ε hε
  obtain ⟨c,hc,hh⟩ := inputs.siegel hε
  refine ⟨c,hc,fun q _ χ hn hχ hp ↦ ?_⟩
  let i : Atom := ⟨q,NeZero.pos q,χ,hn,hχ,hp⟩
  have := hh i
  simpa only [inputs, i, (value_at_one χ hn hχ).1, Complex.ofReal_re] using this

/-- This includes imprimitive characters of arbitrary positive modulus. -/
theorem real_lower (ε : ℝ) (hε : 0 < ε) : ∃ c>0, ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2=1 → c*(q:ℝ)^(-ε) ≤ (χ.LFunction 1).re :=
  Level27.all_lower primitive_lower ε hε

/-- Absolute-value version (usable on all real characters in the hybrid estimates). -/
theorem norm_lower (ε : ℝ) (hε : 0 < ε) : ∃ c>0, ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2=1 → c*(q:ℝ)^(-ε) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c,hc,h⟩ := real_lower ε hε
  exact ⟨c,hc,fun q _ χ hn hχ ↦ (h q χ hn hχ).trans (Complex.re_le_norm _)⟩

end Erdos970.SiegelJoin26
