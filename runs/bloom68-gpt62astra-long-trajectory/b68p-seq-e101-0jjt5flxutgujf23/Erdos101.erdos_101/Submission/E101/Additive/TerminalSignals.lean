import Submission.E101.Additive.TerminalCircuit

/-! The three oriented increments around the states in the outer circuit. -/

noncomputable section
open Polynomial
open scoped Classical
namespace E101.Terminal

/-- Permuting `(x,-x,0)` synchronizes three colored signals; then all zero-sum
triangles test addition. Only triples in the one finite list are queried. -/
theorem tests_of_three_states {t b : ℝ} {S : Finset ℝ} (h0 : 0 ∈ S)
    (hn : ∀ x ∈ S, -x ∈ S) (F G J : ℝ → ℝ) (zF : F 0 = 0) (zG : G 0 = 0) (zJ : J 0 = 0)
    (tr : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z=0 → F x+G y+J z=0)
    (dil : ∀ x ∈ S, t*x ∈ S → F (t*x) = t*F x+x*b) : CircuitTests t S F b := by
  have sync (x : ℝ) (hx : x ∈ S) : F x = G x ∧ F x = J x ∧ F (-x) = -F x := by
    have a := tr x hx 0 h0 (-x) (hn _ hx) (by ring)
    have d := tr 0 h0 x hx (-x) (hn _ hx) (by ring)
    have e := tr x hx (-x) (hn _ hx) 0 h0 (by ring)
    have f := tr 0 h0 (-x) (hn _ hx) x hx (by ring)
    have g := tr (-x) (hn _ hx) 0 h0 x hx (by ring)
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨zF, ?_, fun x hx _ => (sync x hx).2.2, dil⟩
  intro x hx y hy hz
  have s := tr x hx y hy (-(x+y)) (hn _ hz) (by ring)
  have h₁ := (sync y hy).1
  have h₂ := (sync _ (hn _ hz)).2.1
  have h₃ := (sync _ hz).2.2
  linarith

/-- The alphabet can be chosen in `Q(t)` and symmetric before seeing any
of the three signals or the defect. Apply to each real defect coordinate. -/
theorem three_state_circuit (t : ℝ) (p : ℤ[X])
    (hp : p.eval₂ (Int.castRingHom ℝ) t = 0)
    (hs : p.derivative.eval₂ (Int.castRingHom ℝ) t ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Subfield.closure ({t} : Set ℝ)) ∧ 0 ∈ S ∧ 1 ∈ S ∧
      (∀ x ∈ S, -x ∈ S) ∧ ∀ (F G J : ℝ → ℝ) (b : ℝ), F 0=0 → G 0=0 → J 0=0 →
        (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z=0 → F x+G y+J z=0) →
        (∀ x ∈ S, t*x ∈ S → F (t*x)=t*F x+x*b) → b=0 := by
  obtain ⟨S, inK, pin⟩ := finite_separability_circuit t p hp hs
  let U := insert (0 : ℝ) (insert 1 S)
  let V := U ∪ U.image Neg.neg
  have memV (x : ℝ) : x ∈ V ↔ x ∈ U ∨ -x ∈ U := by
    simp [V, neg_eq_iff_eq_neg]
  have symmV (x : ℝ) (hx : x ∈ V) : -x ∈ V := by
    simpa only [memV, neg_neg, or_comm] using (memV x).mp hx
  have inU (x : ℝ) (hx : x ∈ U) : x ∈ Subfield.closure ({t} : Set ℝ) := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact zero_mem _
    rcases Finset.mem_insert.mp h with rfl | h
    · exact one_mem _
    exact inK _ h
  have sub : S ⊆ V := fun x hx => (memV x).mpr (.inl (by simp [U, hx]))
  have z : 0 ∈ V := (memV _).mpr (.inl (by simp [U]))
  refine ⟨V, ?_, z, (memV _).mpr (.inl (by simp [U])), symmV, ?_⟩
  · intro x hx
    rcases (memV _).mp hx with h | h
    · exact inU x h
    · simpa using (Subfield.closure ({t} : Set ℝ)).neg_mem (inU _ h)
  intro F G J b zF zG zJ tr dil
  have H := tests_of_three_states z symmV F G J zF zG zJ tr dil
  exact pin F b ⟨zF, fun x hx y hy h => H.add x (sub hx) y (sub hy) (sub h),
    fun x hx h => H.neg x (sub hx) (sub h), fun x hx h => dil x (sub hx) (sub h)⟩

end E101.Terminal
end
