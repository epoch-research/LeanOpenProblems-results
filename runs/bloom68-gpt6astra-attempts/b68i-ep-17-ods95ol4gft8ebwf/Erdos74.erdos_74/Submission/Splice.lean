import Submission.Basic

/-! Clean-collar splicing, with a single reusable third color. -/

namespace Erdos74Proof.Splice

universe u
variable {V : Type u}

def Cross (U : V → Prop) (x y : V) : Prop :=
  (U x ∧ ¬ U y) ∨ (¬ U x ∧ U y)

def Boundary (E : V → V → Prop) (U : V → Prop) (x : V) : Prop :=
  ∃ y, E x y ∧ Cross U x y

lemma cross_symm {U : V → Prop} {x y : V} (h : Cross U x y) : Cross U y x := by
  rcases h with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

/-- A clean original cut and a bit-colored interior collar allow a splice
using the same third color, with no errors except old ones outside U. -/
theorem splice_exists
    (E : V → V → Prop) (U : V → Prop) (c psi : V → ℕ)
    (symm : ∀ {x y}, E x y → E y x)
    (cbit : ∀ x, c x ≤ 1)
    (psibound : ∀ x, U x → psi x ≤ 2)
    (clean : ∀ {x y}, E x y →
      (Boundary E U x ∨ Boundary E U y) → c x ≠ c y)
    (inside : ∀ {x y}, E x y → U x → U y → psi x ≠ psi y)
    (buffer : ∀ {b v}, Boundary E U b → E b v → U v → psi v ≤ 1) :
    ∃ gamma : V → ℕ,
      (∀ v, gamma v ≤ 2) ∧
      (∀ {x y}, E x y → gamma x = gamma y →
        ¬ U x ∧ ¬ U y ∧ c x = c y) ∧
      (∀ v, ¬ U v → ¬ Boundary E U v → gamma v = c v) := by
  classical
  let eta : V → ℕ := fun v => if U v then psi v else c v
  let T : V → Prop := fun v => c v = 0 ∧
    ∃ w, E v w ∧ Cross U v w ∧ eta v = eta w
  let gamma : V → ℕ := fun v => if T v then 2 else eta v
  have tb : ∀ x, T x → Boundary E U x := by
    intro x hx
    rcases hx with ⟨_, w, exw, cross, _⟩
    exact ⟨w, exw, cross⟩
  have tind : ∀ {x y}, E x y → T x → T y → False := by
    intro x y exy tx ty
    have ne := clean exy (Or.inl (tb x tx))
    exact ne (tx.1.trans ty.1.symm)
  have no_bad_at_T : ∀ {x y}, E x y → T x → gamma x ≠ gamma y := by
    intro x y exy tx
    by_cases ty : T y
    · exact (tind exy tx ty).elim
    have ey : eta y ≤ 1 := by
      by_cases uy : U y
      · simpa only [eta, if_pos uy] using buffer (tb x tx) exy uy
      · simpa only [eta, if_neg uy] using cbit y
    have gx : gamma x = 2 := by simp only [gamma, if_pos tx]
    have gy : gamma y = eta y := by simp only [gamma, if_neg ty]
    intro eq
    rw [gx, gy] at eq
    omega
  refine ⟨gamma, ?_, ?_, ?_⟩
  · intro v
    by_cases tv : T v
    · simp only [gamma, if_pos tv, le_refl]
    · simp only [gamma, if_neg tv]
      by_cases uv : U v
      · simpa only [eta, if_pos uv] using psibound v uv
      · simp only [eta, if_neg uv]
        exact (cbit v).trans (by decide)
  · intro x y exy eq
    have ntx : ¬ T x := fun tx => no_bad_at_T exy tx eq
    have nty : ¬ T y := fun ty => no_bad_at_T (symm exy) ty eq.symm
    have ee : eta x = eta y := by
      simpa only [gamma, if_neg ntx, if_neg nty] using eq
    have ncross : ¬ Cross U x y := by
      intro hc
      have bx : Boundary E U x := ⟨y, exy, hc⟩
      have neq := clean exy (Or.inl bx)
      have zx_or_zy : c x = 0 ∨ c y = 0 := by
        have hx := cbit x
        have hy := cbit y
        omega
      rcases zx_or_zy with zx | zy
      · exact ntx ⟨zx, y, exy, hc, ee⟩
      · exact nty ⟨zy, x, symm exy, cross_symm hc, ee.symm⟩
    by_cases ux : U x
    · by_cases uy : U y
      · have pe : psi x = psi y := by
          simpa only [eta, if_pos ux, if_pos uy] using ee
        exact (inside exy ux uy pe).elim
      · exact (ncross (Or.inl ⟨ux, uy⟩)).elim
    · by_cases uy : U y
      · exact (ncross (Or.inr ⟨ux, uy⟩)).elim
      · refine ⟨ux, uy, ?_⟩
        simpa only [eta, if_neg ux, if_neg uy] using ee
  · intro v nu nb
    have nt : ¬ T v := fun tv => nb (tb v tv)
    simp only [gamma, if_neg nt, eta, if_neg nu]

end Erdos74Proof.Splice
