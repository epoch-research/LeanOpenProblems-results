import Submission.E101.Weld.ArithmeticFinish

/-! # Pull fixed additions back along the given faithful forward measurement

Only injectivity on each marked row subspace is required. The labels use
multiples of the *original* columns, never an invented linear section.
The coefficient field can be embedded into the field of the lab drawing. -/
namespace E101.Weld.Arithmetic
open Finset Function Local
open scoped Classical
noncomputable section
variable {K L U W P : Type*} [Field K] [Field L] [AddCommGroup U] [Module L U] {m : ℕ}

/-- Both homogeneous additions on the very same retained rows, over any
extension field, e.g. the real lab. The local subspaces need not agree
away from the marked rows. -/
theorem Fixed.lift {R : Table K W P m} {rows : Finset P} {menu : Finset K} (Z : Fixed R rows menu)
    (φ : K →+* L) (forward : U →ₗ[L] Vec m L) (original : W → U) (d : W → Lˣ)
    (read : ∀ w, forward (original w) = (d w : L) • (φ ∘ R.q w))
    (plane : P → Submodule L U) (mem : ∀ p ∈ Z.kept, ∀ w, R.On p w → original w ∈ plane p)
    (faithful : ∀ p ∈ Z.kept, Set.InjOn forward (plane p)) :
    ∃ scale : W → Lˣ, (∀ w, forward ((scale w : L) • original w) = φ ∘ ((Z.scale w : K) • R.q w)) ∧
      ∀ p ∈ Z.kept, ∀ k, (scale (R.output p k) : L) • original (R.output p k) =
        φ (Z.word k 0) • ((scale (R.input p 0) : L) • original (R.input p 0)) +
        φ (Z.word k 1) • ((scale (R.input p 1) : L) • original (R.input p 1)) := by
  let scale w := Units.map φ.toMonoidHom (Z.scale w) / d w
  have eqn (w) : forward ((scale w : L) • original w) = φ ∘ ((Z.scale w : K) • R.q w) := by
    rw [map_smul,read,smul_smul]; funext i
    simp [scale,Pi.smul_apply,Function.comp_apply]
  refine ⟨scale,eqn,?_⟩; intro p hp k
  have belongs w (h : R.On p w) : (scale w : L) • original w ∈ plane p := (plane p).smul_mem _ (mem _ hp _ h)
  apply faithful p hp (belongs _ (Or.inr ⟨k,rfl⟩)) ((plane p).add_mem ((plane p).smul_mem _ (belongs _ (Or.inl ⟨0,rfl⟩)))
    ((plane p).smul_mem _ (belongs _ (Or.inl ⟨1,rfl⟩))))
  rw [eqn,map_add,forward.map_smul (φ (Z.word k 0)),forward.map_smul (φ (Z.word k 1)),eqn,eqn,Z.add p hp k]
  funext i; simp [Pi.smul_apply,Function.comp_def]

end
end E101.Weld.Arithmetic
