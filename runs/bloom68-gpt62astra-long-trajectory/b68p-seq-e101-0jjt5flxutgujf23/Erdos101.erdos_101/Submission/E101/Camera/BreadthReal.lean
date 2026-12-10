import Submission.E101.Camera.BreadthFinite

/-! # Scalar extension is harmless for the two *private* finite tests

Use the coordinate embedding, not the potentially singular real camera, to
view the name table over the reals. A direction or a quotient offset cannot
collapse. An arbitrary overfield hyperplane in a full chart cuts out at
most a proper public subspace. -/
namespace E101.Camera.Breadth
open Process Module Submodule Function
noncomputable section
variable {k : Subfield ℝ} {m : ℕ}

def extendVec (K : Type*) [Field K] [Algebra k K] : V k m →ₗ[k] (Fin m → K) where
  toFun v i := algebraMap k K (v i)
  map_add' x y := funext fun i => map_add (algebraMap k K) (x i) (y i)
  map_smul' c x := funext fun i => (map_mul (algebraMap k K) c (x i)).trans (Algebra.smul_def c _).symm

/-- A nonzero functional over an overfield need not be public. Its zeroes
on public coordinates still span a proper **public** subspace. -/
theorem extension_slice {K : Type*} [Field K] [Algebra k K] {f : (Fin m → K) →ₗ[K] K} (hf : f ≠ 0) :
    ∃ S : Flat k m, finrank k S < m ∧ ∀ v : V k m, f (extendVec K v) = 0 ↔ v ∈ S := by
  let g := (f.restrictScalars k).comp (extendVec K)
  have hn : LinearMap.ker g ≠ ⊤ := by
    intro eqn; apply hf; apply (Pi.basisFun K (Fin m)).ext; intro j
    have hz := LinearMap.mem_ker.mp (show Pi.single j (1:k) ∈ LinearMap.ker g from eqn.symm ▸ Submodule.mem_top)
    have base : extendVec K (Pi.single j (1:k)) = Pi.single j (1:K) := by
      classical
      funext i; by_cases h : j = i <;> simp [extendVec,h]
    simpa only [Pi.basisFun_apply,g,LinearMap.comp_apply,LinearMap.restrictScalars_apply,base,LinearMap.zero_apply] using hz
  exact ⟨LinearMap.ker g,by simpa only [finrank_top,finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn),fun _ => Iff.rfl⟩

/-- A real length multiplier between public vectors can be recovered from
one nonzero coordinate. This does not rescale a fourth *name* across rows. -/
theorem mem_public_line {v w : V k m} : extendVec ℝ v ∈ span ℝ {extendVec ℝ w} ↔ v ∈ span k {w} := by
  constructor
  · intro h; obtain ⟨c,he⟩ := mem_span_singleton.mp h
    by_cases hw : w = 0
    · subst w; rw [map_zero,smul_zero] at he
      have v0 : v = 0 := by funext i; apply Subtype.ext; exact (congrFun he i).symm
      simp [v0]
    · obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by simpa only [funext_iff,Pi.zero_apply,not_forall] using hw
      have h0 : (w i : ℝ) ≠ 0 := fun h => hi (Subtype.ext h)
      have eqn (j : Fin m) : c*(w j : ℝ) = (v j : ℝ) := congrFun he j
      have cc : (v i : ℝ)/(w i : ℝ) = c := (div_eq_iff h0).mpr (eqn i).symm
      refine mem_span_singleton.mpr ⟨v i/w i,funext fun j => Subtype.ext ?_⟩
      change ((v i/w i : k):ℝ)*(w j:ℝ) = (v j:ℝ); rw [Subfield.coe_div,cc,eqn]
  · rintro h; obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    exact mem_span_singleton.mpr ⟨(c:ℝ),((extendVec ℝ).map_smul c w).symm⟩

/-- Equal real direction and equal real quotient offset force the same
assigned cell: the hypotheses can be checked directly in real space. -/
theorem Special.real_offset {gap : ℝ} {x : Code} {q : Flag → V k m} {r n : ℕ} {σ : Equiv.Perm Role} {α : k} {P : Finset Cell}
    (T : Special gap x q σ α r n P) {p t : Cell} (hp : p ∈ P) (ht : t ∈ P)
    (dir : extendVec ℝ (slots q σ p 3) ∈ span ℝ {extendVec ℝ (slots q σ t 3)})
    (offset : extendVec ℝ (T.normal p 0) - extendVec ℝ (T.normal t 0) ∈ span ℝ {extendVec ℝ (slots q σ t 3)}) : p = t := by
  apply T.separate_offset hp ht _ (mem_public_line.mp (by rwa [map_sub]))
  obtain ⟨c,hc⟩ := mem_span_singleton.mp (mem_public_line.mp dir)
  have li := (T.pair p hp (σ 3) (σ 0) (σ.injective.ne (by decide))).1
  have hn : c ≠ 0 := by
    rintro rfl; apply li.ne_zero (0 : Fin 2); change slots q σ p 3 = 0; simpa only [zero_smul] using hc.symm
  exact ⟨Units.mk0 c hn,hc.symm⟩

end
end E101.Camera.Breadth
