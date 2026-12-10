import Submission.Proof.Work.PolarClaims5
import Submission.Proof.Work.PolarSection

/-! # Normalized representatives on a generic scalar section

One cut serves all the source spaces and all the opposite polars. Representatives of
its section lines share a single affine grade. The grade also has a normalized point in
the kernel when there are no source spaces. The form may be degenerate.
-/

noncomputable section
namespace Erdos1083.SplitShore32

open PolarClaims5 PolarSection Submodule
open Module (Basis finrank)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A single cut, its normalized marks and common grade, with exact polar incidences. -/
structure Shore (B : LinearMap.BilinForm ℝ V) (X Y : Finset (Space V)) (c : ℕ) where
  g : Maps ℝ V c
  surj : Function.Surjective g
  ell : PolarClaims5.Dual V
  x0 : V
  x0_mem : x0 ∈ g.ker
  x0_grade : ell x0 = 1
  x : X → V
  x_mem : ∀ i : X, x i ∈ i.val ⊓ g.ker
  x_grade : ∀ i : X, ell (x i) = 1
  span_x : ∀ i : X, ℝ ∙ x i = i.val ⊓ g.ker
  x_injective : Function.Injective x
  mem_polar_iff : ∀ (i : X) (j : Y), x i ∈ B.orthogonal j.val ↔ Perp B i.val j.val
  reg_top : RegularFor B ⊤ g
  reg_src : ∀ i : X, RegularFor B i.val g
  reg_polar : ∀ j : Y, RegularFor B (B.orthogonal j.val) g
  reg_polar_sup : ∀ v w : Y, RegularFor B (B.orthogonal (v.val ⊔ w.val)) g

variable {c : ℕ}

omit [FiniteDimensional ℝ V] in
/-- The common grade is chosen *after* a nonzero vector on each fiber has been fixed. -/
private theorem normalize {ι : Type*} [Finite ι] (M : ι → Space V) (hM : ∀ i, M i ≠ ⊥) :
    ∃ ell : PolarClaims5.Dual V, ∃ p : ι → V, ∀ i, p i ∈ M i ∧ ell (p i) = 1 := by
  choose v hv hn using fun i ↦ (M i).ne_bot_iff.mp (hM i)
  obtain ⟨ell, h⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hn
  exact ⟨ell, fun i ↦ (ell (v i))⁻¹ • v i, fun i ↦ ⟨(M i).smul_mem _ (hv i), by simp [h i]⟩⟩

/-- A section mark cannot lie in a proper subspace tested inside its parent: that
intersection has dimension at most `c` before the cut, and is zero afterwards. -/
private theorem mark_mem_iff {B : LinearMap.BilinForm ℝ V} {U Z : Space V} {g : Maps ℝ V c}
    (hU : finrank ℝ U = c + 1) (h : RegularFor B (U ⊓ Z) g) {x : V}
    (hx : x ∈ U ⊓ g.ker) (hn : x ≠ 0) : x ∈ Z ↔ U ≤ Z := by
  refine ⟨fun hz ↦ ?_, fun hle ↦ hle hx.1⟩
  by_contra hle
  have lt := finrank_lt_finrank_of_lt (inf_lt_left.mpr hle)
  have d := h.1
  have bot : (U ⊓ Z) ⊓ g.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hm : x ∈ (U ⊓ Z) ⊓ g.ker := ⟨⟨hx.1, hz⟩, hx.2⟩
  exact hn (by simpa only [bot, Submodule.mem_bot] using hm)

/-- Choose a generic cut after the coefficient field, basis and any countable family of
extra symmetric-form tests are given. Each extra space is tested both for regularity
and for *exact* detection of containment by every mark. -/
theorem exists_generic_shore_tests {ι τ : Type*} [Fintype ι] [Countable τ]
    (k : Subfield ℝ) [Countable k] (b : Basis ι ℝ (Maps ℝ V c))
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (X Y : Finset (Space V))
    (hX : ∀ U ∈ X, finrank ℝ U = c + 1) (hc : c < finrank ℝ V)
    (F : τ → LinearMap.BilinForm ℝ V) (hF : ∀ t, (F t).IsSymm) (Z : τ → Space V) :
    ∃ u : ι → ℝ, AlgebraicIndependent k u ∧ ∃ s : Shore B X Y c, s.g = pencil b u ∧
      ∀ t, RegularFor (F t) (Z t) s.g ∧ ∀ i : X, s.x i ∈ Z t ↔ i.val ≤ Z t := by
  classical
  let I := X ⊕ Y ⊕ (Y × Y) ⊕ τ
  let probe : I → LinearMap.BilinForm ℝ V × Space V
    | .inl i => (B, i.val)
    | .inr (.inl j) => (B, B.orthogonal j.val)
    | .inr (.inr (.inl (v, w))) => (B, B.orthogonal (v.val ⊔ w.val))
    | .inr (.inr (.inr t)) => (F t, Z t)
  let test : Unit ⊕ I ⊕ (X × I) → LinearMap.BilinForm ℝ V × Space V
    | .inl _ => (B, ⊤)
    | .inr (.inl j) => probe j
    | .inr (.inr (i, j)) => (B, i.val ⊓ (probe j).2)
  have sym : ∀ a, (test a).1.IsSymm := by
    rintro (_ | (a | _))
    · exact hB
    · rcases a with i | j | vw | t
      · exact hB
      · exact hB
      · exact hB
      · exact hF t
    · exact hB
  obtain ⟨u, hu, -, surj, reg⟩ := exists_generic_section k b (fun a ↦ (test a).1) sym
    (fun a ↦ (test a).2) hc.le (Empty.elim : Empty → MvPolynomial ι ℝ) (fun t ↦ t.elim)
  let g := pencil b u
  have top : RegularFor B ⊤ g := reg (.inl ())
  have src (i : X) : RegularFor B i.val g := reg (.inr (.inl (.inl i)))
  have dim (i : X) : finrank ℝ (i.val ⊓ g.ker : Space V) = 1 := by
    rw [(src i).1, hX i.val i.property]; omega
  let M (a : Option X) : Space V := a.elim g.ker (fun i ↦ i.val ⊓ g.ker)
  have hM : ∀ a, M a ≠ ⊥ := by
    rintro (_ | i)
    · change g.ker ≠ ⊥
      have ht := top.1
      rw [top_inf_eq, finrank_top] at ht
      exact fun h ↦ (Nat.sub_pos_of_lt hc).ne' (ht.symm.trans (Submodule.finrank_eq_zero.mpr h))
    · exact fun h ↦ Nat.one_ne_zero ((dim i).symm.trans (Submodule.finrank_eq_zero.mpr h))
  obtain ⟨ell, p, hp⟩ := normalize M hM
  let x (i : X) := p (some i)
  have mem (i : X) : x i ∈ i.val ⊓ g.ker := (hp (some i)).1
  have grade (i : X) : ell (x i) = 1 := (hp (some i)).2
  have ne (i : X) : x i ≠ 0 := by intro h; simpa [h] using grade i
  have hits (i : X) (j : I) : x i ∈ (probe j).2 ↔ i.val ≤ (probe j).2 :=
    mark_mem_iff (hX _ i.property) (reg (.inr (.inr (i, j)))) (mem i) (ne i)
  let s : Shore B X Y c := {
    g := g, surj := surj, ell := ell, x0 := p none
    x0_mem := (hp none).1, x0_grade := (hp none).2, x := x, x_mem := mem, x_grade := grade
    span_x := fun i ↦ Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem ..).mpr (mem i))
      (by rw [dim i, finrank_span_singleton (ne i)])
    x_injective := by
      intro i j eq
      have hle := (hits i (.inl j)).mp (eq ▸ (mem j).1)
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_le hle (by rw [hX _ i.property, hX _ j.property]))
    mem_polar_iff := fun i j ↦ (hits i (.inr (.inl j))).trans
      ⟨fun h y hy v hv ↦ (hB.eq v y).trans (h hv y hy),
       fun h v hv y hy ↦ (hB.eq y v).trans (h hy v hv)⟩
    reg_top := top, reg_src := src
    reg_polar := fun j ↦ reg (.inr (.inl (.inr (.inl j))))
    reg_polar_sup := fun v w ↦ reg (.inr (.inl (.inr (.inr (.inl (v, w)))))) }
  exact ⟨u, hu, s, rfl, fun t ↦ ⟨reg (.inr (.inl (.inr (.inr (.inr t))))),
    fun i ↦ hits i (.inr (.inr (.inr t)))⟩⟩

/-- One normalized shore in prescribed generic section coordinates. -/
theorem exists_generic_shore {ι : Type*} [Fintype ι]
    (k : Subfield ℝ) [Countable k] (b : Basis ι ℝ (Maps ℝ V c))
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (X Y : Finset (Space V))
    (hX : ∀ U ∈ X, finrank ℝ U = c + 1) (hc : c < finrank ℝ V) :
    ∃ u : ι → ℝ, AlgebraicIndependent k u ∧ ∃ s : Shore B X Y c, s.g = pencil b u := by
  obtain ⟨u, hu, s, hs, -⟩ := exists_generic_shore_tests k b B hB X Y hX hc
    (Empty.elim : Empty → LinearMap.BilinForm ℝ V) (fun t ↦ t.elim) Empty.elim
  exact ⟨u, hu, s, hs⟩

/-- Forget the choice of coordinates and the field of genericity. -/
theorem exists_shore (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (X Y : Finset (Space V))
    (hX : ∀ U ∈ X, finrank ℝ U = c + 1) (hc : c < finrank ℝ V) : Nonempty (Shore B X Y c) := by
  let k := (Rat.castHom ℝ).fieldRange
  let : Countable k := (Set.countable_range (Rat.castHom ℝ)).to_subtype
  obtain ⟨-, -, s, -⟩ := exists_generic_shore k (Module.finBasis ℝ _) B hB X Y hX hc
  exact ⟨s⟩

section Coordinates
omit [FiniteDimensional ℝ V]
variable {J : Type*} [Fintype J]

/-- The actual entries of the cut, in `(row, column)` order for the ambient basis `e`. -/
def cutMatrix (e : Basis J ℝ V) (g : Maps ℝ V c) : Fin c × J → ℝ := fun ij ↦ g (e ij.2) ij.1

private def entryEquiv (e : Basis J ℝ V) (c : ℕ) : Maps ℝ V c ≃ₗ[ℝ] (Fin c × J → ℝ) := by
  classical
  exact (LinearMap.toMatrix e (Pi.basisFun ℝ (Fin c))).trans
    ((Matrix.ofLinearEquiv ℝ).symm.trans (LinearEquiv.curry ℝ ℝ (Fin c) J).symm)

private theorem entryEquiv_apply (e : Basis J ℝ V) (g : Maps ℝ V c) :
    entryEquiv e c g = cutMatrix e g := by
  classical
  funext ⟨r, j⟩
  change (LinearMap.toMatrix e (Pi.basisFun ℝ (Fin c))) g r j = g (e j) r
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]

/-- Supply this basis to `exists_generic_shore_tests` to get *matrix entries* as the
independent coordinates, rather than coordinates in an unspecified basis of maps. -/
def matrixBasis (e : Basis J ℝ V) (c : ℕ) : Basis (Fin c × J) ℝ (Maps ℝ V c) :=
  (Pi.basisFun ℝ _).map (entryEquiv e c).symm

@[simp] theorem cutMatrix_pencil (e : Basis J ℝ V) (u : Fin c × J → ℝ) :
    cutMatrix e (pencil (matrixBasis e c) u) = u := by
  rw [← entryEquiv_apply, pencil, map_sum]
  simp only [matrixBasis, Basis.map_apply, map_smul, LinearEquiv.apply_symm_apply]
  simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin c × J)).sum_repr u

/-- Each row of the matrix evaluates to the corresponding component of the cut. -/
theorem sum_cutMatrix (e : Basis J ℝ V) (g : Maps ℝ V c) (v : V) (r : Fin c) :
    ∑ j, cutMatrix e g (r, j) * e.repr v j = g v r := by
  simpa only [cutMatrix, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    congrArg (fun z : V ↦ g z r) (e.sum_repr v)

/-- The right side is the row-hit predicate on the actual marker coordinates used by
ordinary resection. No field-rank machinery or extra hypotheses on the basis are needed. -/
theorem mem_ker_iff_rows (e : Basis J ℝ V) (g : Maps ℝ V c) (v : V) :
    v ∈ g.ker ↔ ∀ r, ∑ j, cutMatrix e g (r, j) * e.repr v j = 0 := by
  simp only [sum_cutMatrix, LinearMap.mem_ker, funext_iff, Pi.zero_apply]

end Coordinates

/-- Matrix version: the entries of the very same surjective map used for the marks and
polar tests are algebraically independent in the caller's ambient coordinates. -/
theorem exists_matrix_shore {J : Type*} [Fintype J] (k : Subfield ℝ) [Countable k]
    (e : Basis J ℝ V) (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (X Y : Finset (Space V))
    (hX : ∀ U ∈ X, finrank ℝ U = c + 1) (hc : c < finrank ℝ V) :
    ∃ s : Shore B X Y c, AlgebraicIndependent k (cutMatrix e s.g) := by
  obtain ⟨u, hu, s, hs⟩ := exists_generic_shore k (matrixBasis e c) B hB X Y hX hc
  exact ⟨s, by rwa [hs, cutMatrix_pencil]⟩

end Erdos1083.SplitShore32
