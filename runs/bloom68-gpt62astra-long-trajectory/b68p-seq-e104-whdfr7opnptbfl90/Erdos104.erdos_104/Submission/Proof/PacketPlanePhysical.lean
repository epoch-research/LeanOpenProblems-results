import Submission.Proof.PacketPlaneRoots
import Submission.Proof.PacketPlaneWall
import Submission.Proof.RectangleIncidenceRank

/-! # Pair-full physical packet: the two-position rank test
If the decoration is a plane, no two curve pins on either marginal can use
one clock. The argument uses two different *selected sites*. -/
namespace Audit104.PacketPlane
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} {P Q Z : IntermediateField k ℂ}

/-- An actual Euclidean point in a complexified marginal, with both isotropic entries. -/
structure Pin {k : Subfield ℂ} (P : IntermediateField k ℂ) where
  p : P
  q : P
  dual : (q:ℂ)=conj (p:ℂ)

abbrev Pin.pt (a : Pin P) : ℂ := a.p
abbrev Pin.Plane (a : Pin P) := Varies (k := k) a.p a.q
abbrev Pin.Nonconstant (a : Pin P) := a.pt∉k

theorem Pin.holds (a : Pin P) : Holds P.toSubfield a.pt := ⟨a.p.2,a.dual ▸ a.q.2⟩

theorem Pin.trans [IsAlgClosed k] (a : Pin P) (h : a.Nonconstant) : Transcendental k a.p :=
  trans_of_nonconstant fun z e ↦ h ((show a.pt=(z:ℂ) from congrArg Subtype.val e) ▸ z.2)

theorem Pin.trans_dual [IsAlgClosed k] (stab : ∀ z∈k, conj z∈k) (a : Pin P) (h : a.Nonconstant) : Transcendental k a.q := by
  apply trans_of_nonconstant; intro z e; apply h
  have eq : (a.q:ℂ)=(z:ℂ) := congrArg Subtype.val e
  have hm := stab _ (eq ▸ z.2 : (a.q:ℂ)∈k); simpa only [a.dual,RCLike.conj_conj] using hm

theorem pair_indep {F L : Type*} [Field F] [Field L] [Algebra F L] {a b : L}
    (ha : Transcendental F a) (hb : Transcendental F⟮a⟯ b) : AlgebraicIndependent F ![a,b] := by
  let x := fun _ : Unit ↦ a
  have hx : AlgebraicIndependent F x := algebraicIndependent_unique_type_iff.mpr ha
  have he := (hx.option_iff_transcendental b).mpr (by rw [range_const]; exact transcendental_adjoin_iff.mp hb)
  let v : Fin 2 → Option Unit := ![some (),none]
  have hv : Function.Injective v := by decide +revert
  have e : (fun o : Option Unit ↦ o.elim b x) ∘ v = ![a,b] := funext fun i ↦ by fin_cases i <;> rfl
  exact e ▸ he.comp v hv

theorem second_free {F L : Type*} [Field F] [Field L] [Algebra F L] {a b : L}
    (hi : AlgebraicIndependent F ![a,b]) : Transcendental F⟮a⟯ b := by
  have e := hi.transcendental_adjoin (i := 1) (s := {(0:Fin 2)}) (by decide)
  rw [image_singleton] at e; exact transcendental_adjoin_iff.mpr e

theorem closed_chord (K : Subfield ℂ) [IsAlgClosed K] {a b h : ℂ} (A : Holds K a) (B : Holds K b)
    (ne : a≠b) (au : ‖a-h‖=1) (bu : ‖b-h‖=1) : Holds K h := by
  let f : K := disc ⟨_,A.1⟩ ⟨_,A.2⟩ ⟨_,B.1⟩ ⟨_,B.2⟩
  have alg {z : ℂ} (hz : IsAlgebraic K z) : z∈K := by
    obtain ⟨u,e⟩ := mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K ℂ) ▸ mem_algebraicClosure_iff.mpr hz)
    exact (show (u:ℂ)=z from e) ▸ u.2
  have ii : Complex.I∈K := alg (IsAlgebraic.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; simpa using (isAlgebraic_algebraMap (A := ℂ) (-1:K))))
  have sq : IsSquare f := IsAlgClosed.exists_eq_mul_self _
  exact dual_closed A ((square_iff_selected ii A B ne au bu).mp sq) ((norm_sub_rev ..).trans au)

/-- Over a plane decoration, at least two scalar degrees of freedom are
needed in ANY pair of positions, even with repeated tuple entries allowed. -/
theorem two_position {n : ℕ} (a : Fin n → Pin P) (b : Fin n → Pin Q) (c : Pin Z) {h : Fin n → ℂ}
    (M : Proper (fun i ↦ (a i).pt) (fun i ↦ (b i).pt) c.pt h) (ind : PairFree Q Z)
    (plane : c.Plane) (nc : Transcendental k c.p) {i j : Fin n} (ne : i≠j) (clock : ℂ)
    (hi : Holds (curveField k clock).toSubfield (a i).pt) (hj : Holds (curveField k clock).toSubfield (a j).pt) : False := by
  let F := curveField Q clock
  have : IsAlgClosed F := curveField_closed clock
  have le : curveField k clock ≤ F.restrictScalars k := by
    intro x hx
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top_of_subalgebra_le (show k⟮clock⟯.toSubalgebra ≤ (Q⟮clock⟯.restrictScalars k).toSubalgebra from
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self Q clock)) (mem_algebraicClosure_iff.mp hx))
  have site {l} (pin : Holds (curveField k clock).toSubfield (a l).pt) : Holds F.toSubfield (h l) :=
    closed_chord F.toSubfield ⟨le pin.1,le pin.2⟩ ⟨F.algebraMap_mem (b l).p,(b l).dual ▸ F.algebraMap_mem (b l).q⟩ (M.ab l) (M.au l) (M.bu l)
  have C := closed_chord F.toSubfield (site hi) (site hj) (M.sites.ne ne) ((norm_sub_rev ..).trans (M.cu i)) ((norm_sub_rev ..).trans (M.cu j))
  have free := PairFree.indep Q Z ind (pair_indep nc (show Transcendental k⟮c.p⟯ c.q from fun e ↦ plane (mem_algebraicClosure_iff.mpr e)))
  have corr : ∀ l : Fin 2, (Z.val ∘ ![c.p,c.q]) l ∈ acl Q (range (fun _ : Fin 2 ↦ clock)) := by
    rw [range_const]; intro l; fin_cases l; exact C.1; change (c.q:ℂ)∈F; rw [c.dual]; exact C.2
  exact Fin.zero_ne_one ((independent_of_acl free corr).injective (a₁ := 0) (a₂ := 1) rfl)

end
end Audit104.PacketPlane
