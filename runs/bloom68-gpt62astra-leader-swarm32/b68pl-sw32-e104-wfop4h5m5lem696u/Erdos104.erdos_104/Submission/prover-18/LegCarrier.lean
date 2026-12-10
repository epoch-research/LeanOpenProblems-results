import Submission.ChartSeedCarrier
import Submission.PairedSeeds

/-! # Sharp carrier equations on a native seven-seed leg

`single` takes a discriminant square in the joint *site* field of the larger
leg. `pair` takes a discriminant-product square in the joint *seed* field from
a nonidentity flip, finds its true unary partner using the provided `Leg`, and
returns equations for both conjugates at once. The fields and point tuples in
the square hypotheses are not repackaged. -/

namespace Erdos104.LegCarrier
noncomputable section
open Filter RaggedScalars Polynomial StaticMarked PairedSeeds GermSeeds StaticSeeds SevenDegree UnaryFlip
open scoped Erdos104.RaggedScalars

variable {I E N F K : Type} [Field F] [Field K] [Algebra F K]
local notation "f₀" => algebraMap F K
abbrev Constants (I : Type) (g : F →+* K) := fun _ : I ↦ g.fieldRange

def pack (V : Ultrafilter I) (ν : I→N) (b c : Fin 7 → N → K × K) : Set (G V K) :=
  coords (pt V ∘ atRows ν b) ∪ coords (pt V ∘ atRows ν c)

omit [Field K] in
private theorem pack_finite (V : Ultrafilter I) (ν : I→N) (b c : Fin 7→N→K×K) : (pack V ν b c).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union ((Set.finite_range _).union (Set.finite_range _))

private theorem pack_image (V : Ultrafilter E) (π : E→I) (ν : I→N) (η:E→N) (hp : ν ∘ π = η)
    (b c : Fin 7→N→K×K) : pack V η b c ⊆ lift V π '' pack (V.map π) ν b c := by
  subst η
  rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|(⟨i,rfl⟩|⟨i,rfl⟩))
  · exact ⟨_,Or.inl (.inl ⟨i,rfl⟩),rfl⟩
  · exact ⟨_,Or.inl (.inr ⟨i,rfl⟩),rfl⟩
  · exact ⟨_,Or.inr (.inl ⟨i,rfl⟩),rfl⟩
  · exact ⟨_,Or.inr (.inr ⟨i,rfl⟩),rfl⟩

omit [Algebra F K] in
private theorem guard (V : Ultrafilter E) (π:E→I) (a:E→F) (f : F→+*K)
    (ha : ∀ r:I→F,¬∀ᶠ e in V,a e=r (π e)) : ∀ r:I→K,¬∀ᶠ e in V, f (a e)=r (π e) := by
  intro r hr
  let c := Function.invFun f
  apply ha (c ∘ r)
  filter_upwards [hr] with e he
  change a e = c (r (π e))
  rw [←he]
  exact (Function.leftInverse_invFun f.injective (a e)).symm

private theorem outside (U : Ultrafilter I) (z : I→K) (hz : ∀ᶠ i in U,Transcendental F (z i)) :
  ∀ᶠ i in U,z i ∉ (algebraMap F K).fieldRange := by
  apply hz.mono
  rintro i h ⟨r,he⟩
  exact h (he ▸ isAlgebraic_algebraMap (A:=K) r)

abbrev Observer (V : Ultrafilter E) (a:E→F×F) : G V K × G V K := pt V (onPt f₀ ∘ a)

variable (V : Ultrafilter E) (π:E→I) (ν:I→N) (η:E→N) (b c:Fin 7→N→K×K) (p:I→K×K) (a:E→F×F)
local notation "U" => V.map π
local notation "O" => small (V.map π) (Constants I f₀)
local notation "Su" => Sfield (V.map π) f₀ (atRows ν b) (atRows ν c)
local notation "Sj" => Sfield V f₀ (atRows η b) (atRows η c)
local notation "up" => pt (V.map π) p
local notation "jp" => pt V (p ∘ π)
local notation "obs" => Observer (K:=K) V a
variable [IsAlgClosed F] [CharZero K]

/-- Single square from `comparable`, through the actual site, with ordinate
degree at most one. -/
theorem single (hp : ν ∘ π=η) (hm : ∀ᶠ i in U, Transcendental F (p i).1)
    (ha : ∀r:I→F,¬∀ᶠ e in V,(a e).1=r (π e)) (u : fieldOf Sj jp)
    (hu : (u.1 : G V K)^2 = disc obs.1 obs.2 jp.1 jp.2) :
    ∃P:O[X][X], Irreducible P ∧ P.natDegree ≤ 1 ∧ evalPair P obs.1 obs.2 = 0 ∧ evalPair P up.1 up.2 = 0 := by
  let _ : ∀i,IsAlgClosed (Constants I f₀ i) := fun _ ↦ IsAlgClosed.of_ringEquiv F _ (f₀).rangeRestrictFieldEquiv
  let _ : Algebra (G V F) (G V K) := (rowHom V f₀).toAlgebra
  exact ChartSeedCarrier.single V π (Constants I f₀) (F:=G V F) (ChartSeedCarrier.row_coeff V f₀ (rowHom V f₀) (fun _ ↦ rfl))
    (pack U ν b c) (pack_finite ..) (pack V η b c) (pack_image V π ν η hp b c)
    (fun e↦(f₀).rangeRestrictField (a e).1) (fun e↦(f₀).rangeRestrictField (a e).2)
    (fun i↦(p i).1) up.2 (outside U _ hm) (guard V π _ f₀ ha) u hu

/-- Product square from `independent`, after a unary partner was selected.
This preserves the *given* unary flip. -/
theorem pair_chosen (hp : ν ∘ π=η) (hm : ∀ᶠ i in U, Transcendental F (p i).1)
    (ha : ∀r:I→F,¬∀ᶠ e in V,(a e).1=r (π e)) (σ:Gal(fieldOf Su up/Su))
    (quad : QuadraticAtMost Su up) (hne : (other up σ).1≠up.1) (u:Sj)
    (hu : let op:=onPt (pull V π) (other up σ); (u.1 : G V K)^2 = disc obs.1 obs.2 jp.1 jp.2 * disc obs.1 obs.2 op.1 op.2) :
    ∃P:O[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧ evalPair P obs.1 obs.2 = 0 ∧
      ∃ i:Fin 3, let op:=other up σ;
        evalPair P up.1 (ChartSeedCarrier.menu up.1 up.2 op.1 op.2 i) = 0 ∧
        evalPair P op.1 (ChartSeedCarrier.menu op.1 op.2 up.1 up.2 i) = 0 := by
  let _ : ∀i,IsAlgClosed (Constants I f₀ i) := fun _ ↦ IsAlgClosed.of_ringEquiv F _ (f₀).rangeRestrictFieldEquiv
  let _ : Algebra (G V F) (G V K) := (rowHom V f₀).toAlgebra
  let _ : Algebra (G U F) (G U K) := (rowHom U f₀).toAlgebra
  exact ChartSeedCarrier.paired V π (Constants I f₀) (k:=G U F) (F:=G V F)
    (ChartSeedCarrier.row_coeff_eq U f₀ (rowHom U f₀) (fun _↦rfl)) (ChartSeedCarrier.row_coeff V f₀ (rowHom V f₀) (fun _↦rfl))
    (pack U ν b c) (pack_finite ..) (pack V η b c) (pack_image V π ν η hp b c)
    (fun e↦(f₀).rangeRestrictField (a e).1) (fun e↦(f₀).rangeRestrictField (a e).2)
    (fun i↦(p i).1) up.2 (outside U _ hm) (guard V π _ f₀ ha) (fieldPt Su up).1 (fieldPt Su up).2 rfl rfl
    σ quad hne.symm u hu

/-- Native `PairedSeeds.Leg` (either role) endpoint from the actual joint flip.
The output records the compatibility and reality of the *very same unary tuple*
that is used for both output carrier hits. -/
theorem pair (hp : ν ∘ π=η) (hm : ∀ᶠ i in U, Transcendental F (p i).1)
    (ha : ∀r:I→F,¬∀ᶠ e in V,(a e).1=r (π e)) (τ:K→+*K) (T: Leg V π τ Su Sj p)
    (χ:Gal(fieldOf Sj jp/Sj)) (hn:χ≠1) (u:Sj)
    (hu : let op:=other jp χ; (u.1 : G V K)^2 = disc obs.1 obs.2 jp.1 jp.2 * disc obs.1 obs.2 op.1 op.2) :
    ∃ σ:Gal(fieldOf Su up/Su), let op:=other up σ;
      σ≠1 ∧ onPt (pull V π) op = other jp χ ∧ rowHom U τ op.1 = op.2 ∧ op.1≠up.1 ∧ op.2≠up.2 ∧
      ∃P:O[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧ evalPair P obs.1 obs.2 = 0 ∧
      ∃i:Fin 3, evalPair P up.1 (ChartSeedCarrier.menu up.1 up.2 op.1 op.2 i) = 0 ∧
        evalPair P op.1 (ChartSeedCarrier.menu op.1 op.2 up.1 up.2 i) = 0 := by
  obtain ⟨σ,hσ,eσ,rσ,hz,hw⟩ := T.other_compat χ hn
  refine ⟨σ,hσ,eσ,rσ,hz,hw,?_⟩
  apply pair_chosen V π ν η b c p a hp hm ha σ T.unary_degree hz u
  dsimp only at hu ⊢
  rwa [eσ]

end
end Erdos104.LegCarrier
