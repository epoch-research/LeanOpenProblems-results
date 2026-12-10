import Submission.PairedSeeds
import Submission.SquareCases

/-! Definitive branches on the two true unary legs over one mark-index seed
subfield. Signs are put in the static-carrier convention `D*(4-D)` using
a square root of `-1` from the original static scalar field, not an ambient
root chosen ad hoc. -/
namespace Erdos104.PairedCases
open Filter GermSeeds PairedSeeds SevenDegree UnaryFlip
open CartesianCircleFields (Pt)
open SquareCases (RootIn)
open FlipCircles (Mark ofF)
open scoped IntermediateField
noncomputable section
variable {F K J B C : Type*} [Field F] [Field K]

/-- The normalized discriminant of the static Taylor argument. -/
abbrev delta {L:Type*} [Field L] (a b:Pt L) :=
  (a.1-b.1)*(a.2-b.2)*(4-(a.1-b.1)*(a.2-b.2))

theorem neg_split {L:Type*} [Field L] (a b:Pt L) : SplitCircleFields.disc a b = -delta a b := by
  unfold SplitCircleFields.disc SplitCircleFields.dist delta;ring

theorem convert_root {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A:IntermediateField k L} {a b:Pt L} (ii:k) (hi:ii^2= -1)
    (h:RootIn A (SplitCircleFields.disc a b)) : RootIn A (delta a b) := by
  obtain ⟨r,hr⟩:=h
  have hia : (algebraMap k L ii)^2= -1 := by rw [← map_pow,hi,map_neg,map_one]
  refine ⟨algebraMap k A ii*r,?_⟩
  change ((algebraMap k L ii)*(r:L))^2=_
  rw [mul_pow,hia,hr,neg_split];ring

/-- No complexification choices needed in the joint germ. This also works
when `F` is transcendental of arbitrary cardinality and its image is not
pointwise fixed by conjugation. -/
theorem iiSeed [IsAlgClosed F] (V:Ultrafilter J) (f:F→+*K) (b c:Fin 7→J→Pt K) :
    ∃ ii:Sfield V f b c,ii^2= -1 := by
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq (-1:F) zero_lt_two
  let g := (Germ.coeRingHom (V:Filter J)).comp (Pi.constRingHom J F)
  let _ := (rowHom V f).toAlgebra
  let ψ := (algebraMap (G V F) (seed V f b c)).comp g
  have h : (ψ t)^2= -1 := by rw [←map_pow,ht,map_neg,map_one]
  exact ⟨ψ t,h⟩

variable (V:Ultrafilter J) (π:J→B) (bar:K→+*K) (U:Subfield (G (V.map π) K)) (p:B→Pt K)

abbrev Auto := Gal((SevenDegree.fieldOf U (pt (V.map π) p))/U)

abbrev alt (σ:Auto V π U p) : Pt (G (V.map π) K) := UnaryFlip.other (pt (V.map π) p) σ

abbrev lifted (σ:Auto V π U p) : Pt (G V K) := SevenDegree.onPt (pull V π) (alt V π U p σ)

/-- The unary conjugate remains in the unary site field and real split,
with both coordinates changed. The witness is its actual automorphism. -/
structure GoodAlt (σ:Auto V π U p) : Prop where
  nontriv : σ≠1
  real : rowHom (V.map π) bar (alt V π U p σ).1=(alt V π U p σ).2
  moveZ : (alt V π U p σ).1≠(pt (V.map π) p).1
  moveW : (alt V π U p σ).2≠(pt (V.map π) p).2

variable (πB:J→B) (πC:J→C) (UB:Subfield (G (V.map πB) K)) (UC:Subfield (G (V.map πC) K))
variable (S:Subfield (G V K)) (p:B→Pt K) (v:C→Pt K)

structure Double (a q:Pt (G V K)) (σ:Auto V πB UB p) (τ:Auto V πC UC v) : Prop where
  realB : GoodAlt V πB bar UB p σ
  realC : GoodAlt V πC bar UC v τ
  midpoint : pt V (p ∘ πB)+lifted V πB UB p σ = pt V (v ∘ πC)+lifted V πC UC v τ
  fourth : SplitCircleFields.hit (a+pt V (v ∘ πC)-lifted V πB UB p σ) q
  left : ∃ r:S,(r:G V K)^2=delta a (pt V (p ∘ πB))*delta a (lifted V πB UB p σ)
  right : ∃ r:S,(r:G V K)^2=delta a (pt V (v ∘ πC))*delta a (lifted V πC UC v τ)

/-- Input-output normal form: neither case has any hypothesis about
which individual joint site field contains the other one. -/
def Branch (a q:Pt (G V K)) : Prop :=
  RootIn (SevenDegree.fieldOf S (pt V (p ∘ πB))) (delta a (pt V (p ∘ πB))) ∨
  RootIn (SevenDegree.fieldOf S (pt V (v ∘ πC))) (delta a (pt V (v ∘ πC))) ∨
  ∃ σ τ,Double V bar πB πC UB UC S p v a q σ τ

/-- The field-only leg consumer; subsequent lemmas furnish the two
`miss` tests from the geometry and density of the genuine finite rows. -/
theorem from_legs [CharZero K]
    (LB:Leg V πB bar UB S p) (LC:Leg V πC bar UC S v)
    {a:Pt S} {q:Pt (G V K)} (mark:Mark (FlipCircles.split _) (ofF a) (pt V (p ∘ πB)) (pt V (v ∘ πC)) q)
    (ii:S) (hi:ii^2= -1)
    (mb:∀x:Pt (G (V.map πB) K), x.1≠(pt (V.map πB) p).1→¬SplitCircleFields.hit (onPt (pull V πB) x) q)
    (mc:∀x:Pt (G (V.map πC) K), x.1≠(pt (V.map πC) v).1→¬SplitCircleFields.hit (onPt (pull V πC) x) q) :
    Branch V bar πB πC UB UC S p v (ofF a) q := by
  let := germCharZero (k:=K) V
  have H := SquareCases.points a (pt V (p ∘ πB)) (pt V (v ∘ πC)) q
    LB.joint_degree LC.joint_degree mark (lifted V πB UB p) (lifted V πC UC v)
    (GoodAlt V πB bar UB p) (GoodAlt V πC bar UC v)
    (fun χ hx => by obtain ⟨σ,hs,eq,real,zb,wb⟩ := LB.other_compat χ hx; exact ⟨σ,⟨hs,real,zb,wb⟩,eq⟩)
    (fun χ hx => by obtain ⟨τ,ht,eq,real,zc,wc⟩ := LC.other_compat χ hx; exact ⟨τ,⟨ht,real,zc,wc⟩,eq⟩)
    (fun σ hs => mb _ hs.moveZ) (fun τ ht => mc _ ht.moveZ)
  rcases H with h|h|⟨σ,τ,hs,ht,O⟩
  · exact Or.inl (convert_root ii hi h)
  · exact Or.inr (Or.inl (convert_root ii hi h))
  · refine Or.inr (Or.inr ⟨σ,τ,hs,ht,O.midpoint,O.fourth,?_,?_⟩)
    · obtain ⟨r,hr⟩:=O.left;refine ⟨r,?_⟩; change (algebraMap S (G V K) r)^2 = _
      simpa only [FlipCircles.split,neg_split,neg_mul_neg] using hr
    · obtain ⟨r,hr⟩:=O.right;refine ⟨r,?_⟩; change (algebraMap S (G V K) r)^2 = _
      simpa only [FlipCircles.split,neg_split,neg_mul_neg] using hr

end
end Erdos104.PairedCases
