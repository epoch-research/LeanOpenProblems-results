import Submission.Proof.Work.NativePrimary7
import Submission.Proof.Work.ZeroBit7
import Submission.Proof.Work.RankFiveRule1

/-! # Positive red order: pay all primary and nonflat secondary masks -/
noncomputable section
namespace Erdos1083.NativeFive7
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29 NativeScreen29 PrimarySite7
open Finset MvPolynomial
open scoped Classical
variable {d e f L δ θ D F : ℕ} {ε A G : ℝ} {i : SplitInput RealCanon d e f L}
    {X Y : Finset (Space i.A.V)} {I J : Type*}
    {S : Set (SplitEndpoint32.Pt (width d (e+δ)))} {V : Set (SplitEndpoint32.Pt (width d (f+θ)))}
    {T : Charts i X Y δ θ} {E : Finset (Space i.A.V × Space i.A.V)}
    {R : Cover (RingHom.id ℝ) S I} {B : Cover (RingHom.id ℝ) V J}
    {C : Scene T E R B D F} {ij : I × J}

/-- All payments concern the literal f886 masks. If the row bill is not taken, both bits
are zero and the entire row mask has saturated secondary traces on the original blue patch. -/
theorem pay (c : Cell C ij) (he : 0<e) (hA : 0≤A) (p : PrimaryRule (max D F) d e f L ε A)
    (five : f=0 → RankFiveRule1.Rule F d e ε G) :
    ((c.mask.highCol.card : ℝ) ≤ max A G * price (d-e) (d-f) i.R ε) ∧
    (((c.mask.highRow.card : ℝ) ≤ max A G * price (d-e) (d-f) i.R ε) ∨
      (f=0 ∧ δ=0 ∧ θ=0 ∧ c.blue.h=orderSum d e f-1 ∧ c.red.h=orderSum d e f ∧
       ∀ z ∈ c.mask.highRow, Strat.Block.ProjGE (B.U ij.2 ∩ {x | eval x (T.blueEq z.1)=0}) (orderSum d e f-2))) := by
  have hp : 0 < e+f := by omega
  have hprice : 0 ≤ price (d-e) (d-f) i.R ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have leA := mul_le_mul_of_nonneg_right (le_max_left A G) hprice
  refine ⟨((NativePrimary7.columns c p hA hp).resolve_right (fun h ↦ (Nat.ne_of_gt he) h.1)).trans leA, ?_⟩
  rcases NativePrimary7.rows c p hA hp with paid | ⟨hf,_,hb,hr,high⟩
  · exact Or.inl (paid.trans leA)
  have occ := c.occupied.choose_spec
  have hθ := ZeroBit7.blue T ⟨_,(mem_product.mp (C.ends (C.P.bin_subset ij occ))).2⟩ hf
  by_cases hδ : δ=0
  · exact Or.inr ⟨hf,hδ,hθ,hb,hr,high⟩
  have hδ1 : δ=1 := by have := C.hδ; omega
  subst f θ δ
  left
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A G) hprice)
  exact five rfl L i X Y T _ (B.U ij.2) (B.b ij.2) (RingHom.id ℝ)
    (C.blue_bounded.complexity_le _ c.slots.2) (fun x hx ↦ (B.regular _ c.slots.2 x hx).1) hb.le
    (fun _ hz ↦ (c.highRow hz).2.1) (fun _ hz ↦ (c.highRow hz).2.2.1) c.blue_subRoot
    (fun _ hz ↦ (c.highRow hz).2.2.2.2.1) high
end Erdos1083.NativeFive7
