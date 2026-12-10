import Submission.Proof.BudgetClock22
import Submission.Proof.DiagLink10
import Submission.Proof.MidUse1

/-! # Local rough-row dichotomy, priced by the actual signed Selberg-square remainder
The prime bands, finite support, integer endpoints, square-root truncation, two volumes,
and fixed-before-mesh price are all literal. A hot row forces signed, not just absolute,
excess off any family meeting the masked-width tests. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Real Filter Finset
open scoped Topology Classical
namespace Erdos970.LocalKernel22
open ShelfFiscal17 Third10 LiteralPrice22
open SelMass1 KernelCoeff1 BinKernel1 Frontier1 MaskedBins1 GridPrice1
noncomputable section

def rows (z Y:ℕ) (a:ℤ) : Finset ℤ := (Ico a (a+Y)).filter fun x=>∀ p∈z.primesLE, ¬(p:ℤ)∣x

lemma postfilter {R W:ℕ} (h:W≤R) (Y:ℕ) (a:ℤ) :
    (rows W Y a).filter (fun x=>∀p∈R.primesLE \ W.primesLE, ¬(p:ℤ)∣x) = rows R Y a := by
  ext x
  simp only [rows,mem_filter]
  constructor
  · rintro ⟨⟨xI,xW⟩,xB⟩;refine ⟨xI,fun p hp =>?_⟩
    by_cases hw:p∈W.primesLE
    · exact xW p hw
    · exact xB p (mem_sdiff.mpr ⟨hp,hw⟩)
  · rintro ⟨xI,xR⟩;refine ⟨⟨xI,fun p hp=>xR _ (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩)⟩,?_⟩
    exact fun p hp=>xR p (mem_sdiff.mp hp).1

/-- Same four width tests as `MidRows1.Uniform`, no constraints on `D` outside the bank. -/
structure Width (K:ℕ) (D:ℕ→ℝ) : Prop where
  good : ∀k<K,0≤D k
  base : ∀k<499,D k=1
  first : (∑k ∈ range K,(D k*(((k:ℝ)+1)/500))/500) ≤ 758/1000
  expMoment : (∑k ∈ range K,(D k*exp (2*(k:ℝ)/500))/500) ≤ 15

/-- The `N,K` of the fine mesh/compact bank may be chosen arbitrarily after the strict root gain
and signed surplus. The (signed) sum in the second alternative is before division by `G²`. -/
theorem row : ∃ β>(0:ℝ), 4 < β*(log 2+1/2) ∧ ∃ δ>(0:ℝ),
  ∀ N K:ℕ,100≤N→499≤K→∀ᶠ Y:ℕ in atTop,∀a:ℤ,∀S:Finset (ℕ×ℕ),∀D:ℕ→ℝ,
  let R:=Y.sqrt
  let b:=meshBase (500*N) Y
  let w:=b^(500*N)
  let W:=b^(1000*N)
  let P:=R.primesLE\W.primesLE
  let Z:=rows W Y a
  let A:=moduli P R ×ˢ moduli P R
  let M:=(Y:ℝ)*fullV W
  let E:=(Y:ℝ)*fullV w
  Width K D → (∀v∈S,v∈A ∧ level b R v<K*N) →
  (∀v∈S, |discrepancy Z M (lcmOf v)| ≤ E*(clipped D (level b R v/N)+Tolerant1.tolerance K)/(lcmOf v:ℝ)) →
  ((rows R Y a).card:ℝ) ≤ 2*(Y:ℝ)/(log Y+β*log (log Y)) ∨
    δ*E < ∑v ∈ A\S,err Z P R M v :=by
  obtain ⟨β,β₀,βgain,ε,ε₀,δ,δ₀,hh⟩:=arithmetic_row
  refine ⟨β,β₀,βgain,δ,δ₀,?_⟩
  intro N K hN hK
  have hN':0<N:=by omega
  have hg:0<500*N:=by positivity
  have bt:=mesh_tends hg
  have hmiddle:=bt.eventually (MidUse1.middle N K hN hK)
  have hdiag:=bt.eventually (Diag10.G_grid ε₀ N hN')
  filter_upwards [BudgetClock22.radius hN',hdiag,hmiddle,hh (500*N) hg] with Y radius diag middle room
  intro a S D
  let R:=Y.sqrt
  let b:=meshBase (500*N) Y
  let w:=b^(500*N)
  let W:=b^(1000*N)
  let P:=R.primesLE\W.primesLE
  let Z:=rows W Y a
  let A:=moduli P R ×ˢ moduli P R
  let M:=(Y:ℝ)*fullV W
  let E:=(Y:ℝ)*fullV w
  have hw : (gridW (500*N) Y)^2 = W :=by
    change (b^(500*N))^2=b^(1000*N); rw [←pow_mul];congr 1;omega
  change Width K D → (∀v∈S,v∈A ∧ level b R v<K*N) →
    (∀v∈S, |discrepancy Z M (lcmOf v)| ≤ E*(clipped D (level b R v/N)+Tolerant1.tolerance K)/(lcmOf v:ℝ)) →
    ((rows R Y a).card:ℝ) ≤ 2*(Y:ℝ)/(log Y+β*log (log Y)) ∨ δ*E < ∑v ∈ A\S,err Z P R M v
  intro width bank test
  have hp:∀ p∈P,p.Prime:=fun _ h=>(Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hW:∀ p∈P,W<p:=by
    intro p h; by_contra! no;exact (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨no,hp p h⟩)
  have E₀:0≤E:=mul_nonneg (Nat.cast_nonneg _) (fullV_pos _).le
  have square_:=middle R radius.1 radius.2.1 P hp hW Z S M E D E₀ bank width.good width.base width.first width.expMoment test
  rw [show Z.filter (fun x=>∀p∈P,¬(p:ℤ)∣x) = rows R Y a by exact postfilter radius.2.2.2 _ _] at square_
  apply room _ (G P R) (∑v ∈ A\S,err Z P R M v)
  · rw [hw];exact (le_div_iff₀ (fullV_pos _)).mp (diag R radius.1)
  · rw [hw];exact square_

/-- Canonical maximal admissible selection, computed from the actual signed-origin divisibility
counts. No conditional `on S` hypotheses remain: failure of the survivor bound forces this *one*
completely specified sum to be large. -/
def selection (A:Finset (ℕ×ℕ)) (b R N K:ℕ) (D:ℕ→ℝ) (Z:Finset ℤ) (M E:ℝ) : Finset (ℕ×ℕ) :=
  A.filter fun v=> level b R v<K*N ∧ |discrepancy Z M (lcmOf v)| ≤
    E*(clipped D (level b R v/N)+Tolerant1.tolerance K)/(lcmOf v:ℝ)

theorem selected_row : ∃ β>(0:ℝ),4<β*(log 2+1/2) ∧ ∃δ>(0:ℝ),
  ∀N K:ℕ,100≤N→499≤K→∀ᶠ Y:ℕ in atTop,∀a:ℤ,∀D:ℕ→ℝ,
  let R:=Y.sqrt
  let b:=meshBase (500*N) Y
  let w:=b^(500*N)
  let W:=b^(1000*N)
  let P:=R.primesLE\W.primesLE
  let Z:=rows W Y a
  let A:=moduli P R ×ˢ moduli P R
  let M:=(Y:ℝ)*fullV W
  let E:=(Y:ℝ)*fullV w
  Width K D → 2*(Y:ℝ)/(log Y+β*log (log Y)) < ((rows R Y a).card:ℝ) →
  δ*E < ∑v ∈ A \ selection A b R N K D Z M E,err Z P R M v :=by
  obtain ⟨β,hb,hg,δ,hd,hh⟩:=row
  refine ⟨β,hb,hg,δ,hd,?_⟩
  intro N K hN hK
  filter_upwards [hh N K hN hK] with Y h
  intro a D R b w W P Z A M E wid hot
  let S := selection A b R N K D Z M E
  apply (h a S D wid (fun _ h=>⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩) (fun _ h=>(mem_filter.mp h).2.2)).resolve_left hot.not_ge

end
end Erdos970.LocalKernel22
