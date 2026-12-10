import Submission.AlternateNull
import Submission.PairedCases

/-! From genuine density-filter marks and the two seven-opposite-witness
rosters to normalized single or double square branches. Every field and
automorphism in the conclusion is the canonical one on the given roster. -/
namespace Erdos104.PairedCases
open Filter GermSeeds PairedSeeds SevenDegree
open CartesianCircleFields (Pt)
open FlipCircles (Mark ofF)
noncomputable section
variable {J K : Type*} [Field K]

/-- All marked tests are transferred using the actual same representatives. -/
theorem pt_mark (V:Ultrafilter J) (a b c q:J→Pt K)
    (h:∀ᶠ e in V,Mark (FlipCircles.split K) (a e) (b e) (c e) (q e)) :
    Mark (FlipCircles.split (G V K)) (pt V a) (pt V b) (pt V c) (pt V q) :=
  ⟨pt_ne V (h.mono (fun _ hh=>hh.ab)),pt_ne V (h.mono fun _ hh=>hh.ac),
   pt_ne V (h.mono fun _ hh=>hh.bc),Germ.coe_eq.mpr (h.mono fun _ hh=>hh.ha),
   Germ.coe_eq.mpr (h.mono fun _ hh=>hh.hb),Germ.coe_eq.mpr (h.mono fun _ hh=>hh.hc)⟩

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Algebra F K]
variable {E B C:ℕ→Type*} [∀n,Fintype (E n)]

open Classical in
/-- The actual two-leg trichotomy over the *same* mark ultrafilter. This
consumes rowwise seven-witness geometry (not a priori degree bounds),
an authentic-center injection, and the usual positive-density estimates.
It requires no `IsQuadraticExtension`, joint noncollapse, nondegenerate
reflection, unexplained extra-hit exclusion, or ambient square witness. -/
theorem triage (V:Ultrafilter (Sigma E)) (hV:(V:Filter _)≤MarkGeneric.densityFilter E)
    (b:∀n,E n→B n) (c:∀n,E n→C n) (πB:Sigma E→Sigma B) (πC:Sigma E→Sigma C)
    (hB:∀n (e:E n),πB ⟨n,e⟩=⟨n,b n e⟩) (hC:∀n (e:E n),πC ⟨n,e⟩=⟨n,c n e⟩)
    {w:ℕ→ℕ} {D:ℕ} (hw:Tendsto w atTop atTop) (hd:∀ᶠ n in atTop,w n^2 ≤ D*Fintype.card (E n))
    (bw:∀ᶠ n in atTop,(Finset.univ.image (b n)).card ≤ w n) (cw:∀ᶠ n in atTop,(Finset.univ.image (c n)).card ≤ w n)
    (t:UnaryFlip.StarOver F K) (sb sc:Fin 7→ℕ→Pt K)
    (RB:Rows V πB Sigma.fst sc t) (RC:Rows V πC Sigma.fst sb t)
    (real:∀ᶠ (e:Sigma E) in V,∀j,t.amb (sb j e.1).1=(sb j e.1).2 ∧ t.amb (sc j e.1).1=(sc j e.1).2)
    (a:Sigma E→Pt F) (q:Sigma E→Pt K)
    (hq:∀n, Function.Injective (fun e:E n=>(q ⟨n,e⟩).1))
    (mark:∀e,Mark (FlipCircles.split K) (onPt (algebraMap F K) (a e)) (RB.p (πB e)) (RC.p (πC e)) (q e)) :
    let f:=algebraMap F K
    let S:=Sfield V f (atRows Sigma.fst sb) (atRows Sigma.fst sc)
    let UB:=Sfield (V.map πB) f (atRows Sigma.fst sb) (atRows Sigma.fst sc)
    let UC:=Sfield (V.map πC) f (atRows Sigma.fst sb) (atRows Sigma.fst sc)
    Branch V t.amb πB πC UB UC S RB.p RC.p (pt V (fun i=>onPt f (a i))) (pt V q) := by
  classical
  let := charZero_of_injective_algebraMap (algebraMap F K).injective
  have nb : Sigma.fst ∘ πB = Sigma.fst := funext fun ⟨n,e⟩=>congrArg Sigma.fst (hB n e)
  have nc : Sigma.fst ∘ πC = Sigma.fst := funext fun ⟨n,e⟩=>congrArg Sigma.fst (hC n e)
  obtain ⟨LB,LC⟩:=paired V πB πC Sigma.fst Sigma.fst Sigma.fst nb nc t sb sc RB RC real
  let sa := staticPt V (algebraMap F K) (atRows Sigma.fst sb) (atRows Sigma.fst sc) a
  have m := pt_mark V (fun i=>onPt (algebraMap F K) (a i)) (RB.p ∘ πB) (RC.p ∘ πC) q (.of_forall mark)
  obtain ⟨ii,hi⟩:=iiSeed V (algebraMap F K) (atRows Sigma.fst sb) (atRows Sigma.fst sc)
  refine from_legs V t.amb πB πC _ _ _ RB.p RC.p LB LC (a:=sa) m ii hi ?_ ?_
  · intro x hx
    exact AlternateNull.not_hit V hV b πB hB hw hd bw (Prod.fst ∘ RB.p) (Prod.snd ∘ RB.p)
      (Prod.fst ∘ q) (Prod.snd ∘ q) hq (fun e=>(mark e).hb) x.1 x.2 hx
  · intro x hx
    exact AlternateNull.not_hit V hV c πC hC hw hd cw (Prod.fst ∘ RC.p) (Prod.snd ∘ RC.p)
      (Prod.fst ∘ q) (Prod.snd ∘ q) hq (fun e=>(mark e).hc) x.1 x.2 hx

end
end Erdos104.PairedCases
