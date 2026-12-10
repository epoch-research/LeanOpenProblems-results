import Submission.Proof.VerticalCutLayer

/-! Three disjoint contributions on a component: coarse zeros,
noncontained traces on the relative cut, and the request with both traces
contained. Only the latter is exported to the sweep. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MvPolynomial MesoPack HamPartition
open scoped Classical
variable {T : Table} {D : ℕ}

/-- A semantic test on the ENTIRE component, not an interpolation claim on
a window or the finite measured abscissas. -/
def containedOver (q : PP) (p : P4) (f : G) := ∀ x : ℂ, eval (xy x) q=0 → f.den.eval x≠0 → eval (point x (f.val x)) p=0

theorem trace_hits (q : PP) (ir : Irreducible q) (p : P4) (f : G) (hd : bounded f D) (bad : ¬ containedOver q p f) (X : Finset ℂ)
    (hits : ∀ x∈X,eval (xy x) q=0 ∧ f.den.eval x≠0 ∧ eval (point x (f.val x)) p=0) :
    X.card ≤ 2*q.totalDegree*((2*D+1)*p.totalDegree) := by
  obtain ⟨F,deg,rd⟩ := graph_pull f hd p; have non : ¬q∣F := by
    rintro ⟨a,eq⟩; apply bad; intro x xq nx; obtain ⟨c,cp,cF⟩ := rd x nx
    rw [eq,map_mul,xq,zero_mul] at cF; exact (mul_eq_zero.mp cF.symm).resolve_left cp.ne'
  have b := Bezout.degree ir non (fun x : X ↦ xy x.val) (fun a b eq ↦ Subtype.ext (Complex.ext (congrFun eq 0) (congrFun eq 1))) (fun i ↦ by
    obtain ⟨base,nx,w⟩ := hits i.val i.property; obtain ⟨c,_,e⟩ := rd i.val nx; exact ⟨base,e.trans (by rw [w,mul_zero])⟩)
  simpa only [Fintype.card_coe] using b.trans (Nat.mul_le_mul_left _ deg)

def request (C : Chart T D) (q : PP) (F : RelCuts q) (S : Finset ℂ) := S.filter fun z ↦
  eval (xy (C.x z)) F.coarse.wall≠0 ∧ (∀ j, containedOver q F.fine.wall (C.atG j z))

theorem base_loss (C : Chart T D) (q : PP) (ir : Irreducible q) (F : RelCuts q) (S : Finset ℂ) (hs : S⊆T.sites) (onQ : ∀ z∈S,eval (xy (C.x z)) q=0) :
    S.card ≤ (openSites C S F.coarse F.fine).card + (request C q F S).card +
      T.pins.card*(2*q.totalDegree*F.coarse.degree) + 2*T.pins.card*(2*q.totalDegree*((2*D+1)*F.fine.degree)) := by
  classical
  let base (z : ℂ) := eval (xy (C.x z)) F.coarse.wall=0
  let fine (z : ℂ) := eval (C.coord z) F.fine.wall=0
  let E := S.filter base; let V := S.filter fun z ↦ fine z ∧ ∃ j, ¬containedOver q F.fine.wall (C.atG j z)
  have small : E.card ≤ T.pins.card*(2*q.totalDegree*F.coarse.degree) := by
    apply (card_le_mul_card_image (f := C.x) E T.pins.card (fun x _ ↦ C.x_cap _ ((filter_subset ..).trans ((filter_subset ..).trans hs)) x (fun _ h ↦ (mem_filter.mp h).2))).trans
    apply Nat.mul_le_mul_left; let X := E.image C.x
    have P (i : X) : eval (xy i.val) q=0 ∧ eval (xy i.val) F.coarse.wall=0 := by
      obtain ⟨z,hz,eq⟩ := mem_image.mp i.property; rw [←eq]; exact ⟨onQ z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have b := Bezout.degree ir F.properBase (fun i : X ↦ xy i.val) (fun _ _ eq ↦ Subtype.ext (Complex.ext (congrFun eq 0) (congrFun eq 1))) P
    rw [Fintype.card_coe] at b; change X.card ≤ 2*q.totalDegree*F.coarse.degree; exact b.trans (Nat.mul_le_mul_left _ (totalDegree_finsetProd ..))
  let side (z : ℂ) := if h : z∈V then (mem_filter.mp h).2.2.choose else 0
  have non {z} (hz : z∈V) : ¬containedOver q F.fine.wall (C.atG (side z) z) := by simpa [side,hz] using (mem_filter.mp hz).2.2.choose_spec
  have cut : V.card ≤ 2*T.pins.card*(2*q.totalDegree*((2*D+1)*F.fine.degree)) := by
    apply charge_graphs C V ((filter_subset ..).trans hs) _ side; intro j u X all
    rcases X.eq_empty_or_nonempty with h|⟨x,hx⟩; · simp [h]
    obtain ⟨z,hz,_,jz,uz⟩ := all x hx
    have n := non hz; rw [jz] at n; change ¬containedOver q _ (C.graph j _) at n; rw [uz] at n
    apply (trace_hits q ir _ (C.graph j u) (C.degree ..) n X ?_).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (totalDegree_finsetProd ..)))
    intro y hy; obtain ⟨w,hw,rfl,_,eq⟩ := all y hy; rw [←eq]; have hmem := (mem_filter.mp hw).1
    refine ⟨onQ _ hmem,C.definedAt _ (hs hmem) j,?_⟩; rw [C.read _ (hs hmem) j]; exact (mem_filter.mp hw).2.1
  have cover : S ⊆ openSites C S F.coarse F.fine ∪ request C q F S ∪ E ∪ V := by
    intro z hz; by_cases h₁ : base z; · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h₁⟩))
    by_cases h₂ : fine z
    · by_cases good : ∀ j, containedOver q F.fine.wall (C.atG j z)
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h₁,good⟩)))
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,h₂,not_forall.mp good⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,h₁,h₂⟩)))
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) small)) cut))

end
end Research104.VerticalCut
