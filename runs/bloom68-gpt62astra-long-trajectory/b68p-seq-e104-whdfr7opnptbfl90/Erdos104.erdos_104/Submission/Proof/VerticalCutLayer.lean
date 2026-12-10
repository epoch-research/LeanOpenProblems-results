import Submission.Proof.VerticalCutComponents
import Submission.Proof.VerticalCutPay

/-! Building fine cells without choosing connected components. All coarse
catalogs contain ORDINARY pin positions, including when a sign word has
several components. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MvPolynomial HamPartition MesoPack
open scoped Classical

theorem curve_visits {k m : ℕ} {I : Type*} [Fintype I] (f : G) {D : ℕ} (hd : bounded f D)
    (q : Fin k → PP) (p : Fin m → P4) (F : PP) (nz : F≠0) (x : I → ℂ) (onF : ∀ i,eval (xy (x i)) F=0)
    (defined : ∀ i, f.den.eval (x i)≠0) (base : ∀ i, eval (xy (x i)) (wall q)≠0) (fine : ∀ i, eval (point (x i) (f.val (x i))) (wall p)≠0)
    (inj : Function.Injective (fun i ↦ (code q (xy (x i)),code p (point (x i) (f.val (x i)))))) :
    Fintype.card I ≤ 400*(F.totalDegree+1)*(PacketBlock.cost q+(2*D+1)*PacketBlock.cost p+F.totalDegree+1) := by
  choose N deg rule using fun j ↦ graph_pull f hd (p j)
  let cuts := Fin.append q N
  choose c cp eq using fun (j : Fin m) (i : I) ↦ rule j (x i) (defined i)
  have b := curve_words cuts F nz (fun i ↦ xy (x i)) onF (fun i ↦ (eval_wall_ne_zero ..).mpr fun j ↦ by
    induction j using Fin.addCases with
    | left j => simpa [cuts] using (eval_wall_ne_zero ..).mp (base i) j
    | right j => simpa [cuts,eq,(cp j i).ne'] using (eval_wall_ne_zero ..).mp (fine i) j) (fun i l h ↦ by
      apply inj; apply Prod.ext
      · funext j; simpa only [code,cuts,Fin.append_left] using congrFun h (Fin.castAdd m j)
      · funext j; apply decide_eq_decide.mpr; have := decide_eq_decide.mp (congrFun h (Fin.natAdd k j)); simpa only [cuts,Fin.append_right,eq,mul_pos_iff_of_pos_left (cp j i),mul_pos_iff_of_pos_left (cp j l)] using this)
  have cost : PacketBlock.cost cuts≤PacketBlock.cost q+(2*D+1)*PacketBlock.cost p := by
    simp only [cuts,PacketBlock.cost,Fin.sum_univ_add,Fin.append_left,Fin.append_right,mul_sum]; exact Nat.add_le_add_left (sum_le_sum fun j _ ↦ deg j) _
  exact b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right cost _) _))

variable {T : Table} {D : ℕ}
abbrev Chart.coord (C : Chart T D) (z : ℂ) := point (C.x z) (C.y z)
abbrev Chart.base (C : Chart T D) (p : ℂ) := xy (C.vertical p)

/-- Make one common set of lists for a given base cut; nothing about the
fine cut is an input. The option is an unused dummy for nonoccupied words. -/
def windows (B : Finset ℂ) (v : ℂ → XY) (q : Factors 2) := occupied B v q.f

def winAddr {B : Finset ℂ} {v : ℂ → XY} {q : Factors 2} (j : Bin q.len) : Option (windows B v q) := if h : j∈windows B v q then some ⟨j,h⟩ else none

def winPool (B : Finset ℂ) (v : ℂ → XY) (q : Factors 2) : Option (windows B v q) → Finset ℂ
  | none => ∅
  | some j => leafPool B v q.f j.val

theorem in_pool {B : Finset ℂ} {v : ℂ → XY} {q : Factors 2} {p : ℂ} (hb : p∈B) (nw : eval (v p) q.wall≠0) :
    p∈winPool B v q (winAddr (code q.f (v p))) := by
  have e : p ∈ leafPool B v q.f (code q.f (v p)) := mem_filter.mpr ⟨hb,(mem_leaf_iff ..).mpr ⟨nw,rfl⟩⟩
  have h : code q.f (v p)∈windows B v q := mem_filter.mpr ⟨mem_univ _,p,e⟩; simpa [winAddr,h,winPool] using e

theorem windows_on (B : Finset ℂ) (v : ℂ → XY) (q : Factors 2) {f : PP} (nf : f≠0) (onF : ∀ u∈B,eval (v u) f=0) :
    (windows B v q).card≤400*(f.totalDegree+1)*(q.degree+f.totalDegree+1) := by
  choose x hx using fun i : windows B v q ↦ (mem_filter.mp i.property).2
  simpa using curve_words q.f f nf (fun i ↦ v (x i)) (fun i ↦ onF _ (mem_filter.mp (hx i)).1)
    (fun i ↦ ((mem_leaf_iff ..).mp (mem_filter.mp (hx i)).2).1) (fun i j e ↦ Subtype.ext ((((mem_leaf_iff ..).mp (mem_filter.mp (hx i)).2).2.symm.trans e).trans ((mem_leaf_iff ..).mp (mem_filter.mp (hx j)).2).2))

def openSites (C : Chart T D) (S : Finset ℂ) (q : Factors 2) (p : Factors 4) := S.filter (fun z ↦ eval (xy (C.x z)) q.wall≠0 ∧ eval (C.coord z) p.wall≠0)

/-- Both the ambient open and the relative open case use this construction. -/
theorem open_paid (C : Chart T D) {S B : Finset ℂ} (hs : S⊆T.sites) (vB : ∀ z∈S,T.w z 2∈B) (q : Factors 2) (p : Factors 4)
    {t A V : ℕ} (tp : 0<t) (width : ∀ j,(leafPool B C.base q.f j).card≤t) (cap : ∀ j,(leafPool S C.coord p.f j).card≤A*t^2)
    (loc : ∀ (j : Fin 2) (u : ℂ) (U : Finset (Bin q.len × Bin p.len)) (x : U → ℂ),
      (∀ i, ∃ z ∈ openSites C S q p, C.x z=x i ∧ T.w z j.castSucc=u ∧ (code q.f (xy (x i)),code p.f (C.coord z))=i.val) → U.card≤V) :
    Paid t A (openSites C S q p).card (2*T.pins.card*V) ((windows B C.base q).card+1) := by
  let part (h : ℂ) := (code q.f (xy (C.x h)),code p.f (C.coord h))
  have h := pay_codes T tp (openSites C S q p) ((filter_subset ..).trans hs) part (fun l ↦ winAddr l.1) (winPool B C.base q) (fun z hz ↦ in_pool (vB z (mem_filter.mp hz).1) (mem_filter.mp hz).2.1)
    (fun j ↦ by cases j with | none => exact Nat.zero_le _ | some j => exact width _)
    (fun j ↦ (card_le_card (show codePart (openSites C S q p) part j ⊆ leafPool S C.coord p.f j.2 from fun z hz ↦ by
      obtain ⟨hm,eq⟩ := in_part hz; obtain ⟨mm,_,n⟩ := mem_filter.mp hm; exact mem_filter.mpr ⟨mm,(mem_leaf_iff ..).mpr ⟨n,congrArg Prod.snd eq⟩⟩)).trans (cap _))
    (fun j u U rep h ↦ loc j u U (C.x ∘ rep) (fun i ↦ ⟨rep i,(h i).1,rfl,(h i).2⟩))
  simpa only [Fintype.card_option,Fintype.card_coe] using h

/-- Instantiates the local visit hypothesis with graph restrictions in the
ordinary base plane. The more economical version when all witnesses are on
one component uses the *mixed* sign estimate. -/
theorem open_price (C : Chart T D) {S B : Finset ℂ} (hs : S⊆T.sites) (vB : ∀ z∈S,T.w z 2∈B) (q : Factors 2) (p : Factors 4)
    {t A : ℕ} (tp : 0<t) (width : ∀ j,(leafPool B C.base q.f j).card≤t) (cap : ∀ j,(leafPool S C.coord p.f j).card≤A*t^2)
    (eqn : Option {f : PP // f ≠ 0}) (onF : ∀ f, eqn=some f → ∀ z∈S,eval (xy (C.x z)) f.val=0) :
    Paid t A (openSites C S q p).card (2*T.pins.card*(match eqn with
      | none => (2*(q.degree+(2*D+1)*p.degree+4)+1)^2
      | some f => 400*(f.val.totalDegree+1)*(q.degree+(2*D+1)*p.degree+f.val.totalDegree+1))) ((windows B C.base q).card+1) := by
  apply open_paid C hs vB q p tp width cap; intro j u U x occ
  choose z hz ex eu key using occ
  have mem (i) := hs (mem_filter.mp (hz i)).1
  have den (i) : (C.graph j u).den.eval (x i)≠0 := by rw [←eu i,←ex i]; exact C.definedAt _ (mem i) j
  have read (i) : point (x i) ((C.graph j u).val (x i))=C.coord (z i) := by rw [←ex i,←eu i,C.read _ (mem i) j]
  have off (i) : eval (xy (x i)) q.wall≠0 := ex i ▸ (mem_filter.mp (hz i)).2.1
  have fine (i) : eval (point (x i) ((C.graph j u).val (x i))) p.wall≠0 := read i ▸ (mem_filter.mp (hz i)).2.2
  have inj : Function.Injective (fun i ↦ (code q.f (xy (x i)),code p.f (point (x i) ((C.graph j u).val (x i))))) := by
    intro a b he; apply Subtype.ext; rw [←key a,←key b]; simpa only [read] using he
  cases eqn with
  | none => exact (Fintype.card_coe U) ▸ graph_visits _ (C.degree j u) q.f p.f x den off fine inj
  | some f => exact (Fintype.card_coe U) ▸ curve_visits _ (C.degree j u) q.f p.f _ f.property x (fun i ↦ ex i ▸ onF f rfl _ (mem_filter.mp (hz i)).1) den off fine inj

end
end Research104.VerticalCut
