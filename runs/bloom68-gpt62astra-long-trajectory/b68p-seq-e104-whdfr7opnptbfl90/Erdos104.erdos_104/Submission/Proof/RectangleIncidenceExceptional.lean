import Submission.Proof.RectangleIncidenceSparse
import Submission.Proof.RectangleIncidenceCodegree

/-! # Boundedly many bad partners away from a grid-sparse column locus

Only existential sign charts are used. Test a large common intersection by
replicating **its witnesses**, then test large fibers of the resulting partner
relation the same way. No decomposition or dimension oracle is an input. -/
namespace Audit104.RectangleIncidence
set_option maxHeartbeats 800000
noncomputable section
open Set Finset PacketBlock
open scoped Classical
abbrev Pair := ℝ × ℝ
variable {k v : Type} [Field k] [Algebra k ℝ] [Fintype v] {S : ℝ → ℝ → ℝ → Prop}

def Edge (S : ℝ → ℝ → ℝ → Prop) (p q : Pair) := ∃ z, S p.1 q.1 z ∧ S p.2 q.2 z

def joint (S : ℝ → ℝ → ℝ → Prop) (q r : Pair) := Common S ![q.1,r.1] ![q.2,r.2]

theorem joint_iff {p q r} : p ∈ joint S q r ↔ Edge S p q ∧ Edge S p r := by
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · intro h j; fin_cases j; exact h.1; exact h.2

def partners (S : ℝ → ℝ → ℝ → Prop) (K : ℕ) (q : Pair) : Set Pair := {r | K < (joint S q r).encard}
def exceptional (S : ℝ → ℝ → ℝ → Prop) (K L : ℕ) : Set Pair := {q | L < (partners S K q).encard}

private abbrev atoms (A : Type) := (Copies × A) ⊕ (Copies ⊕ Fin 2)
private def commonChart (P : Presentation k v S) {d : ℕ} (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) :
    Chart (Copies × v) (atoms P.tests) (max d 1) :=
  let C := P.chart (fun p h ↦ (hd p h).trans (le_max_left ..))
  (C.copies _).meet <| (Chart.links (le_max_right ..) (fun a : Copies ↦ (a,P.X)) (fun a ↦ ((a.1,0),P.X))).meet
    (Chart.links (le_max_right ..) (fun j ↦ ((1,j),P.Z)) (fun j ↦ ((0,j),P.Z)))

private def four {α : Type} (x y u v : α) : Fin 4 → α := ![x,y,u,v]
private def clocks (P : Presentation k v S) := four (((0,0):Copies),P.Y) ((1,0),P.Y) ((0,1),P.Y) ((1,1),P.Y)

omit [Fintype v] in
private theorem commonChart_fiber (P : Presentation k v S) {d : ℕ} (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) (q r : Pair) :
    (commonChart P hd).fiber (clocks P) (four q.1 q.2 r.1 r.2) ((0,0),P.X) ((1,0),P.X) = joint S q r := by
  ext p; constructor
  · rintro ⟨w,⟨hw,hx,hz⟩,hy,ha,hb⟩ j
    let u := w ∘ Prod.mk ((0,j):Copies)
    let t := w ∘ Prod.mk ((1,j):Copies)
    refine ⟨u P.Z,(P.presents ..).mpr ⟨u,hw _,(hx (0,j)).trans ha,?_,rfl⟩,
      (P.presents ..).mpr ⟨t,hw _,(hx (1,j)).trans hb,?_,hz j⟩⟩
    · fin_cases j; exact hy 0; exact hy 2
    · fin_cases j; exact hy 1; exact hy 3
  · intro h; choose z hz using h
    choose u hu using fun j ↦ (P.presents ..).mp (hz j).1
    choose t ht using fun j ↦ (P.presents ..).mp (hz j).2
    let w (i : Copies × v) := (![u,t] i.1.1) i.1.2 i.2
    refine ⟨w,⟨?_,?_,fun j ↦ (ht j).2.2.2.trans (hu j).2.2.2.symm⟩,?_,(hu 0).2.1,(ht 0).2.1⟩
    · rintro ⟨i,j⟩; fin_cases i; exact (hu j).1; exact (ht j).1
    · rintro ⟨i,j⟩; fin_cases i; exact (hu j).2.1.trans (hu 0).2.1.symm; exact (ht j).2.1.trans (ht 0).2.1.symm
    · intro i; fin_cases i; exact (hu 0).2.2.1; exact (ht 0).2.2.1; exact (hu 1).2.2.1; exact (ht 1).2.2.1

private theorem split_many {V A : Type} {d} (C : Chart V A d) (hd : 1 ≤ d) (K) (f : Fin 4 → V) (a b : V) (q : Pair) :
    ((C.many hd K f a b).fiber ![(0,f 0),(0,f 1)] ![q.1,q.2] (0,f 2) (0,f 3)) =
      {r : Pair | K < (C.fiber f (four q.1 q.2 r.1 r.2) a b).encard} := by
  ext r; change _ ↔ (K:ℕ∞) < _; rw [← C.many_spec hd]
  constructor
  · rintro ⟨w,h,hq,hr,hs⟩; refine ⟨w,h,fun i ↦ ?_⟩; fin_cases i; exact hq 0; exact hq 1; exact hr; exact hs
  · rintro ⟨w,h,ht⟩; refine ⟨w,h,fun i ↦ ?_,ht 2,ht 3⟩; fin_cases i; exact ht 0; exact ht 1

def partnerPrice (v A d : ℕ) := let K := codegreePrice v A d
  Chart.slicePrice ((K+1)*(4*v)) (Chart.manyAtoms K (4*A+6) 4) 2 (max d 1)

def exceptionalPrice (v A d : ℕ) := let K := codegreePrice v A d; let L := partnerPrice v A d
  Chart.sparsePrice ((L+1)*((K+1)*(4*v))) (Chart.manyAtoms L (Chart.manyAtoms K (4*A+6) 4) 2) (max d 1)

/-- The actual columns with too many above-threshold partners meet **any**
`n` by `n` grid in at most `exceptionalPrice * n` points. There is no
genericity or distribution condition on the input grid. -/
theorem Presentation.exceptional_columns [Countable k] (P : Presentation k v S) (hp : FinitePairs S) (hr : RankFour k S)
    (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) {X Y : Finset ℝ} {n : ℕ} (hx : X.card ≤ n) (hy : Y.card ≤ n) :
    let V := Fintype.card v; let A := P.tests.card
    ((X ×ˢ Y).filter fun q ↦ q ∈ exceptional S (codegreePrice V A d) (partnerPrice V A d)).card ≤ exceptionalPrice V A d * n := by
  let V := Fintype.card v; let A := P.tests.card; let K := codegreePrice V A d; let L := partnerPrice V A d
  let C := commonChart P hd; let f := clocks P; let dd := le_max_right d 1
  let B := C.many dd K f ((0,0),P.X) ((1,0),P.X)
  let g : Fin 2 → Chart.Sample K × (Copies × v) := ![(0,f 0),(0,f 1)]
  let a : Chart.Sample K × (Copies × v) := (0,f 2); let b : Chart.Sample K × (Copies × v) := (0,f 3)
  let E := B.many dd L g a b
  have eq (q : Pair) : B.fiber g ![q.1,q.2] a b = partners S K q := by
    rw [show B.fiber g ![q.1,q.2] a b = _ from split_many C dd K f _ _ q]; ext r
    change K < (C.fiber f _ _ _).encard ↔ K < (joint S q r).encard; rw [commonChart_fiber]
  have exc (q : Pair) : (∃ w, E.ok w ∧ w (0,g 0) = q.1 ∧ w (0,g 1) = q.2) ↔ q ∈ exceptional S K L := by
    change _ ↔ L < (partners S K q).encard; rw [← eq,← B.many_spec dd]
    constructor
    · rintro ⟨w,h,h₀,h₁⟩; refine ⟨w,h,fun i ↦ ?_⟩; fin_cases i; exact h₀; exact h₁
    · rintro ⟨w,h,ht⟩; exact ⟨w,h,ht 0,ht 1⟩
  have cardC : Fintype.card (Copies × v) = 4*V := by simp [Copies,V]
  have atomsC : Fintype.card (atoms P.tests) = 4*A+6 := by simp [Copies,atoms,A]
  have cardB : Fintype.card (Chart.Sample K × (Copies × v)) = (K+1)*(4*V) := by
    rw [Fintype.card_prod,cardC,Fintype.card_fin]
  have atomsMany (N : ℕ) (U J : Type) [Fintype U] [Fintype J] : Fintype.card (Chart.ManyTest N U J) = Chart.manyAtoms N (Fintype.card U) (Fintype.card J) := by
    simp only [Chart.ManyTest,Chart.Sample,Chart.manyAtoms,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have atomsB : Fintype.card (Chart.ManyTest K (atoms P.tests) (Fin 4)) = Chart.manyAtoms K (4*A+6) 4 := by rw [atomsMany,atomsC,Fintype.card_fin]
  have no (q : Pair) (hi : AlgebraicIndependent k ![q.1,q.2]) : q ∉ exceptional S K L := by
    have cc := acl_countable (K := k) (M := ℝ) (Set.toFinite ({q.1,q.2} : Set ℝ)).countable
    have hc : (B.fiber g ![q.1,q.2] a b).Countable := by
      rw [eq]; exact (cc.prod cc).mono fun r h ↦ P.bad_partner_clocks hp hr d hd hi h
    have h := B.fiber_bound dd g ![q.1,q.2] a b hc
    rw [eq] at h; apply not_lt_of_ge (show (partners S K q).encard ≤ L from ?_)
    change (partners S K q).encard ≤ (Chart.slicePrice ((K+1)*(4*V)) (Chart.manyAtoms K (4*A+6) 4) 2 (max d 1) : ℕ)
    simpa only [cardB,atomsB,Fintype.card_fin] using h
  let T := (X ×ˢ Y).filter fun q ↦ q ∈ exceptional S K L
  have res := E.dependent_grid (k := k) dd (0,g 0) (0,g 1)
    (fun w h hi ↦ no (w (0,g 0),w (0,g 1)) hi ((exc _).mp ⟨w,h,rfl,rfl⟩)) hx hy T (filter_subset ..) (fun p h ↦ (exc p).mpr (mem_filter.mp h).2)
  change T.card ≤ Chart.sparsePrice ((L+1)*((K+1)*(4*V))) (Chart.manyAtoms L (Chart.manyAtoms K (4*A+6) 4) 2) (max d 1)*n
  rw [atomsMany,atomsB,Fintype.card_fin,Fintype.card_prod,cardB,Fintype.card_fin] at res; exact res

end
end Audit104.RectangleIncidence
