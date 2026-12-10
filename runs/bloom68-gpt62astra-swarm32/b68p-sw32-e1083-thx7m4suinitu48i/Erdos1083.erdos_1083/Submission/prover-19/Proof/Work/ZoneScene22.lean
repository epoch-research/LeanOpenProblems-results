import Submission.Proof.Work3.NegInstance3
import Submission.Proof.Work.ZoneNative22
import Submission.Proof.Work.F311Grade20
import Submission.Proof.Work.PolarFamily32
import Submission.Proof.Work.CanonicalBill

/-! .                                                                      

                                                                                        
                                                                                     
                                                                                         
                                                                                       
                                                                 
-/

noncomputable section
namespace Erdos1083.ZoneScene22
open PolarForest32 PolarClaims5 NegInstance3 ZoneNative22 NonmixedClaim22 ZoneChart WittChart20 MixedRank22
open RealRank MvPolynomial QuadraticMap

abbrev Fam (a b : ℕ) : Family a b := termFamily RealCanon .neg a b 0 0
abbrev Input (a b : ℕ) := TermInput RealCanon .neg a b 0 0

variable {a b : ℕ} (i : Input a b) (ha : 2 ≤ a) (hab : a ≤ b)
    {G : QuadricCore.Good (associated i.A.Q)} (x : Space (Dual i.A.V) → i.A.V) (y : Space i.A.V → i.A.V)
    (hg : NegGradeOne i.A.Q G (fun U : i.X => x U.val) (fun S : i.Y => y S.val)) (c : Chart G (a+b-1))

/-- .                                                           -/
theorem symm : LinearMap.BilinForm.IsSymm (associated i.A.Q) := ⟨associated_isSymm ℝ _⟩

/-- .                                                                          
                                                                                -/
def nativeTerm : Native (Fam a b) i ((a+b-1)+1) (a+b-1) where
  x u := c.gradeRead (symm i) (x u)
  y v := c.read (symm i) (y v)
  px v := gradePull c (associated i.A.Q (y v))
  py u := c.pull (associated i.A.Q (x u))
  dx _ _ := (gradePull_degree ..).trans one_le_two
  dy _ _ := c.degree_pull _
  xexact u hu v hv := by
    have ep := (eval_original c (symm i) (hg.red_grade ⟨u,hu⟩) (hg.blue_grade ⟨v,hv⟩) (hg.blue_null ⟨v,hv⟩)).1
    rw [ep, ← hg.annihilates_iff ⟨u,hu⟩ ⟨v,hv⟩, mem_flags]
    exact ⟨fun h => ⟨hu,hv,h⟩, fun h => h.2.2⟩
  yexact u hu v hv := by
    have ep := (eval_original c (symm i) (hg.red_grade ⟨u,hu⟩) (hg.blue_grade ⟨v,hv⟩) (hg.blue_null ⟨v,hv⟩)).2
    rw [ep, ← hg.annihilates_iff ⟨u,hu⟩ ⟨v,hv⟩, mem_flags]
    exact ⟨fun h => ⟨hu,hv,h⟩, fun h => h.2.2⟩
  rectangle T hT cross := CanonicalBill.term_rectangle (B := associated i.A.Q) (P := a) (Q := b) (e := 0) (f := 0)
    (by omega) (by omega) i.R_one (symm i) i.hdim i.hX i.hY T (hT.trans ((Fam a b).flags_sub i))
    (fun z hz z' hz' => (mem_flags.mp (cross z hz z' hz')).2.2)

/-- .                                                                 -/
theorem fmt_all {σ : Type*} (d : ℕ) : Fmt (Set.univ : Set (σ → ℝ)) d :=
  ⟨∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩

theorem slots_dim (n : ℕ) (N : Set (Pt n)) : dim N ≤ n :=
  Finset.sup_le fun J _ => J.card_le_univ.trans_eq (Fintype.card_fin _)

/-- .                                                                          
                                                                              -/
def atlasTerm (d : ℕ) (D : Frame i.A.Q a b) (K : ChartKey a) : Atlas (Fam a b) i ((a+b-1)+1) (a+b-1) d where
  native := nativeTerm i ha hab x y hg c
  κ := K
  rx := redReadout c D (symm i)
  ry := blueReadout c D (symm i)
  degX j := (red_degree c D (symm i) j).trans one_le_two
  degY j := blue_degree c D (symm i) j
  X := Set.univ
  Y := Set.univ
  fmtX := fmt_all d
  fmtY := fmt_all d
  normX := red_normal c D (symm i) _
  normY := blue_normal c D (symm i) _
  dimX := (slots_dim _ _).trans (by omega)
  dimY := slots_dim _ _

/-- .                                                                          
                                                                                  
                                                                 -/
def witnessTerm {N} (T : Finset ((Fam a b).Pair i)) (hT : T ⊆ (Fam a b).flags i)
    (P : Routing N i.A.Q ha hab T (fun z => x z.1) (fun z => y z.2)) (key : N × ChartKey a) (d : ℕ) :
    Witness (F := Fam a b) ha hab i ((a+b-1)+1) (a+b-1) d (P.piece key) := by
  have ends (t : (Fam a b).Pair i) (ht : t ∈ P.piece key) := mem_flags.mp (hT (P.mem_piece.mp ht).choose)
  refine ⟨atlasTerm i ha hab x y hg c d (P.D key.1) key.2, Set.univ,fmt_all d,P.w,?_,?_⟩
  · intro z hz
    exact (both (hs := symm i) P c hz (hg.red_grade ⟨z.1,(ends z hz).1⟩) (hg.blue_grade ⟨z.2,(ends z hz).2.1⟩)
      (hg.blue_null ⟨z.2,(ends z hz).2.1⟩) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).1
  · intro z hz
    exact (both (hs := symm i) P c hz (hg.red_grade ⟨z.1,(ends z hz).1⟩) (hg.blue_grade ⟨z.2,(ends z hz).2.1⟩)
      (hg.blue_null ⟨z.2,(ends z hz).2.1⟩) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).2

include hg c in
/-- .                                                                          
                                                                                          -/
theorem sceneTerm {N} (T : Finset ((Fam a b).Pair i)) (hT : T ⊆ (Fam a b).flags i)
    (P : Routing N i.A.Q ha hab T (fun z => x z.1) (fun z => y z.2)) (key : N × ChartKey a) (d : ℕ) :
    SceneMask (Fam a b) ha hab ((a+b-1)+1) (a+b-1) (2^(a+b-1)) d i (P.piece key) := by
  refine ⟨witnessTerm i ha hab x y hg c T hT P key d,?_⟩
  simpa only [Fintype.card_fin] using depth_bound (witnessTerm i ha hab x y hg c T hT P key d).W

end Erdos1083.ZoneScene22
