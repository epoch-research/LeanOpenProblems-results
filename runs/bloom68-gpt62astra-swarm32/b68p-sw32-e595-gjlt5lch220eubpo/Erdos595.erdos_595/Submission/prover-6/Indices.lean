import Submission.ER
/-! # An arc index with repeated clones of every arc -/
namespace Erdos595.Construction
open Function Set
universe u
/-- The linearly ordered set of arcs has no proper `Set ℕ`-coloring on adjacent arcs.
The clone order supplies many clones of each arc with a common label. -/
theorem indices : ∃ (A I Z : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A)
    (_ : LinearOrder Z) (_ : WellFoundedLT Z) (src dst : A → I),
    (∀ a, src a ≠ dst a) ∧
    (∀ d : A → Set ℕ, ∃ a b, a < b ∧ dst a = src b ∧ d a = d b) ∧
    (∀ d : Z → Set ℕ, ∃ (S : Set ℕ) (e : ULift.{u} (Set ℕ) ↪ Z), ∀ t, d (e t) = S) := by
  classical
  let C := ULift.{u} (Set ℕ)
  let B := ULift.{u} (Fin 3)
  obtain ⟨I,oI,wI,hI⟩ := Partition.erdosRado B C 2
  letI := oI
  letI := wI
  let A := {p : I ×ₗ I // (ofLex p).1 < (ofLex p).2}
  let src (a : A) := (ofLex a.val).1
  let dst (a : A) := (ofLex a.val).2
  obtain ⟨lC,wC⟩ := exists_wellFoundedLT C
  obtain ⟨Z,oZ,wZ,hZ⟩ := @Partition.erdosRado C C lC wC 1
  refine ⟨A,I,Z,inferInstance,inferInstance,oZ,wZ,src,dst,fun a ↦ a.2.ne,?_,?_⟩
  · intro d
    let mk (x y : I) (h : x<y) : A := ⟨toLex (x,y),h⟩
    let c (v : Fin 2 → I) : C := if h : v 0 < v 1 then ⟨d (mk (v 0) (v 1) h)⟩ else ⟨∅⟩
    obtain ⟨e,m,he⟩ := hI c
    have col (x y : B) (hxy : x < y) : d (mk (e x) (e y) (e.strictMono hxy)) = m.down := by
      have h := he ![x,y] (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      simpa [c, e.strictMono hxy] using congrArg ULift.down h
    let t (n:Fin 3) : B := ⟨n⟩
    have x : t 0 < t 1 := by decide
    have y : t 1 < t 2 := by decide
    exact ⟨mk (e (t 0)) (e (t 1)) (e.strictMono x), mk (e (t 1)) (e (t 2)) (e.strictMono y),Prod.Lex.lt_iff.mpr (Or.inl (e.strictMono x)),rfl,(col _ _ x).trans (col _ _ y).symm⟩
  · intro d
    obtain ⟨e,m,he⟩ := hZ (fun v ↦ (ULift.up (d (v 0)) : C))
    exact ⟨m.down,e.toEmbedding,fun t ↦ congrArg ULift.down (he (fun _ ↦ t) (by intro i j hij; omega))⟩
end Erdos595.Construction
