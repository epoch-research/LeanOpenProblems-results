import Submission.Erdos713.NativeCompile
import Submission.Erdos713.HubPool

/-! Turn disjoint link configurations into the raw pools required by the grouped ear compiler. -/

namespace E713.PPath
open Pattern EarPool

private def asPool {X : Type*} {G : SimpleGraph X} {k : ℕ} {x y : X} (Q : LinkConfig G k x y) :
    Pool X k where
  toFun
    | (i, false) => Q.left i
    | (i, true) => Q.right i
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    cases a <;> cases b
    · exact congrArg (fun z ↦ (z,false)) (Q.injLeft h)
    · exact (Q.disj i j h).elim
    · exact (Q.disj j i h.symm).elim
    · exact congrArg (fun z ↦ (z,true)) (Q.injRight h)

private theorem asPool_mem {X : Type*} {G : SimpleGraph X} {k : ℕ} {x y : X}
    (Q : LinkConfig G k x y) (v : Fin k × Bool) : asPool Q v ∈ Q.supportList := by
  rcases v with ⟨i,s⟩
  cases s
  · exact (Q.mem_supportList_iff).mpr (.inl ⟨i,rfl⟩)
  · exact (Q.mem_supportList_iff).mpr (.inr ⟨i,rfl⟩)

/-- The grouped compiler in the `NativeData.Grouped` interface. -/
theorem grouped_book_compiler (F : Pattern) (k t q : ℕ) {W : Type*}
    (G : SimpleGraph W)
    :
    NativeData.Grouped F k t q G := by
  classical
  intro g Q T hCQ hQQ hQT hTT hq
  let C : Finset W := Finset.univ.image (fun c ↦ g c)
  let raw (b : Book F k) : Pool W (b.poolWidth (8*t/5+1) q) := match b with
    | .role u => asPool (Q u)
    | .tester e j s => asPool (T (e,j) s)
  have hTC : 2*(t+1)+1+C.card ≤ q := by
    have h0 : C.card ≤ Fintype.card (Core F k) :=
      (Finset.card_image_le (f := fun c : Core F k ↦ g c) (s := Finset.univ)).trans_eq Finset.card_univ
    exact (Nat.add_le_add_left h0 _).trans hq
  apply Pattern.fullCopy_of_role_picks (t := t) g C (fun c ↦ Finset.mem_image_of_mem _ (Finset.mem_univ c)) raw
  · intro b d x y hxy
    cases b with
    | role u =>
      cases d with
      | role v =>
        by_cases huv : u = v
        · subst v; rfl
        · exact (Finset.disjoint_left.mp (hQQ huv) (asPool_mem (Q u) x) (hxy ▸ asPool_mem (Q v) y)).elim
      | tester f l s =>
        exact (Finset.disjoint_left.mp (hQT u (f,l) s) (asPool_mem (Q u) x)
          (hxy ▸ asPool_mem (T (f,l) s) y)).elim
    | tester e j s =>
      cases d with
      | role v =>
        exact (Finset.disjoint_left.mp (hQT v (e,j) s) (asPool_mem (Q v) y)
          (hxy.symm ▸ asPool_mem (T (e,j) s) x)).elim
      | tester f l u =>
        by_cases hp : (e,j) = (f,l)
        · exact congrArg Sum.inr hp
        · exact (Finset.disjoint_left.mp (hTT (e,j) (f,l) hp s u) (asPool_mem (T (e,j) s) x)
            (hxy ▸ asPool_mem (T (f,l) u) y)).elim
  · intro u
    refine ⟨Function.Embedding.refl _, ?_⟩
    intro i s
    exact Finset.disjoint_left.mp (hCQ u) (asPool_mem (Q u) (i,s))
  · exact hTC
  · rintro b i
    cases b with
    | role u => exact (Q u).ax i
    | tester e j s => exact (T (e,j) s).ax i
  · rintro b i
    cases b with
    | role u => exact (Q u).edge i
    | tester e j s => exact (T (e,j) s).edge i
  · rintro b i
    cases b with
    | role u => exact ((Q u).ay i).symm
    | tester e j s => exact ((T (e,j) s).ay i).symm

end E713.PPath
