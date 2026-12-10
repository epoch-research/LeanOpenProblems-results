import Submission.HubBasic

/-! Greedy lower bounds for injective ordered paths in the common `Seq` interface. -/

namespace Hub
open Finset
variable {V : Type} [Fintype V] (G : SimpleGraph V)

@[simp] theorem mem_simplePaths {n : ℕ} {p : Seq V n} :
    p ∈ simplePaths G n ↔ Function.Injective p ∧ IsWalk G p := by
  classical simp [simplePaths]

theorem valid_simplePaths : Valid (simplePaths G) G := fun _ _ => (mem_simplePaths G).mp

theorem hered_simplePaths : Hered (simplePaths G) := by
  intro n p hp o j h
  obtain ⟨hi,hw⟩ := (mem_simplePaths G).mp hp
  refine (mem_simplePaths G).mpr ⟨?_,?_⟩
  · intro a b hab
    have eq := congrArg Fin.val (hi hab)
    change o+a.val = o+b.val at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  · intro i
    exact hw ⟨o+i.val, by omega⟩

variable [DecidableRel G.Adj] {d : ℕ}

/-- Each simple `n`-edge path has at least `d - (n+1)` extensions on the
left. The new first vertex is a neighbor outside the image of the old path. -/
theorem card_simplePaths_step_ge (hd : ∀ x, d ≤ G.degree x) (n : ℕ) :
    (simplePaths G n).card * (d - (n+1)) ≤ (simplePaths G (n+1)).card := by
  classical
  let ext (p : Seq V n) := (simplePaths G (n+1)).filter fun q => Fin.tail q = p
  have extend (p : Seq V n) (hp : p ∈ simplePaths G n) : d - (n+1) ≤ (ext p).card := by
    obtain ⟨hi,hw⟩ := (mem_simplePaths G).mp hp
    let used := univ.image p
    let fresh := G.neighborFinset (p 0) \ used
    have hu : used.card ≤ n+1 := (card_image_le ..).trans (by simp)
    have hf : d - (n+1) ≤ fresh.card := calc
      _ ≤ (G.neighborFinset (p 0)).card - used.card :=
        tsub_le_tsub (by simpa using hd (p 0)) hu
      _ ≤ _ := le_card_sdiff ..
    refine hf.trans (card_le_card_of_injOn (fun x => Fin.cons (α := fun _ : Fin (n+2) => V) x p) ?_
      (Fin.cons_left_injective (α := fun _ : Fin (n+2) => V) p).injOn)
    intro x hx
    obtain ⟨hadj,hfresh⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨(mem_simplePaths G).mpr ⟨?_,?_⟩,Fin.tail_cons ..⟩
    · apply Fin.cons_injective_of_injective _ hi
      rintro ⟨a,rfl⟩
      exact hfresh (mem_image_of_mem p (mem_univ a))
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · simpa using ((G.mem_neighborFinset _ _).mp hadj).symm
      · exact (by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hw a)
  calc
    _ = ∑ _p ∈ simplePaths G n, (d - (n+1)) := by simp
    _ ≤ ∑ p ∈ simplePaths G n, (ext p).card := sum_le_sum extend
    _ = _ := (card_eq_sum_card_fiberwise (f := fun q : Seq V (n+1) => Fin.tail q)
      (fun q hq => (mem_simplePaths G).mpr
        ⟨((mem_simplePaths G).mp hq).1.comp (Fin.succ_injective _),
          fun i => ((mem_simplePaths G).mp hq).2 i.succ⟩)).symm

/-- At minimum degree `d`, greedy extension gives at least `nVertices *
(d - j)^j` simple ordered paths of `j` edges. No positivity assumptions. -/
theorem card_simplePaths_ge (hd : ∀ x, d ≤ G.degree x) (j : ℕ) :
    Fintype.card V * (d-j)^j ≤ (simplePaths G j).card := by
  classical
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [← card_univ]
    apply card_le_card_of_injOn (fun x (_ : Fin 1) => x)
    · intro x _
      exact (mem_simplePaths G).mpr ⟨fun a b _ => Fin.ext (by omega),fun i => Fin.elim0 i⟩
    · intro x _ y _ he
      exact congrFun he 0
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    apply (Nat.mul_le_mul_right _ (le_trans _ ih)).trans (card_simplePaths_step_ge G hd n)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Hub
