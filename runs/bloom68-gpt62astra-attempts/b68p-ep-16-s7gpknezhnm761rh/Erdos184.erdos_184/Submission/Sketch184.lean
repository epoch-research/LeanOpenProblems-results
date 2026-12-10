import Submission.SketchPath184

/-! # Projecting ready ribbons to a sketch

Use a simple path in each ribbon's own graph of mentions. Counting positions
in the dependent sum of the resulting routes counts each ribbon *index*,
just as the filtered list in `Ready.load` does. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
universe u

namespace Sketching

private theorem card_get_filter {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin l.length => p (l.get i)).card = (l.filter fun a => p a).length := by
  rw [← List.toFinset_finRange, (List.nodup_finRange _).card_eq_countP, ← List.countP_eq_length_filter]
  exact (List.countP_map (f := l.get) (p := fun x => decide (p x))).symm.trans
    (congrArg _ (List.map_get_finRange l))

private theorem positions_card {V : Type u} {n : ℕ} (rs : Fin n → List (Hop V))
    (q : Hop V → Prop) [DecidablePred q] :
    (Finset.univ.filter fun j : Positions rs => q (hopAt rs j)).card =
      ∑ i, (Finset.univ.filter fun j : Fin (rs i).length => q ((rs i).get j)).card := by
  rw [← Finset.univ_sigma_univ, Finset.filter_sigma, Finset.card_sigma]; rfl

end Sketching

open Sketching in
/-- Every ready family admits a sketch of short routes respecting the class
loads and ordinary-node incident budgets. -/
theorem sketch_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Ready F),
      Nonempty (Sketch D) := by
  classical
  refine ⟨2, ?_⟩
  intro V _ t ht J B P F D
  have path (i : Fin D.rs.length) := exists_traced (D.conn _ (D.rs.get_mem i))
  choose routes rt using path
  have known (i : Fin D.rs.length) : D.mentions (D.rs.get i) ⊆ J.keys B.H :=
    D.known _ (D.rs.get_mem i)
  refine ⟨{
    routes := routes
    chain := fun i => (rt i).chain
    known := fun j => known j.1 ((rt j.1).mem _ ((routes j.1).get_mem j.2))
    localOnly := ?_
    short := ?_
    demand := ?_
    incidents := ?_ }⟩
  · intro i hi
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro h hh
    have hm := (rt i).mem h hh
    rw [D.localOnly _ (D.rs.get_mem i) hi] at hm
    exact Finset.notMem_empty _ hm
  · intro i
    have len := (rt i).length_le J.cl fun k hk => (Finset.mem_product.mp (known i hk)).1
    exact len.trans ((Nat.mul_le_mul_left 2 J.few).trans (Router.scale_le (by omega) ht (by decide)))
  · intro k hk
    apply le_trans _ (D.load k hk)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Nat.cast_le.mpr
    rw [positions_card routes (fun h => h.key = k)]
    calc
      _ ≤ ∑ i : Fin D.rs.length, if k ∈ D.mentions (D.rs.get i) then 1 else 0 :=
        Finset.sum_le_sum fun i _ => (rt i).key_bound k
      _ = (Finset.univ.filter fun i : Fin D.rs.length => k ∈ D.mentions (D.rs.get i)).card :=
        Finset.sum_boole ..
      _ = _ := card_get_filter D.rs (fun p => k ∈ D.mentions p)
  · intro c _
    rw [positions_card routes (fun h => h.key.1 = c ∨ h.key.2 = .inl c)]
    calc
      _ ≤ ∑ _i : Fin D.rs.length, 2 := Finset.sum_le_sum fun i _ => (rt i).incidents c
      _ = 2*D.rs.length := by simp [Nat.mul_comm]
      _ ≤ 200*J.U.card := by have := D.npath; omega

end EG184
