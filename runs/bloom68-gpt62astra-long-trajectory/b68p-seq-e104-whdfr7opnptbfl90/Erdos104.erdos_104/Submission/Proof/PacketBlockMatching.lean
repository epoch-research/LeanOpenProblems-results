import Submission.Proof.PacketBlockVelocity

/-! # Physical pair codegree and the seven matching inside a heavy key -/
namespace PacketBlock.Seven
noncomputable section
open Audit104.VelocityReflect Audit104 Finset
open scoped Classical
abbrev Tuple := Fin 7 → ℂ
abbrev Edge := Tuple × Tuple

/-- A numeric seven-packet input on one physical table. Edges are literally a
set of ordered tuple pairs. Witnesses are globally different sites of that
same table, and every slot is its actual nomination, with a common pivot.
Thus the graph has at most `pins.card` physical values per slot and decoration.
No bound on single marks or on a partition is part of this input. -/
def PacketCap (M : Table) (N : ℕ) := ∀ (E : Finset Edge), (E.image Prod.fst).card ≤ M.pins.card →
    (E.image Prod.snd).card ≤ M.pins.card → ∀ h : E → Fin 7 → ℂ,
    Function.Injective (fun t : E × Fin 7 => h t.1 t.2) →
    (∀ e : E, Function.Injective e.val.1 ∧ Function.Injective e.val.2) →
    (∀ e i, h e i ∈ M.sites ∧ M.left (h e i)=e.val.1 i ∧ M.right (h e i)=e.val.2 i ∧
      M.pivot (h e i)=M.pivot (h e 0)) → E.card ≤ N

theorem two_sites (S : Finset ℂ) (a b : ℂ) (hh : ∀ z ∈ S, a ≠ b ∧ ‖a-z‖=1 ∧ ‖b-z‖=1) : S.card ≤ 2 :=
  (card_le_card (fun z hz => PairRoots.mem_choices_of_unit (hh z hz).1 (hh z hz).2.1 (hh z hz).2.2)).trans (PairRoots.card_choices_le a b)

/-- Local color in a block, with no assumption about labels outside the pool. -/
theorem local_numbers {α β : Type*} (P : Finset α) (l : α → β) {L : ℕ} (hL : 0 < L)
    (cap : ∀ j, (P.filter (fun p => l p=j)).card ≤ L) : ∃ r : α → Fin L,
      ∀ p ∈ P, ∀ q ∈ P, l p=l q → r p=r q → p=q := by
  let B (j : β) := P.filter (fun p => l p=j)
  let e (j : β) := Fintype.equivFin (B j)
  let num (j : β) (p : α) : Fin L := if hp : p ∈ B j then ⟨(e j ⟨p,hp⟩).val,
    (e j ⟨p,hp⟩).isLt.trans_le (by simpa only [Fintype.card_coe] using cap j)⟩ else ⟨0,hL⟩
  refine ⟨fun p => num (l p) p,?_⟩
  intro p hp q hq hl hh; change num (l p) p = num (l q) q at hh; rw [hl] at hh
  have h1 : p ∈ B (l q) := mem_filter.mpr ⟨hp,hl⟩
  have h2 : q ∈ B (l q) := mem_filter.mpr ⟨hq,rfl⟩
  exact congrArg Subtype.val ((e _).injective (Fin.ext (by simpa only [num,dif_pos h1,dif_pos h2] using congrArg Fin.val hh)))

theorem greedy {α X Y : Type*} (x : α → X) (y : α → Y) (k : ℕ) (S : Finset α)
    (hx : ∀ p, (S.filter (fun a => x a=p)).card ≤ 2) (hy : ∀ q, (S.filter (fun a => y a=q)).card ≤ 2)
    (hn : 4*k ≤ S.card) : ∃ h : Fin k → α, (∀ i, h i ∈ S) ∧ Function.Injective (x ∘ h) ∧ Function.Injective (y ∘ h) := by
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
    let A := S.filter fun i => x i=x a; let B := S.filter fun i => y i=y a
    let T := S \ (A ∪ B)
    have cap : (A ∪ B).card ≤ 4 := (card_union_le ..).trans (Nat.add_le_add (hx _) (hy _))
    have ht : 4*k ≤ T.card := by have h := card_le_card_sdiff_add_card (s := S) (t := A ∪ B); dsimp [T]; omega
    obtain ⟨g,hg,gx,gy⟩ := ih T (fun p => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hx p))
      (fun q => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hy q)) ht
    have n (i : Fin k) := mem_sdiff.mp (hg i)
    have neq (i : Fin k) : x (g i) ≠ x a ∧ y (g i) ≠ y a := by simpa [A,B,(n i).1] using (n i).2
    refine ⟨Fin.cons a g,Fin.forall_fin_succ.mpr ⟨ha,fun i => (n i).1⟩,?_,?_⟩
    · rw [Fin.comp_cons]; exact Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => (neq i).1 hi,gx⟩
    · rw [Fin.comp_cons]; exact Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => (neq i).2 hi,gy⟩

end
end PacketBlock.Seven
