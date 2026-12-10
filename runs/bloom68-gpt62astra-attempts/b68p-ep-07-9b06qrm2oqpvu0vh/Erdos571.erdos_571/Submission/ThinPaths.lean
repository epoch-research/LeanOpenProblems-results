import Submission.PathCount
import Submission.Routes

namespace Apex571.Thinning
open Finset SimpleGraph PathCount
open scoped Classical

variable {W : Type} {m : ℕ}

/-- Use one conflict relation for repeated branch pairs and intersecting interiors.
In particular, a path conflicts with itself even when its connection has no interior. -/
def Clash (p q : Chain W (m+3)) : Prop :=
  (firstB p = firstB q ∧ lastB p = lastB q) ∨ ∃ i j, via p i = via q j

theorem clash_self (p : Chain W (m+3)) : Clash p p := Or.inl ⟨rfl, rfl⟩

theorem clash_symm {p q : Chain W (m+3)} : Clash p q → Clash q p := by
  rintro (⟨hx, hy⟩ | ⟨i, j, hij⟩)
  · exact Or.inl ⟨hx.symm, hy.symm⟩
  · exact Or.inr ⟨j, i, hij.symm⟩

variable [Fintype W] {G : SimpleGraph W} {L : ℕ → ℕ} {s t : W}
variable {S : Finset (Chain W (m+3))}

/-- For fixed apices the middle segment determines the full path. -/
private theorem branch_count (hS : S ⊆ endFiber G (m+3) (m+1) L s t) (x y : W) :
    (S.filter (fun p => firstB p = x ∧ lastB p = y)).card ≤
      (endFiber G (m+1) (m+1) L x y).card := by
  classical
  apply card_le_card_of_injOn connection
  · intro p hp
    obtain ⟨hpS, hx, hy⟩ := mem_filter.mp hp
    exact mem_endFiber.mpr ⟨seg_good_mem (mem_endFiber.mp (hS hpS)).1 1 (m+1) (by omega), hx, hy⟩
  · intro p hp q hq he
    obtain ⟨_, hps, hpt⟩ := mem_endFiber.mp (hS (mem_filter.mp hp).1)
    obtain ⟨_, hqs, hqt⟩ := mem_endFiber.mp (hS (mem_filter.mp hq).1)
    funext i
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0]; exact hps.trans hqs.symm
    by_cases hl : i.val = m+3
    · rw [show i = Fin.last (m+3) from Fin.ext hl]; exact hpt.trans hqt.symm
    exact eqAt_seg 1 (m+1) (ho := by omega) he i (by omega) (by omega)

/-- Cutting at a fixed interior hit gives two good paths with all endpoints prescribed.
The cut is at least two edges from either apex, so both pieces have length at most m+1. -/
private theorem via_count (hS : S ⊆ endFiber G (m+3) (m+1) L s t) {F : ℕ}
    (bound : ∀ j, 1 ≤ j → j ≤ m+1 → ∀ x y, (endFiber G j (m+1) L x y).card ≤ F)
    (i : Fin m) (z : W) : (S.filter (fun p => via p i = z)).card ≤ F * F := by
  classical
  let d : Fin ((m+3)+1) := ⟨1 + (i.val+1), by omega⟩
  have hd : d.val = 1 + (i.val+1) := rfl
  let X := endFiber G d.val (m+1) L s z
  let Y := endFiber G (m+3-d.val) (m+1) L z t
  calc
    _ ≤ (X ×ˢ Y).card := by
      apply card_le_card_of_injOn (fun p : Chain W (m+3) => (leftPart p d, rightPart p d))
      · intro p hp
        obtain ⟨hpS, hz⟩ := mem_filter.mp hp
        change p d = z at hz
        obtain ⟨hg, hs, ht⟩ := mem_endFiber.mp (hS hpS)
        exact mem_product.mpr
          ⟨mem_endFiber.mpr ⟨seg_good_mem hg 0 d.val (by omega), (leftPart_zero p d).trans hs,
              (leftPart_last p d).trans hz⟩,
           mem_endFiber.mpr ⟨seg_good_mem hg d.val (m+3-d.val) (by omega), (rightPart_zero p d).trans hz,
              (rightPart_last p d).trans ht⟩⟩
      · intro p _ q _ he
        funext b
        by_cases h : b.val ≤ d.val
        · exact eqAt_seg 0 d.val (ho := by omega) (congrArg Prod.fst he) b (by omega) (by omega)
        · exact eqAt_seg d.val (m+3-d.val) (ho := by omega) (congrArg Prod.snd he) b (by omega) (by omega)
    _ = X.card * Y.card := card_product ..
    _ ≤ F * F := Nat.mul_le_mul (bound _ (by omega) (by omega) s z)
      (bound _ (by omega) (by omega) z t)

/-- A closed neighborhood is covered by one fixed branch-pair fiber and m²
fixed-position hit fibers. The estimate holds in every subfamily of the full fiber. -/
theorem clash_count (hS : S ⊆ endFiber G (m+3) (m+1) L s t) {F : ℕ}
    (bound : ∀ j, 1 ≤ j → j ≤ m+1 → ∀ x y, (endFiber G j (m+1) L x y).card ≤ F)
    (p : Chain W (m+3)) : (S.filter (Clash p)).card ≤ F + (m*m)*(F*F) := by
  classical
  let B := S.filter (fun q => firstB q = firstB p ∧ lastB q = lastB p)
  let I : Finset (Fin m × Fin m) := univ
  let H (ij : Fin m × Fin m) := S.filter (fun q => via q ij.2 = via p ij.1)
  have hc : S.filter (Clash p) ⊆ B ∪ I.biUnion H := by
    intro q hq
    obtain ⟨hqS, hcl⟩ := mem_filter.mp hq
    rcases hcl with ⟨hx, hy⟩ | ⟨i, j, h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hqS, hx.symm, hy.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨(i,j), mem_univ _, mem_filter.mpr ⟨hqS, h.symm⟩⟩)
  have hb : B.card ≤ F := (branch_count hS _ _).trans (bound (m+1) (by omega) le_rfl _ _)
  have hh : (I.biUnion H).card ≤ (m*m)*(F*F) := calc
    _ ≤ ∑ ij ∈ I, (H ij).card := card_biUnion_le
    _ ≤ ∑ _ij ∈ I, F*F := sum_le_sum (fun ij _ => via_count hS bound ij.2 (via p ij.1))
    _ = _ := by simp [I]
  exact (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add hb hh))

/-- Which color is required at each coordinate of a connection. -/
def role (m : ℕ) (i : Fin (m+2)) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = m+1 then 1 else 2

/-- Turn a role-colored independent family into a routing, keeping exactly its paths. -/
theorem routing_of_packed (hS : S ⊆ endFiber G (m+3) (m+1) L s t) (c : W → Fin 3)
    (hcolor : ∀ p ∈ S, ∀ i, c (connection p i) = role m i)
    (hpw : (S : Set (Chain W (m+3))).Pairwise (fun p q => ¬ Clash p q)) :
    ∃ R : Routing m G s t, R.P = S := by
  have hx (p) (hp : p ∈ S) : c (firstB p) = 0 := by
    simpa [firstB, role] using hcolor p hp 0
  have hy (p) (hp : p ∈ S) : c (lastB p) = 1 := by
    simpa [lastB, role] using hcolor p hp (Fin.last (m+1))
  have hz (p) (hp : p ∈ S) (i : Fin m) : c (via p i) = 2 := by
    simpa [via, role, ne_of_lt i.isLt] using hcolor p hp i.succ.castSucc
  refine ⟨{ P := S, valid := ?_, roles := ?_, offBranch := ?_, offOther := ?_, pair := ?_ }, rfl⟩
  · intro p hp
    obtain ⟨hg, hs, ht⟩ := mem_endFiber.mp (hS hp)
    exact ⟨(mem_goodPaths.mp hg).1, hs, ht⟩
  · intro p hp q hq he
    exact (by decide : (0 : Fin 3) ≠ 1) ((hx p hp).symm.trans ((congrArg c he).trans (hy q hq)))
  · intro p hp i q hq
    constructor <;> intro he
    · exact (by decide : (2 : Fin 3) ≠ 0) ((hz p hp i).symm.trans ((congrArg c he).trans (hx q hq)))
    · exact (by decide : (2 : Fin 3) ≠ 1) ((hz p hp i).symm.trans ((congrArg c he).trans (hy q hq)))
  · intro p hp q hq hne i j he
    exact hpw hp hq hne (Or.inr ⟨i, j, he⟩)
  · intro p hp q hq hf hl
    by_contra hne
    exact hpw hp hq hne (Or.inl ⟨hf, hl⟩)

end Apex571.Thinning
