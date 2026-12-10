import Submission.Extract
import Submission.Admission

/-! Extraction of compatible paths connecting two neighborhoods. -/
namespace Erdos571.Seq

open Finset Function
open scoped BigOperators

variable {V : Type*} {k : ℕ}

/-- The neighbors just inside the two anchors of a `(k+2)`-edge path. -/
def leftEnd (p : Word V (k+2)) : V := p ⟨1, by omega⟩
def rightEnd (p : Word V (k+2)) : V := p ⟨k+1, by omega⟩
def corePath (p : Word V (k+2)) : Word V k := sub p 1 k (by omega)

@[simp] theorem fst_corePath (p : Word V (k+2)) : fst (corePath p) = leftEnd p := by
  simp [corePath, sub, fst, leftEnd]
@[simp] theorem lst_corePath (p : Word V (k+2)) : lst (corePath p) = rightEnd p := by
  simp [corePath, sub, lst, rightEnd, Nat.add_comm]

/-- Interior vertices of the path after the anchors have been removed. -/
noncomputable def coreInt (p : Word V (k+2)) : Finset V := by
  classical exact ((univ : Finset (Fin ((k+2)+1))).filter (fun i ↦ 2 ≤ i.val ∧ i.val ≤ k)).image p

@[simp] theorem mem_coreInt {p : Word V (k+2)} {z : V} :
    z ∈ coreInt p ↔ ∃ i : Fin ((k+2)+1), 2 ≤ i.val ∧ i.val ≤ k ∧ p i = z := by
  classical simp [coreInt, and_assoc]

theorem card_coreInt_le (p : Word V (k+2)) : (coreInt p).card ≤ k+3 := by
  classical
  apply card_image_le.trans
  simpa using Finset.card_filter_le (s:= (univ : Finset (Fin ((k+2)+1)))) (fun i ↦ 2 ≤ i.val ∧ i.val ≤ k)

theorem coreInt_of_inner (p : Word V (k+2)) (i : Fin (k+1)) (hi : 0 < i.val) (hi' : i.val < k) :
    corePath p i ∈ coreInt p :=
  mem_coreInt.mpr ⟨⟨1+i.val, by omega⟩, by change 2 ≤ 1+i.val; omega, by change 1+i.val ≤ k; omega, rfl⟩

/-- A family of paths linking `v` to `w`, with separate left and right label
sets, all core interiors avoiding every label, and private core interiors. -/
structure CleanRows (G : SimpleGraph V) (k : ℕ) (v w : V) where
  rows : Finset (Word V (k+2))
  valid : ∀ p ∈ rows, Valid G p
  anchors : ∀ p ∈ rows, fst p = v ∧ lst p = w
  pair_inj : Set.InjOn (fun p : Word V (k+2) ↦ (leftEnd p,rightEnd p)) (rows : Set (Word V (k+2)))
  ends_sep : ∀ p ∈ rows, ∀ q ∈ rows, leftEnd p ≠ rightEnd q
  int_left : ∀ p ∈ rows, ∀ q ∈ rows, leftEnd q ∉ coreInt p
  int_right : ∀ p ∈ rows, ∀ q ∈ rows, rightEnd q ∉ coreInt p
  int_sep : (rows : Set (Word V (k+2))).Pairwise (Function.onFun Disjoint coreInt)

namespace CleanRows
variable {G : SimpleGraph V} {v w : V} (C : CleanRows G k v w)

include C in
theorem adj_left {p} (hp : p ∈ C.rows) : G.Adj v (leftEnd p) := by
  rw [← (C.anchors p hp).1]
  exact (C.valid p hp).1 ⟨0, by omega⟩
include C in
theorem adj_right {p} (hp : p ∈ C.rows) : G.Adj (rightEnd p) w := by
  rw [← (C.anchors p hp).2]
  exact (C.valid p hp).1 ⟨k+1, by omega⟩
include C in
theorem valid_core {p} (hp : p ∈ C.rows) : Valid G (corePath p) :=
  (C.valid p hp).sub 1 k (by omega)
include C in
theorem avoid_anchors {p} (hp : p ∈ C.rows) (i : Fin (k+1)) :
    corePath p i ≠ v ∧ corePath p i ≠ w := by
  rw [←(C.anchors p hp).1, ←(C.anchors p hp).2]
  constructor <;> intro h <;> have he := congrArg Fin.val ((C.valid p hp).2 h) <;>
    change _ at he
  · change 1 + i.val = 0 at he; omega
  · change 1 + i.val = k+2 at he; have := i.isLt; omega
end CleanRows

variable {G : SimpleGraph V} {v w : V}
private theorem core_injective_anchors {p q : Word V (k+2)}
    (hf : fst p = fst q) (hl : lst p = lst q) (hc : corePath p = corePath q) : p = q := by
  ext i
  by_cases hi : i.val = 0
  · have h : i = 0 := Fin.ext hi
    simpa [h, fst] using hf
  by_cases hi' : i.val = k+2
  · have h : i = Fin.last (k+2) := Fin.ext hi'
    simpa [h,lst] using hl
  have hi1 : 1+(i.val-1) = i.val := by omega
  have h := congrFun hc (⟨i.val-1, by have := i.isLt; omega⟩ : Fin (k+1))
  simpa [corePath,sub,hi1] using h

private theorem pairs_le [Fintype V] [DecidableEq V] {B : ℕ → ℕ} {S : Finset (Word V (k+2))}
    (hS : S ⊆ fibers (good G B k (k+2)) v w) (a : V × V) :
    (S.filter (fun p ↦ (leftEnd p,rightEnd p) = a)).card ≤ B k := by
  classical
  apply le_trans _ (light_fiber_le (G:=G) (bound:=B) (l:=k) a.1 a.2)
  apply card_le_card_of_injOn corePath
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    have hg := (mem_fibers.mp (hS hp)).1
    exact mem_fibers.mpr ⟨(mem_good.mp hg).2 k le_rfl 1 (by omega),
      (fst_corePath p).trans (congrArg Prod.fst he),
      (lst_corePath p).trans (congrArg Prod.snd he)⟩
  · intro p hp q hq hc
    have hp' := (mem_fibers.mp (hS (mem_filter.mp hp).1)).2
    have hq' := (mem_fibers.mp (hS (mem_filter.mp hq).1)).2
    exact core_injective_anchors (hp'.1.trans hq'.1.symm) (hp'.2.trans hq'.2.symm) hc

private theorem occurrences_le [Fintype V] [DecidableEq V] {B : ℕ → ℕ} {D : ℕ}
    (hD : ∀ l ≤ k, B l ≤ D) {S : Finset (Word V (k+2))}
    (hS : S ⊆ fibers (good G B k (k+2)) v w) (z : V) :
    (S.filter (fun p ↦ z ∈ coreInt p)).card ≤ (k+3) * (D*D) := by
  classical
  let I := (univ : Finset (Fin ((k+2)+1))).filter (fun i ↦ 2 ≤ i.val ∧ i.val ≤ k)
  let Z := fun i ↦ atPos (fibers (good G B k (k+2)) v w) i z
  have hc : S.filter (fun p ↦ z ∈ coreInt p) ⊆ I.biUnion Z := by
    intro p hp
    obtain ⟨hp,hi⟩ := mem_filter.mp hp
    obtain ⟨i,h2,hk,he⟩ := mem_coreInt.mp hi
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h2,hk⟩,mem_atPos.mpr ⟨hS hp,he⟩⟩
  have hpos (i) (hi : i ∈ I) : (Z i).card ≤ D*D := by
    obtain ⟨h2,hi'⟩ := (mem_filter.mp hi).2
    apply le_trans (interior_bound (G:=G) (bound:=B) (s:=good G B k (k+2)) (by omega) (by omega) ?_ ?_)
    · exact Nat.mul_le_mul (hD _ hi') (hD _ (by omega))
    · intro p hp; exact (mem_good.mp hp).2 i.val (by omega) 0 (by omega)
    · intro p hp; exact (mem_good.mp hp).2 _ (by omega) _ (by omega)
  exact (card_le_card hc).trans <| card_biUnion_le.trans <|
    (Finset.sum_le_card_nsmul I (fun i ↦ (Z i).card) _ hpos).trans <|
      Nat.mul_le_mul_right _ (by simpa [I] using (Finset.card_filter_le (s := (univ : Finset (Fin ((k+2)+1)))) _))

/-- A uniform loss factor for extracting clean rows from a good fiber. -/
def rowCost (k D : ℕ) : ℕ :=
  let M := D + (k+3) * (D*D)
  3^(k+3) * (M + (k+3) * M)

/-- Pack internally private core paths from the good paths between given anchors. -/
theorem exists_cleanRows_of_fiber [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (B : ℕ → ℕ) (k D : ℕ) (hk : 1 ≤ k) (hD : ∀ l ≤ k, B l ≤ D) (v w : V) :
    ∃ C : CleanRows G k v w, C.rows ⊆ fibers (good G B k (k+2)) v w ∧
      (fibers (good G B k (k+2)) v w).card ≤ rowCost k D * C.rows.card := by
  classical
  let F := fibers (good G B k (k+2)) v w
  let role : Fin ((k+2)+1) → Fin 3 := fun i ↦ if i.val = 1 then 0 else if i.val = k+1 then 1 else 2
  obtain ⟨c,hc⟩ := Erdos571.Kernel.exists_role_coloring F (fun p ↦ p) (fun _ ↦ role)
    (fun p hp ↦ (mem_good.mp (mem_fibers.mp hp).1).1.2)
  let S := F.filter (fun p ↦ ∀ i, c (p i) = role i)
  have hSF : S ⊆ F := Finset.filter_subset _ _
  let M := D + (k+3) * (D*D)
  have hI (p : Word V (k+2)) (_ : p ∈ S) : (coreInt p).card ≤ k+3 := card_coreInt_le p
  obtain ⟨t,ht,hcard,hpair,hdis⟩ := Erdos571.Kernel.extract_disjoint_pairs S
    (fun p : Word V (k+2) ↦ (leftEnd p,rightEnd p)) coreInt hI
    (D:=M) (fun a ↦ (pairs_le hSF a).trans ((hD k le_rfl).trans (Nat.le_add_right ..)))
    (fun z ↦ (occurrences_le hD hSF z).trans (Nat.le_add_left ..))
  have hcol {p} (hp : p ∈ t) (i : Fin ((k+2)+1)) : c (p i) = role i :=
    (mem_filter.mp (ht hp)).2 i
  have hL {p} (hp : p ∈ t) : c (leftEnd p) = 0 := by simpa [role,leftEnd] using hcol hp ⟨1,by omega⟩
  have hR {p} (hp : p ∈ t) : c (rightEnd p) = 1 := by
    simpa [role,rightEnd,show k ≠ 0 by omega] using hcol hp ⟨k+1,by omega⟩
  have hZ {p z} (hp : p ∈ t) (hz : z ∈ coreInt p) : c z = 2 := by
    obtain ⟨i,hi,hi',rfl⟩ := mem_coreInt.mp hz
    simpa [role,show i.val ≠ 1 by omega,show i.val ≠ k+1 by omega] using hcol hp i
  let C : CleanRows G k v w := {
    rows := t
    valid := fun p hp ↦ (mem_good.mp (mem_fibers.mp (hSF (ht hp))).1).1
    anchors := fun p hp ↦ (mem_fibers.mp (hSF (ht hp))).2
    pair_inj := hpair
    ends_sep := fun p hp q hq he ↦ (by decide : (0:Fin 3) ≠ 1)
      ((hL hp).symm.trans ((congrArg c he).trans (hR hq)))
    int_left := fun p hp q hq hz ↦ (by decide : (0:Fin 3) ≠ 2) ((hL hq).symm.trans (hZ hp hz))
    int_right := fun p hp q hq hz ↦ (by decide : (1:Fin 3) ≠ 2) ((hR hq).symm.trans (hZ hp hz))
    int_sep := hdis }
  refine ⟨C,ht.trans hSF,?_⟩
  change F.card ≤ 3^(k+3) * (M + (k+3)*M) * t.card
  rw [Nat.mul_assoc]
  exact hc.trans (Nat.mul_le_mul_left _ hcard)

end Erdos571.Seq
