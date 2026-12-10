import Submission.CKPath
import Submission.CKPortDef

/-! Bounded number of paths using a specified vertex in the anchored light family. -/
namespace Erdos571.CK.Footprint

open Finset
open scoped Classical
variable {V : Type*} {N k L : ℕ}

/-- A path window of `j` steps starting at offset `o`. -/
def slice {N : ℕ} (o j : ℕ) (h : o+j ≤ N) (p : Fin (N+1) → V) (i : Fin (j+1)) : V :=
  p ⟨o+i, by have := i.isLt; omega⟩

/-- The endpoint fibers of each window of at most `k` steps are capped at `L`:
only the distinct projected segments, not the complete long paths, are counted. -/
def Capped (P : Finset (Fin (N+1) → V)) (k L : ℕ) : Prop :=
  ∀ o j (h : o+j ≤ N), 0 < j → j ≤ k → ∀ (Q : Finset (Fin (N+1) → V)), Q ⊆ P →
    ∀ x y : V, (∀ p ∈ Q, p ⟨o, by omega⟩ = x ∧ p ⟨o+j, by omega⟩ = y) →
    (Q.image (slice o j h)).card ≤ L

theorem Capped.mono {P Q : Finset (Fin (N+1) → V)} (hP : Capped P k L) (hQ : Q ⊆ P) :
    Capped Q k L := fun o j h hj hj' A hA => hP o j h hj hj' A (hA.trans hQ)

/-- The ports just after and before the two anchors. -/
def ports (p : Fin (k+3) → V) : V × V :=
  (p ⟨1, by omega⟩, p ⟨k+1, by omega⟩)

/-- Interior of the lifted path between the ports (no anchors or ports included). -/
noncomputable def inner (p : Fin (k+3) → V) : Finset V :=
  (univ.filter (fun i : Fin (k+3) => 1 < i.val ∧ i.val ≤ k)).image p

/-- With common anchors and common ports, at most one original path realizes a given
middle `k`-step sequence. -/
theorem port_fiber_le {P : Finset (Fin (k+3) → V)} {x y : V} (hk : 0 < k)
    (hP : Capped P k L) (hanchor : ∀ p ∈ P, p 0 = x ∧ p (Fin.last (k+2)) = y)
    (uv : V × V) : (P.filter (fun p => ports p = uv)).card ≤ L := by
  let A := P.filter (fun p => ports p = uv)
  have hA : A ⊆ P := filter_subset ..
  have hslice : Set.InjOn (slice 1 k (N := k+2) (by omega) (V := V)) A := by
    intro p hp q hq heq
    funext i
    by_cases hz : i.val = 0
    · have hz' : i = 0 := Fin.ext hz
      rw [hz', (hanchor p (hA hp)).1, (hanchor q (hA hq)).1]
    by_cases hlast : i.val = k+2
    · have hl' : i = Fin.last (k+2) := Fin.ext hlast
      rw [hl', (hanchor p (hA hp)).2, (hanchor q (hA hq)).2]
    let a : Fin (k+1) := ⟨i.val-1, by have := i.isLt; omega⟩
    have e := congrFun heq a
    change p ⟨1+a.val,_⟩ = q ⟨1+a.val,_⟩ at e
    convert e using 2 <;> apply Fin.ext <;> dsimp only [a, Fin.val_mk] <;> omega
  have hbound := hP 1 k (by omega) hk le_rfl A hA uv.1 uv.2 (by
    intro p hp
    have h : ports p = uv := (mem_filter.mp hp).2
    exact ⟨congrArg Prod.fst h, by simpa only [ports, add_comm 1 k] using congrArg Prod.snd h⟩)
  rw [card_image_of_injOn hslice] at hbound
  exact hbound

/-- Each internal slot has at most `L²` complete paths for each value. Cutting at the
slot yields two bounded projections and the original word is their concatenation. -/
theorem slot_fiber_le {P : Finset (Fin (k+3) → V)} {x y : V}
    (hP : Capped P k L) (hanchor : ∀ p ∈ P, p 0 = x ∧ p (Fin.last (k+2)) = y)
    (i : Fin (k+3)) (hi : 1 < i.val) (hi' : i.val ≤ k) (v : V) :
    (P.filter (fun p => p i = v)).card ≤ L*L := by
  let A := P.filter (fun p => p i = v)
  have hA : A ⊆ P := filter_subset ..
  let a := i.val
  let b := (k+2)-i.val
  have hab : a + b = k+2 := by dsimp only [a, b]; omega
  let pre := slice 0 a (N := k+2) (by omega) (V := V)
  let suf := slice a b (N := k+2) hab.le (V := V)
  have hpre : (A.image pre).card ≤ L := by
    apply hP 0 a (by omega) (by dsimp only [a]; omega) hi' A hA x v
    intro p hp
    exact ⟨(hanchor p (hA hp)).1, by simpa only [zero_add] using (mem_filter.mp hp).2⟩
  have hsuf : (A.image suf).card ≤ L := by
    apply hP a b hab.le (by dsimp only [a, b] at *; omega) (by dsimp only [a, b] at *; omega) A hA v y
    intro p hp
    refine ⟨(mem_filter.mp hp).2, ?_⟩
    simpa only [show (⟨a+b, by omega⟩ : Fin (k+3)) = Fin.last (k+2) from Fin.ext hab]
      using (hanchor p (hA hp)).2
  have hinj : Function.Injective (fun p : Fin (k+3) → V => (pre p, suf p)) := by
    intro p q eq
    funext j
    by_cases hja : j.val ≤ a
    · have h := congrFun (congrArg Prod.fst eq) ⟨j, by omega⟩
      change p ⟨0+j.val,_⟩ = q ⟨0+j.val,_⟩ at h
      simpa using h
    · let jj : Fin (b+1) := ⟨j.val - a, by have := j.isLt; omega⟩
      have h := congrFun (congrArg Prod.snd eq) jj
      change p ⟨a+jj.val,_⟩ = q ⟨a+jj.val,_⟩ at h
      convert h using 2 <;> apply Fin.ext <;> dsimp only [jj, Fin.val_mk] <;> omega
  calc
    A.card ≤ ((A.image pre) ×ˢ (A.image suf)).card :=
      card_le_card_of_injOn _ (fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) hinj.injOn
    _ = _ := card_product ..
    _ ≤ _ := Nat.mul_le_mul hpre hsuf

/-- Each vertex appears inside at most `(k+3)L²` paths in the full family (there
are at most `k+3` candidate internal slots). -/
theorem inner_fiber_le {P : Finset (Fin (k+3) → V)} {x y : V}
    (hP : Capped P k L) (hanchor : ∀ p ∈ P, p 0 = x ∧ p (Fin.last (k+2)) = y) (v : V) :
    (P.filter (fun p => v ∈ inner p)).card ≤ (k+3)*(L*L) := by
  let U := univ.filter (fun i : Fin (k+3) => 1 < i.val ∧ i.val ≤ k)
  have hs : (P.filter (fun p => v ∈ inner p)) ⊆ U.biUnion (fun i => P.filter (fun p => p i = v)) := by
    intro p hp
    obtain ⟨hmem, hvin⟩ := mem_filter.mp hp
    obtain ⟨i, hi, hv⟩ := mem_image.mp hvin
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hmem, hv⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i ∈ U, L*L := sum_le_sum (fun i hi => slot_fiber_le hP hanchor i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 v)
    _ = U.card*(L*L) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using U.card_le_univ)

/-- Global bounded endpoint fibers of all windows imply the fixed-offset form `Capped`. -/
theorem capped_of_windows [Fintype V] {P S : Finset (CK.Word V N)} (hPS : P ⊆ S)
    (hwin : ∀ j, 0 < j → j ≤ k → ∀ x y : V, (between (windows S j) x y).card ≤ L) :
    Capped P k L := by
  intro o j hj hj0 hjk Q hQ x y hp
  refine (card_le_card ?_).trans (hwin j hj0 hjk x y)
  intro w hw
  obtain ⟨p, hm, rfl⟩ := mem_image.mp hw
  refine mem_between.mpr ⟨mem_windows.mpr ⟨p, hPS (hQ hm), o, hj, rfl⟩, ?_, ?_⟩
  · simpa [slice] using (hp p hm).1
  · exact (hp p hm).2

/-- In a fixed-anchor subfamily, at most `L` paths have any given pair of ports,
while at most `l L²` paths use a particular vertex between the ports. -/
theorem fixed_fibers {l : ℕ} [Fintype V] {P S : Finset (Port.Word l V)} {x y : V}
    (hPS : P ⊆ S) (hanchor : ∀ w ∈ P, w 0 = x ∧ w (Fin.last (l+3)) = y)
    (hwin : ∀ j : ℕ, 0 < j → j ≤ l+1 → ∀ u v : V, (between (windows S j) u v).card ≤ L) :
    (∀ uv : V × V, (P.filter (fun w => Port.pair w = uv)).card ≤ L) ∧
    (∀ v : V, (P.filter (fun w => v ∈ Port.foot w)).card ≤ l * (L*L)) := by
  have hP := capped_of_windows hPS hwin
  refine ⟨fun uv => port_fiber_le (Nat.succ_pos _) hP hanchor uv, ?_⟩
  intro v
  let S' (i : Fin l) := P.filter (fun w => w (Port.mid i) = v)
  have hall : (P.filter (fun w => v ∈ Port.foot w)) ⊆ univ.biUnion S' := by
    intro w hw
    obtain ⟨hm, hi⟩ := mem_filter.mp hw
    obtain ⟨i, -, he⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hm, he⟩⟩
  calc
    _ ≤ _ := card_le_card hall
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i : Fin l, L*L := by
      apply sum_le_sum
      intro i _
      apply slot_fiber_le hP hanchor (Port.mid i) <;> simp [Port.mid]
    _ = _ := by simp

end Erdos571.CK.Footprint
