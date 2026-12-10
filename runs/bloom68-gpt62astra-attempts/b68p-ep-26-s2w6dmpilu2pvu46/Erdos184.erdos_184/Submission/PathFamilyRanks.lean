import Submission.PathFamilyData

/-! Consecutive pairs in the increasing list of widths at a slot. -/
namespace EG.PF
open Finset

abbrev Slot := Bool × ℕ
abbrev Block := Slot × ℕ

variable {E : ES} {S : VS}

def vertex (e : E) : Bool → ℕ
  | false => e.val.1
  | true => e.val.2

def slot (e : E) (s : Bool) : Slot := (s, vertex e s)

def widths (E : ES) (k : Slot) : VS :=
  ((univ : Finset E).filter (fun e => slot e k.1 = k)).image width

def rank (e : E) (s : Bool) : ℕ := (widths E (slot e s)).sort.idxOf (width e)

def block (e : E) (s : Bool) : Block := (slot e s, rank e s / 2)

private theorem width_mem (e : E) (s : Bool) : width e ∈ widths E (slot e s) :=
  mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

theorem rank_lt_size (e : E) (s : Bool) : rank e s < (widths E (slot e s)).card :=
  (((widths E (slot e s)).orderIsoOfFin rfl).symm ⟨width e, width_mem e s⟩).isLt

theorem rank_lt_iff {e f : E} {s t : Bool} (hp : slot e s = slot f t) :
    rank e s < rank f t ↔ width e < width f := by
  have hmem := hp ▸ width_mem e s
  unfold rank; rw [hp]
  let A := widths E (slot f t)
  exact (A.orderIsoOfFin rfl).symm.lt_iff_lt (x := ⟨width e, hmem⟩) (y := ⟨width f, width_mem f t⟩)

private theorem eq_of_rank_eq (h : On E S) {e f : E} {s t : Bool}
    (hp : slot e s = slot f t) (hr : rank e s = rank f t) : e = f := by
  have he := (h _ e.property).1
  have hf := (h _ f.property).1
  have hw : width e = width f := by
    have h1 := rank_lt_iff hp
    have h2 := rank_lt_iff hp.symm
    omega
  have hs : s = t := congrArg Prod.fst hp
  subst t
  have hv : vertex e s = vertex f s := congrArg Prod.snd hp
  apply Subtype.ext
  apply Prod.ext <;> cases s <;> simp only [vertex, width] at * <;> omega

theorem block_cap (h : On E S) (k : Block) :
    (univ.filter (fun e : E => block e false = k ∨ block e true = k)).card ≤ 2 := by
  let U := univ.filter (fun e : E => block e false = k ∨ block e true = k)
  have side {e : E} {s : Bool} (he : block e s = k) : block e k.1.1 = k := by
    have h' : s = k.1.1 := congrArg (fun b : Block => b.1.1) he
    rwa [← h']
  have hk (e : E) (he : e ∈ U) : block e k.1.1 = k :=
    ((mem_filter.mp he).2).elim side side
  refine (card_le_card_of_injOn (s := U) (t := range 2) (fun e => rank e k.1.1 % 2)
    (fun e _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_).trans (by simp)
  intro e he f hf heq
  have Hb := (hk e he).trans (hk f hf).symm
  apply eq_of_rank_eq h (congrArg Prod.fst Hb)
  have Hdiv : rank e k.1.1 / 2 = rank f k.1.1 / 2 := congrArg Prod.snd Hb
  dsimp only at heq; omega

private theorem exists_rank (k : Slot) (n : ℕ) (hn : n < (widths E k).card) :
    ∃ e : E, slot e k.1 = k ∧ rank e k.1 = n := by
  let a := (widths E k).orderIsoOfFin rfl
  let i : Fin (widths E k).card := ⟨n, hn⟩
  obtain ⟨e, he, hw⟩ := mem_image.mp (a i).property
  have hs := (mem_filter.mp he).2
  refine ⟨e, hs, ?_⟩
  unfold rank; rw [hs, hw]
  exact congrArg Fin.val (a.symm_apply_apply i)

/-- In a full block at least one edge uses that block on its chosen side:
otherwise both edges use it on their complementary sides. -/
theorem full_chosen (d : E → Bool) (hd : Function.Injective (fun i => block i (!(d i))))
    (k : Slot) (j : ℕ) (hj : 2*j + 1 < (widths E k).card) :
    ∃ e : E, block e (d e) = (k, j) := by
  obtain ⟨a, ha, hra⟩ := exists_rank k (2*j) (by omega : 2*j < (widths E k).card)
  obtain ⟨b, hb, hrb⟩ := exists_rank k (2*j + 1) hj
  have ab : a ≠ b := by rintro rfl; omega
  have ha' : block a k.1 = (k, j) := Prod.ext ha (by change rank a k.1 / 2 = j; omega)
  have hb' : block b k.1 = (k, j) := Prod.ext hb (by change rank b k.1 / 2 = j; omega)
  by_cases hda : d a = k.1
  · exact ⟨a, hda ▸ ha'⟩
  by_cases hdb : d b = k.1
  · exact ⟨b, hdb ▸ hb'⟩
  have hn {x y : Bool} (hxy : x ≠ y) : (!x) = y := by cases x <;> cases y <;> tauto
  exact (ab (hd (by simpa only [hn hda, hn hdb] using ha'.trans hb'.symm))).elim

end EG.PF
