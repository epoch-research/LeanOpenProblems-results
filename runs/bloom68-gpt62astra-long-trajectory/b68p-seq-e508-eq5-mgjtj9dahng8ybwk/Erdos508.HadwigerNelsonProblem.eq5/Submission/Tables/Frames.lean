import Submission.Tables.Wheel
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Coordinate changes and elementary consequences of the semantic wheel
rules. These lemmas concern actual lists; no orbit representatives are
needed by the client. -/

namespace Erdos508.Tables

variable {T : Mask} {W D : Word} {P : Feet} {B : Fresh}

def rename (σ : Equiv.Perm (Fin 5)) (S : Mask) : Mask := S.map σ.toEmbedding

@[simp] theorem mem_rename (σ : Equiv.Perm (Fin 5)) (e) (S : Mask) :
    σ e ∈ rename σ S ↔ e ∈ S := by simp [rename]

theorem rename_injective (σ : Equiv.Perm (Fin 5)) : Function.Injective (rename σ) := σ.finsetCongr.injective

theorem Rules.rename (h : Rules T W D P B) (σ : Equiv.Perm (Fin 5)) :
    Rules (Tables.rename σ T) (fun k => Tables.rename σ (W k)) (fun k => Tables.rename σ (D k))
      (fun i => Tables.rename σ (P i)) (fun a i k => Tables.rename σ (B a i k)) := by
  refine ⟨by simpa [Tables.rename] using h.four, congrArg (Tables.rename σ) h.center,
    fun i => by simpa [Tables.rename] using h.fixedSize i,
    funext fun k => congrArg (Tables.rename σ) (congrFun h.last₀ k),
    funext fun k => congrArg (Tables.rename σ) (congrFun h.last₁ k),
    fun a i k => by simpa [Tables.rename] using h.small a i k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i k; simpa [Pin, Tables.rename] using h.pin a i k
  · intro a i k; exact (Finset.disjoint_map _).mpr (h.row a i k)
  · intro a i k; exact (Finset.disjoint_map _).mpr (h.rim a i k)
  · intro a i k; exact (Finset.disjoint_map _).mpr (h.spoke a i k)
  · intro a i k; simpa [Cone, Tables.rename, ← Finset.map_union, ← Finset.map_sdiff] using h.cone a i k
  · intro a r; refine ⟨Finset.map_subset_map.mpr (h.arrive a r).1, ?_⟩
    intro b l; obtain ⟨x,hx⟩ := (h.arrive a r).2 b l
    exact ⟨σ x, by simpa using hx⟩

/-- Rotate the six rim centers, leaving the hub fixed. -/
def turnFoot (t : Fin 6) : Fin 7 → Fin 7 := Fin.lastCases 6 (fun i => (t+i).castSucc)

@[simp] theorem turnFoot_hub (t) : turnFoot t 6 = 6 := rfl
@[simp] theorem turnFoot_rim (t i : Fin 6) : turnFoot t i.castSucc = (t+i).castSucc := Fin.lastCases_castSucc i

private def Return.turn (t : Fin 6) : Return → Return
  | .hub i => .hub (t+i) | .back i => .back (t+i) | .next i => .next (t+i) | .prev i => .prev (t+i)

private theorem turned_row (t r) : (Return.turn t r).row = turnFoot t r.row := by
  cases r <;> simp [Return.turn, Return.row]
private theorem turned_col (t r) : (Return.turn t r).col = t + r.col := by
  cases r <;> simp [Return.turn, Return.col, add_assoc]
private theorem turned_dest (t r) : (Return.turn t r).dest = turnFoot t r.dest := by
  cases r <;> simp [Return.turn, Return.dest, add_assoc]

theorem Rules.turn (h : Rules T W D P B) (t : Fin 6) : Rules T (fun k => W (t+k)) (fun k => D (t+k))
    (fun i => P (turnFoot t i)) (fun a i k => B a (turnFoot t i) (t+k)) := by
  refine ⟨h.four, h.center, fun _ => h.fixedSize _, funext fun k => congrFun h.last₀ (t+k),
    funext fun k => congrFun h.last₁ (t+k), fun _ _ _ => h.small .., fun _ _ _ => h.pin .., ?_, ?_, ?_, ?_, ?_⟩
  · intro a i k; simpa [add_assoc] using h.row a (turnFoot t i) (t+k)
  · intro a i k; simpa [add_assoc] using h.rim a (t+i) (t+k)
  · intro a i k; simpa using h.spoke a (t+i) (t+k)
  · intro a i k; simpa [add_assoc] using h.cone a (turnFoot t i) (t+k)
  · intro a r; have hr := h.arrive a (r.turn t)
    rw [turned_row, turned_col, turned_dest] at hr
    exact ⟨hr.1, fun b l => hr.2 b (t+l)⟩

/-- Reverse the winding of the chart about the slot-0 axis, including the
limiting centers. The two side returns exchange roles. -/
def reflectFoot : Fin 7 → Fin 7 := Fin.lastCases 6 (fun i => (-i).castSucc)

@[simp] theorem reflectFoot_hub : reflectFoot 6 = 6 := rfl
@[simp] theorem reflectFoot_rim (i : Fin 6) : reflectFoot i.castSucc = (-i).castSucc := Fin.lastCases_castSucc i

private def Return.reflect : Return → Return
  | .hub i => .hub (-i) | .back i => .back (-i) | .next i => .prev (-i) | .prev i => .next (-i)

private theorem reflected_row (r : Return) : r.reflect.row = reflectFoot r.row := by
  cases r <;> simp [Return.reflect, Return.row]
private theorem reflected_col (r : Return) : r.reflect.col = -r.col := by
  cases r <;> rename_i i <;> revert i <;> decide
private theorem reflected_dest (r : Return) : r.reflect.dest = reflectFoot r.dest := by
  cases r <;> rename_i i <;> revert i <;> decide

theorem Rules.reflect (h : Rules T W D P B) : Rules T (fun k => W (-k)) (fun k => D (-k))
    (fun i => P (reflectFoot i)) (fun a i k => B a (reflectFoot i) (-k)) := by
  have step : ∀ i : Fin 6, -(i+1)+1 = -i := by decide
  have opp : ∀ i : Fin 6, -(i+3) = -i+3 := by decide
  refine ⟨h.four, h.center, fun _ => h.fixedSize _, funext fun k => congrFun h.last₀ (-k),
    funext fun k => congrFun h.last₁ (-k), fun _ _ _ => h.small .., fun _ _ _ => h.pin .., ?_, ?_, ?_, ?_, ?_⟩
  · intro a i k; simpa only [step] using (h.row a (reflectFoot i) (-(k+1))).symm
  · intro a i k; simpa only [reflectFoot_rim, step] using (h.rim a (-(i+1)) (-k)).symm
  · intro a i k; simpa using h.spoke a (-i) (-k)
  · intro a i k; simpa only [opp] using h.cone a (reflectFoot i) (-k)
  · intro a r; have hr := h.arrive a r.reflect
    rw [reflected_row, reflected_col, reflected_dest] at hr
    exact ⟨hr.1, fun b l => hr.2 b (-l)⟩

/-- The two fresh poses may exchange roles without changing the fixed lists. -/
theorem Rules.swap (h : Rules T W D P B) : Rules T D W P (fun a => B (a+1)) :=
  ⟨h.four, h.center, h.fixedSize, h.last₁, h.last₀, fun a => h.small (a+1),
   fun a => h.pin (a+1), fun a => h.row (a+1), fun a => h.rim (a+1),
   fun a => h.spoke (a+1), fun a => h.cone (a+1),
   fun a r => ⟨(h.arrive (a+1) r).1, fun b => (h.arrive (a+1) r).2 (b+1)⟩⟩

theorem four_eq_erase {e : Fin 5} (h : T.card = 4) (he : e ∉ T) : T = Finset.univ.erase e := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc; exact Finset.mem_erase.mpr ⟨fun hh => he (hh ▸ hc), Finset.mem_univ _⟩
  · simp [Finset.card_erase_of_mem, h]

theorem Rules.internal_card (h : Rules T W D P B) {e : Fin 5} (he : e ∉ T) (a k) (hn : e ∉ B a 6 k) :
    (B a 6 k).card = 2 := by
  have hs := h.small a 6 k
  rcases h.pin a 6 k with hd | ⟨hl,_⟩
  · obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (B a 6 k).card by omega)
    have hce : c ≠ e := fun hh => hn (hh ▸ hc)
    have ht : c ∈ P 6 := by rw [h.center, four_eq_erase h.four he]; simp [hce]
    exact False.elim (Finset.disjoint_left.mp hd hc ht)
  · omega

theorem pair_frame {S : Mask} {e : Fin 5} (h : S.card = 2) (he : e ∉ S) :
    ∃ σ : Equiv.Perm (Fin 5), σ e = 4 ∧ rename σ S = {0,1} := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  let f : Fin 3 → Fin 5 := ![x,y,e]
  let g : Fin 3 → Fin 5 := ![0,1,4]
  have hf : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hg : Function.Injective g := by decide +revert
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have h0 : σ x = 0 := hσ 0
  have h1 : σ y = 1 := hσ 1
  exact ⟨σ, hσ 2, by simp [rename, h0, h1]⟩

end Erdos508.Tables
