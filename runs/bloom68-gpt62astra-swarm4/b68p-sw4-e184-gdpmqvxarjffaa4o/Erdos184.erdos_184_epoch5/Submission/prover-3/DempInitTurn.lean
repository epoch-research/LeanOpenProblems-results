import Submission.DempInitColor
import Mathlib.Data.Finset.Sort

/-! Increasing transitions through rows, and bounds on the unpaired incidences. -/

namespace Erdos184.Highmin.DP
open Finset

variable {E V : Type*}

/-- Index each row in increasing order of `w`, which is assumed to separate
its members. No order on the row labels is needed. -/
theorem sorted_layout [Fintype E] (r : E → V) (w : E → ℕ)
    (hw : ∀ {e f}, r e = r f → w e = w f → e = f) :
    ∃ L : Layout E V, L.row = r ∧ ∀ {e f}, r e = r f → L.idx e < L.idx f → w e < w f := by
  classical
  let S (v : V) : Finset ℕ := (univ.filter (fun e => r e = v)).image w
  have memS (e : E) : w e ∈ S (r e) := mem_image.mpr ⟨e, by simp, rfl⟩
  let num (v : V) (n : ℕ) := (S v).sort.idxOf n
  let ord (v : V) := (S v).orderIsoOfFin rfl
  have rankEq (v : V) (n : S v) : num v n = ((ord v).symm n).val :=
    ((S v).orderIsoOfFin_symm_apply rfl n).symm
  let ix (e : E) := num (r e) (w e)
  have hcmp {e f : E} (he : r e = r f) : ix e < ix f ↔ w e < w f := by
    have hm : w e ∈ S (r f) := he ▸ memS e
    dsimp only [ix]
    rw [he, rankEq _ ⟨w e, hm⟩, rankEq _ ⟨w f, memS f⟩]
    exact (ord _).symm.lt_iff_lt
  refine ⟨{ row := r, size := fun v => (S v).card, idx := ix, bound := ?_,
            uniq := ?_, exists_at := ?_ }, rfl, fun he hi => (hcmp he).1 hi⟩
  · intro e
    dsimp only [ix]
    rw [rankEq _ ⟨w e, memS e⟩]
    exact ((ord _).symm _).isLt
  · intro e f he hi
    apply hw he
    have h₁ := hcmp he
    have h₂ := hcmp he.symm
    omega
  · intro v i hi
    let z := ord v ⟨i, hi⟩
    obtain ⟨e, he, hz⟩ := mem_image.mp z.property
    have he' : r e = v := (mem_filter.mp he).2
    refine ⟨e, he', ?_⟩
    dsimp only [ix]
    rw [he', hz, rankEq _ z]
    simp [z]

/-- Two end layouts of the edge set and its consistent orientation. `color e`
is the side from which edge `e` is traversed. -/
structure Turn (E V : Type*) where
  L : Bool → Layout E V
  color : E → Bool
  unique (s : Bool) {e f} : (L s).row e = (L s).row f →
    (L s).block e = (L s).block f → color e = color f → e = f

namespace Turn
variable (T : Turn E V)

def tail (e : E) : V := (T.L (T.color e)).row e

def head (e : E) : V := (T.L (!T.color e)).row e

def startBlock (e : E) := (T.L (T.color e)).block e

def endBlock (e : E) := (T.L (!T.color e)).block e

/-- Join an incoming edge of one block to the outgoing edge of the *next* block. -/
def Next (e f : E) : Prop :=
  (!T.color e) = T.color f ∧ T.head e = T.tail f ∧ T.endBlock e + 1 = T.startBlock f

def Initial (e : E) : Prop := ∀ d, ¬T.Next d e

def Terminal (e : E) : Prop := ∀ d, ¬T.Next e d

theorem unique_next {e f g : E} (hf : T.Next e f) (hg : T.Next e g) : f = g := by
  have hc := hf.1.symm.trans hg.1
  have hr := hf.2.1.symm.trans hg.2.1
  have hb := hf.2.2.symm.trans hg.2.2
  unfold tail at hr
  unfold startBlock at hb
  rw [← hc] at hr hb
  exact T.unique _ hr hb hc

theorem unique_prev {e f g : E} (he : T.Next e g) (hf : T.Next f g) : e = f := by
  have hc := he.1.trans hf.1.symm
  have heq : T.color e = T.color f := by simpa using congrArg Bool.not hc
  have hr := he.2.1.trans hf.2.1.symm
  have hb := Nat.add_right_cancel (he.2.2.trans hf.2.2.symm)
  unfold head at hr
  unfold endBlock at hb
  rw [← hc] at hr hb
  exact T.unique _ hr hb heq

/-- Each full block has an edge of the specified color. -/
theorem exists_block (s : Bool) (v : V) (k : ℕ) (h : 2*k+1 < (T.L s).size v) (b : Bool) :
    ∃ e, (T.L s).row e = v ∧ (T.L s).block e = k ∧ T.color e = b := by
  let L := T.L s
  let x := L.get v ⟨2*k, Nat.lt_trans (Nat.lt_succ_self _) h⟩
  let y := L.get v ⟨2*k+1, h⟩
  have hrx : L.row x = v := L.row_get ..
  have hry : L.row y = v := L.row_get ..
  have hx : L.idx x = 2*k := L.idx_get ..
  have hy : L.idx y = 2*k+1 := L.idx_get ..
  have bx : L.block x = k := by unfold Layout.block; rw [hx]; omega
  have by' : L.block y = k := by unfold Layout.block; rw [hy]; omega
  have hn : T.color x ≠ T.color y := by
    intro hc
    have he := T.unique s (hrx.trans hry.symm) (bx.trans by'.symm) hc
    rw [he] at hx
    omega
  by_cases hb : T.color x = b
  · exact ⟨x, hrx, bx, hb⟩
  · exact ⟨y, hry, by', (Bool.eq_not_of_ne hn.symm).trans (Bool.eq_not_of_ne (Ne.symm hb)).symm⟩

theorem initial_block {e : E} (h : T.Initial e) : T.startBlock e = 0 := by
  by_contra hn
  let k := T.startBlock e - 1
  have hk : k + 1 = T.startBlock e := by dsimp [k]; omega
  have hfull : 2*k + 1 < (T.L (T.color e)).size (T.tail e) := by
    have hb := (T.L (T.color e)).bound e
    unfold startBlock Layout.block at hk
    unfold tail
    omega
  obtain ⟨d, hr, hb, hc⟩ := T.exists_block (T.color e) (T.tail e) k hfull (!T.color e)
  exact h d ⟨by simp [hc], by simpa [head, hc] using hr, by simpa [endBlock, hc, hb] using hk⟩

theorem terminal_bound {e : E} (h : T.Terminal e) :
    (T.L (!T.color e)).size (T.head e) ≤ 2*(T.endBlock e + 1) + 1 := by
  by_contra! hn
  obtain ⟨f, hr, hb, hc⟩ := T.exists_block (!T.color e) (T.head e) (T.endBlock e + 1) hn (!T.color e)
  exact h f ⟨hc.symm, by simpa [tail, hc] using hr.symm, by simpa [startBlock, hc] using hb.symm⟩

/-- An initial edge at a specified vertex is determined by its outgoing side. -/
theorem initial_unique {e f : E} (he : T.Initial e) (hf : T.Initial f)
    (hr : T.tail e = T.tail f) (hc : T.color e = T.color f) : e = f := by
  have hb := (T.initial_block he).trans (T.initial_block hf).symm
  unfold tail at hr
  unfold startBlock at hb
  rw [← hc] at hr hb
  exact T.unique _ hr hb hc

/-- For a terminal edge, record which of the last two possible incoming blocks it uses. -/
def endBit (e : E) : Bool := decide (2*(T.endBlock e + 1) < (T.L (!T.color e)).size (T.head e))

theorem terminal_unique {e f : E} (he : T.Terminal e) (hf : T.Terminal f)
    (hr : T.head e = T.head f) (hc : T.color e = T.color f) (hh : T.endBit e = T.endBit f) : e = f := by
  have hb₁ := T.terminal_bound he
  have hb₂ := T.terminal_bound hf
  have hl (d : E) : 2*T.endBlock d < (T.L (!T.color d)).size (T.head d) := by
    have := (T.L (!T.color d)).bound d
    unfold head endBlock Layout.block
    omega
  have hl₁ := hl e
  have hl₂ := hl f
  have hiff := decide_eq_decide.mp hh
  rw [← hr, ← hc] at hb₂ hl₂ hiff
  have hb : T.endBlock e = T.endBlock f := by omega
  unfold head at hr
  unfold endBlock at hb
  rw [← hc] at hr hb
  exact T.unique _ hr hb hc

end Turn
end Erdos184.Highmin.DP
