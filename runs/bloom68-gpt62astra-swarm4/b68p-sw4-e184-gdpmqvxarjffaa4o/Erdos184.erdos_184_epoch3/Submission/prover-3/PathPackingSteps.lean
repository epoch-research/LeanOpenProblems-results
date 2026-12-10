import Submission.PathPackingRows

/-! # Successors between consecutive paired blocks

The color of an edge specifies its destination site. At this site link to the
opposite-colored edge of the next block, if one exists. There is no wraparound.
Only the first block can supply a start, and only the last two blocks can
supply an end. For either count there is at most one possible edge per block
and per site of the vertex, since its color is prescribed.
-/

namespace Erdos184.PathPacking
open Finset

variable {V E : Type*}

/-- Orient an edge towards the endpoint site specified by its color. -/
def target (site : Bool → E → V) (c : E → Bool) (e : E) := site (c e) e

def source (site : Bool → E → V) (c : E → Bool) (e : E) := site (!c e) e

variable {site : Bool → E → V} (R : ∀ b, Rows (site b)) (c : E → Bool)

/-- At the destination site of `e`, follow the outgoing color of the next block. -/
def Next (e f : E) : Prop :=
  c f = !c e ∧ site (c e) e = site (c e) f ∧ (R (c e)).block f = (R (c e)).block e + 1

theorem connects {e f : E} (h : Next R c e f) : target site c e = source site c f := by
  simp only [target,source,h.1,Bool.not_not]
  exact h.2.1

theorem pos_lt_next {e f : E} (h : Next R c e f) : (R (c e)).pos e < (R (c e)).pos f := by
  have hb := h.2.2
  unfold Rows.block at hb
  omega

variable (ok : ∀ b, (R b).Proper c)
include ok

theorem uniq_next {e f g : E} (hf : Next R c e f) (hg : Next R c e g) : f = g :=
  ok (c e) (hf.2.1.symm.trans hg.2.1) (hf.2.2.trans hg.2.2.symm) (hf.1.trans hg.1.symm)

theorem uniq_prev {e f g : E} (he : Next R c e g) (hf : Next R c f g) : e = f := by
  have hcol : c e = c f := Bool.not_inj (he.1.symm.trans hf.1)
  obtain ⟨_,same,blk⟩ := hf
  rw [← hcol] at same blk
  exact ok (c e) (he.2.1.trans same.symm) (Nat.add_right_cancel (he.2.2.symm.trans blk)) hcol

/-- Every block before the block of `e` is full. -/
private theorem first_block (e : E) (h : ¬∃ j, Next R c j e) : (R (!c e)).block e = 0 := by
  let b := !c e
  let k := (R b).block e
  change k = 0
  by_contra hn
  have bound := (R b).bound e
  have hk : k = (R b).pos e / 2 := rfl
  obtain ⟨f,hs,hb,hc⟩ := (R b).full_of_proper (ok b) (site b e) (k-1) (by omega) b
  apply h
  refine ⟨f, ?_, ?_, ?_⟩
  · simp only [hc,b,Bool.not_not]
  · rw [hc]; exact hs
  · rw [hc,hb]; change k = k-1+1; omega

/-- At a successor-free edge the next block is missing or is a singleton. -/
private theorem last_blocks (e : E) (h : ¬∃ j, Next R c e j) :
    (R (c e)).size (site (c e) e) ≤ 2*((R (c e)).block e+1)+1 := by
  by_contra! hfull
  obtain ⟨f,hs,hb,hc⟩ := (R (c e)).full_of_proper (ok (c e)) _ _ hfull (!c e)
  exact h ⟨f,hc,hs.symm,hb⟩

open scoped Classical in
/-- The two possible roles of a source each have at most one eligible start. -/
theorem start_bound [Fintype E] (v : V) :
    (univ.filter fun e ↦ source site c e = v ∧ ¬∃ j, Next R c j e).card ≤ 2 := by
  classical
  suffices (univ.filter fun e ↦ source site c e = v ∧ ¬∃ j, Next R c j e).card ≤
      (univ : Finset Bool).card by simpa only [card_univ,Fintype.card_bool] using this
  apply card_le_card_of_injOn c (fun _ _ ↦ mem_univ _)
  intro e he f hf hcol
  obtain ⟨hse,he⟩ := (mem_filter.mp he).2
  obtain ⟨hsf,hf⟩ := (mem_filter.mp hf).2
  change site (!c e) e = v at hse
  change site (!c f) f = v at hsf
  have ke := first_block R c ok e he
  have kf := first_block R c ok f hf
  rw [← hcol] at hsf kf
  exact ok (!c e) (hse.trans hsf.symm) (ke.trans kf.symm) hcol

omit ok in
private theorem block_bound {home : E → V} (S : Rows home) (e : E) :
    2 * S.block e < S.size (home e) := by
  have := S.bound e
  unfold Rows.block
  omega

open scoped Classical in
/-- The last two blocks have different block parity, hence color and parity
suffice to distinguish all successor-free edges ending at a given vertex. -/
theorem end_bound [Fintype E] (v : V) :
    (univ.filter fun e ↦ target site c e = v ∧ ¬∃ j, Next R c e j).card ≤ 4 := by
  classical
  let tag (e : E) : Bool × Fin 2 := (c e, ⟨(R (c e)).block e % 2, by omega⟩)
  suffices (univ.filter fun e ↦ target site c e = v ∧ ¬∃ j, Next R c e j).card ≤
      (univ : Finset (Bool × Fin 2)).card by
    simpa only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using this
  apply card_le_card_of_injOn tag (fun _ _ ↦ mem_univ _)
  intro e he f hf eqtag
  obtain ⟨hse,he⟩ := (mem_filter.mp he).2
  obtain ⟨hsf,hf⟩ := (mem_filter.mp hf).2
  change site (c e) e = v at hse
  change site (c f) f = v at hsf
  have hcol : c e = c f := congrArg Prod.fst eqtag
  have parity : (R (c e)).block e % 2 = (R (c f)).block f % 2 :=
    congrArg (fun z : Bool × Fin 2 ↦ z.2.val) eqtag
  have loe := block_bound (R (c e)) e
  have lof := block_bound (R (c f)) f
  have upe := last_blocks R c ok e he
  have upf := last_blocks R c ok f hf
  rw [← hcol] at parity hsf lof upf
  have same := hse.trans hsf.symm
  rw [← same] at lof upf
  exact ok (c e) same (by omega) hcol

end Erdos184.PathPacking

namespace Erdos184.PathPacking.Layout
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} (L : Layout G)

def width (e : G.edgeSet) := L.rank (L.site true e) - L.rank (L.site false e)

def interval (e : G.edgeSet) : Set V :=
  {v | L.rank (L.site false e) ≤ L.rank v ∧ L.rank v ≤ L.rank (L.site true e)}

variable (c : G.edgeSet → Bool)

theorem oriented_edge (e : G.edgeSet) : s(source L.site c e, target L.site c e) = e.val := by
  cases h : c e
  · simpa only [source,target,h,Bool.not_false] using Sym2.eq_swap.trans (L.edge_eq e)
  · simpa only [source,target,h,Bool.not_true] using L.edge_eq e

theorem source_mem (e : G.edgeSet) : source L.site c e ∈ L.interval e := by
  cases h : c e <;> simp [source,h,interval,(L.increasing e).le]

theorem target_mem (e : G.edgeSet) : target L.site c e ∈ L.interval e := by
  cases h : c e <;> simp [target,h,interval,(L.increasing e).le]

/-- The shared endpoint stays put, while the other endpoint moves strictly
inward. In particular the next interval cannot contain the old source. -/
theorem inward {e f : G.edgeSet} (h : Next L.rows c e f) :
    L.width f < L.width e ∧ L.interval f ⊆ L.interval e ∧ source L.site c e ∉ L.interval f := by
  have shared := h.2.1
  have rising := pos_lt_next L.rows c h
  have se := L.increasing e
  have sf := L.increasing f
  cases hce : c e
  · rw [hce] at shared rising
    have hh := L.low_sorted shared rising
    have same := congrArg L.rank shared
    refine ⟨by unfold width; omega, ?_, ?_⟩
    · rintro x ⟨hlo,hhi⟩
      exact ⟨same.le.trans hlo, hhi.trans hh.le⟩
    · rintro ⟨_,hhi⟩
      apply hh.not_ge
      simpa only [source,hce,Bool.not_false] using hhi
  · rw [hce] at shared rising
    have hh := L.high_sorted shared rising
    have same := congrArg L.rank shared
    refine ⟨by unfold width; omega, ?_, ?_⟩
    · rintro x ⟨hlo,hhi⟩
      exact ⟨hh.le.trans hlo, hhi.trans same.ge⟩
    · rintro ⟨hlo,_⟩
      apply hh.not_ge
      simpa only [source,hce,Bool.not_true] using hlo

end Erdos184.PathPacking.Layout
