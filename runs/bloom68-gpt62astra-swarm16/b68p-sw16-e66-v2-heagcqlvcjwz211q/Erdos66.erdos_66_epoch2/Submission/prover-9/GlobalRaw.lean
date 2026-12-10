import Submission.Window

/-! # One infinite set associated to every assignment of raw activations and colors

An era is the positive interval from `period k` inclusive to `period (k+1)`
exclusive.  Its cutoffs are at or below `k`, so era boundaries never split a
top tile.  Every count at target `n≤M` thus uses whole fibers from one finite,
outcome-independent universe `frames M` of raw contexts.
-/

namespace Erdos66.Window
open Finset Erdos66.Carry

noncomputable section

namespace Radix
variable (b : Radix)

theorem period_succ (k : ℕ) : b.period (k+1) = b.period k * b.base k := by
  rw [b.period_add,b.width_succ,b.width_zero,mul_one]

theorem period_dvd {j k : ℕ} (h : j≤k) : b.period j ∣ b.period k := by
  use b.width j (k-j)
  rw [← b.period_add,Nat.add_sub_of_le h]

theorem period_mono : Monotone b.period := monotone_nat_of_le_succ (fun k => by
  rw [b.period_succ]; exact Nat.le_mul_of_pos_right _ (b.pos _))

theorem period_strictMono (big : ∀ j, 2 ≤ b.base j) : StrictMono b.period :=
  strictMono_nat_of_lt_succ (fun k => by
    rw [b.period_succ]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < b.base k from big _) (b.width_pos 0 k))

theorem idx_lt_period (big : ∀ j, 2 ≤ b.base j) (k : ℕ) : k < b.period k := by
  induction k with
  | zero => exact b.width_pos 0 0
  | succ k ih => exact lt_of_le_of_lt ih (b.period_strictMono big k.lt_succ_self)

private theorem exists_era (big : ∀ j, 2 ≤ b.base j) (x : ℕ) : ∃ k, x < b.period (k+1) :=
  ⟨x, x.lt_succ_self.trans (b.idx_lt_period big (x+1))⟩

def era (big : ∀ j, 2 ≤ b.base j) (x : ℕ) : ℕ := Nat.find (b.exists_era big x)

theorem right_era (big : ∀ j, 2 ≤ b.base j) (x : ℕ) : x < b.period (b.era big x+1) :=
  Nat.find_spec (b.exists_era big x)

theorem left_era (big : ∀ j, 2 ≤ b.base j) {x : ℕ} (hx : 0<x) : b.period (b.era big x) ≤ x := by
  cases he : b.era big x with
  | zero => exact hx
  | succ k =>
    have hlt : k < Nat.find (b.exists_era big x) := by change k < b.era big x; omega
    exact Nat.not_lt.mp (Nat.find_min (b.exists_era big x) hlt)

theorem era_eq_of_mem (big : ∀ j, 2 ≤ b.base j) {x k : ℕ} (hl : b.period k ≤ x)
    (hr : x < b.period (k+1)) : b.era big x = k := by
  apply le_antisymm (Nat.find_min' (b.exists_era big x) hr)
  by_contra! h
  exact (b.right_era big x).not_ge ((b.period_mono h).trans hl)

end Radix

/-- Pure layout information; no assumptions on sizes other than whole tiles.
For any discarded initial epochs one simply turns every context off. -/
structure Layout where
  radix : Radix
  big : ∀ j, 2 ≤ radix.base j
  lo : ℕ → ℕ
  len : ℕ → ℕ
  ends_le (j : ℕ) : lo j + len j ≤ j

namespace Layout
variable (S : Layout)

abbrev U (k : ℕ) := S.radix.period (S.lo k+S.len k)
abbrev L (k : ℕ) := S.radix.period (S.lo k)

def ctx (x : ℕ) : Raw :=
  let k := S.radix.era S.big x
  ⟨k, x%S.L k, x/S.U k⟩

/-- Structural validity (independent of random activation). -/
def valid (v : Raw) : Prop :=
  v.low < S.L v.era ∧ S.radix.period v.era ≤ v.top * S.U v.era ∧
  (v.top+1) * S.U v.era ≤ S.radix.period (v.era+1)

theorem ctx_valid {x : ℕ} (hx : 0<x) : S.valid (S.ctx x) := by
  let k := S.radix.era S.big x
  have hp : 0 < S.U k := S.radix.width_pos _ _
  obtain ⟨u,hu⟩ := S.radix.period_dvd (S.ends_le k)
  obtain ⟨v,hv⟩ := S.radix.period_dvd ((S.ends_le k).trans k.le_succ)
  have h1 := S.radix.left_era S.big hx
  have h2 := S.radix.right_era S.big x
  change S.radix.period k ≤ x at h1
  change x < S.radix.period (k+1) at h2
  rw [hu,mul_comm] at h1
  rw [hv,mul_comm] at h2
  have h1' : u ≤ x/S.U k := (Nat.le_div_iff_mul_le hp).mpr h1
  have h2' : x/S.U k < v := (Nat.div_lt_iff_lt_mul hp).mpr h2
  change x%S.L k < S.L k ∧ _ ∧ _
  refine ⟨Nat.mod_lt _ (S.radix.width_pos _ _),?_,?_⟩
  · change S.radix.period k ≤ x/S.U k * S.U k
    rw [hu,mul_comm]; exact Nat.mul_le_mul_right _ h1'
  · change (x/S.U k+1)*S.U k ≤ S.radix.period (k+1)
    rw [hv,mul_comm _ v]; exact Nat.mul_le_mul_right _ h2'

theorem tile_bounds {v : Raw} (hvalid : S.valid v) {x : ℕ} (hx : x ∈ tile S.radix S.lo S.len v) :
    S.radix.period v.era ≤ x ∧ x < S.radix.period (v.era+1) := by
  exact ⟨hvalid.2.1.trans (Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.trans_le hvalid.2.2⟩

theorem disjoint_tiles {v w : Raw} (hv : S.valid v) (hw : S.valid w) (h : v.era ≠ w.era) :
    Disjoint (tile S.radix S.lo S.len v) (tile S.radix S.lo S.len w) := by
  refine Finset.disjoint_left.mpr (fun x hxv hxw => ?_)
  obtain ⟨hv1,hv2⟩ := S.tile_bounds hv hxv
  obtain ⟨hw1,hw2⟩ := S.tile_bounds hw hxw
  exact h ((S.radix.era_eq_of_mem S.big hv1 hv2).symm.trans (S.radix.era_eq_of_mem S.big hw1 hw2))

/-- Valid raw contexts with coordinates at most `M`. Enough for all targets ≤`M`. -/
def frames (M : ℕ) : Finset Raw := by
  classical
  let J := range (M+1)
  exact (((J ×ˢ J) ×ˢ J).image (fun p => (⟨p.1.1,p.1.2,p.2⟩:Raw))).filter S.valid

theorem mem_frames {M : ℕ} {v : Raw} : v ∈ S.frames M ↔ v.era≤M ∧ v.low≤M ∧ v.top≤M ∧ S.valid v := by
  classical
  rcases v with ⟨e,l,h⟩
  simp [frames, Finset.mem_image, Prod.exists, and_assoc]

theorem ctx_mem_frames {x M : ℕ} (hx : 0<x) (hM : x≤M) : S.ctx x ∈ S.frames M := by
  rw [mem_frames]
  let k := S.radix.era S.big x
  exact ⟨(S.radix.idx_lt_period S.big k).le.trans ((S.radix.left_era S.big hx).trans hM),
    (Nat.mod_le ..).trans hM, (Nat.div_le_self ..).trans hM, S.ctx_valid hx⟩

/-- A deterministic assignment `active v`, `D v` specifies one infinite set. -/
def actual (active : Raw → Prop) (D : Raw → Table S.radix) : Set ℕ :=
  {x | 0 < x ∧ active (S.ctx x) ∧
    ∀ j, S.lo (S.ctx x).era ≤ j → j < S.lo (S.ctx x).era + S.len (S.ctx x).era →
       S.radix.digit x j ∈ (D (S.ctx x)).digits j}

theorem fiber_identifies_ctx (D : Raw → Table S.radix) {v : Raw} (hv : S.valid v) {x : ℕ}
    (hx : x ∈ rawSet S.lo S.len D v) : 0<x ∧ S.ctx x = v := by
  obtain ⟨hl,_,ht⟩ := ((D v).mem_fiber _ _ _ _ x hv.1).mp hx
  obtain ⟨he1,he2⟩ := S.tile_bounds hv ((mem_tile_iff _ _ _ _).mpr ht)
  have ek := S.radix.era_eq_of_mem S.big he1 he2
  refine ⟨(S.radix.width_pos _ _).trans_le he1, ?_⟩
  exact Raw.ext ek (by simpa [ctx,ek,L] using hl) (by simpa [ctx,ek,U] using ht)

theorem mem_actual_cutoff {active : Raw → Prop} {D : Raw → Table S.radix} {M x : ℕ} (hM : x≤M) :
    x ∈ S.actual active D ↔ ∃ v∈S.frames M, active v ∧ x ∈ rawSet S.lo S.len D v := by
  constructor
  · rintro ⟨hx,ha,hd⟩
    refine ⟨S.ctx x,S.ctx_mem_frames hx hM,ha,?_⟩
    exact ((D _).fiber_iff _ _ _ _ x (S.ctx_valid hx).1).mpr ⟨rfl,hd,rfl⟩
  · rintro ⟨v,hv,ha,hx⟩
    have hvalid := (S.mem_frames.mp hv).2.2.2
    obtain ⟨hp,he⟩ := S.fiber_identifies_ctx D hvalid hx
    have hds := ((D v).fiber_iff _ _ _ _ x hvalid.1).mp hx
    change 0<x ∧ active (S.ctx x) ∧ _
    rw [he]
    exact ⟨hp,ha,hds.2.1⟩

/-- Decomposition into ordered activated pairs inside one fixed target-independent
finite universe, without extra terms from endpoints or omitted earlier eras. -/
theorem sumRep_actual (active : Raw → Prop) (D : Raw → Table S.radix) {M n : ℕ} (hn : n≤M) :
    AdditiveCombinatorics.sumRep (S.actual active D) n =
    ∑ v ∈ (S.frames M).filter (fun v => @decide (active v) (Classical.propDecidable _)),
    ∑ w ∈ (S.frames M).filter (fun w => @decide (active w) (Classical.propDecidable _)),
    kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len D w) n 0 0 := by
  classical
  let F := (S.frames M).filter (fun v => @decide (active v) (Classical.propDecidable _))
  have hF {v} (hv : v ∈ F) : S.valid v := (S.mem_frames.mp (Finset.mem_filter.mp hv).1).2.2.2
  apply sumRep_split F
  · apply pairwiseDisjoint_rawSet
    · exact fun v hv => (hF hv).1
    · exact fun v hv w hw => S.disjoint_tiles (hF hv) (hF hw)
  · intro x hx
    rw [S.mem_actual_cutoff (hx.trans hn)]
    simp [F, and_assoc]


/-- Two possible diagonal contexts: their era and top coordinates are uniquely
determined by the midpoint; their low coordinates are determined up to a low carry. -/
def diagonalFrames (n : ℕ) : Finset Raw :=
  let k := S.radix.era S.big (n/2)
  let t := n/(2*S.U k)
  let d := n % S.L k
  {⟨k,d/2,t⟩,⟨k,(d+S.L k)/2,t⟩}

theorem card_diagonalFrames (n : ℕ) : (S.diagonalFrames n).card ≤ 2 := by
  exact Finset.card_le_two

theorem mem_diagonalFrames_of_kernel {v : Raw} {n : ℕ} (hv : S.valid v) (D E : Raw → Table S.radix)
    (hk : kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E v) n 0 0 ≠ 0) :
    v ∈ S.diagonalFrames n := by
  classical
  rw [kernel_eq_card] at hk
  obtain ⟨⟨x,y⟩,hxy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
  obtain ⟨hmem,hadd⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
  dsimp at *
  have hxy : x+y=n := by simpa using hadd
  obtain ⟨hxl,_,hxt⟩ := ((D v).mem_fiber _ _ _ _ x hv.1).mp hx
  obtain ⟨hyl,_,hyt⟩ := ((E v).mem_fiber _ _ _ _ y hv.1).mp hy
  have htx := (mem_tile_iff _ _ _ _).mpr hxt
  have hty := (mem_tile_iff _ _ _ _).mpr hyt
  have hbx := S.tile_bounds hv htx
  have hby := S.tile_bounds hv hty
  have he : S.radix.era S.big (n/2) = v.era := S.radix.era_eq_of_mem S.big (by omega) (by omega)
  have hr : 0 < S.U v.era := S.radix.width_pos ..
  have ht : n/(2*S.U v.era)=v.top := by
    have ⟨x1,x2⟩ := Finset.mem_Ico.mp htx
    have ⟨y1,y2⟩ := Finset.mem_Ico.mp hty
    change v.top*S.U v.era ≤ x at x1
    change v.top*S.U v.era ≤ y at y1
    change x < (v.top+1)*S.U v.era at x2
    change y < (v.top+1)*S.U v.era at y2
    apply Nat.le_antisymm
    · suffices n/(2*S.U v.era) < v.top+1 by omega
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr; linarith
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr; linarith
  have hm : n % S.L v.era = (v.low + v.low) % S.L v.era := by
    rw [← hxy, Nat.add_mod, hxl,hyl]
  simp only [diagonalFrames, he, ht, mem_insert, mem_singleton]
  by_cases h : v.low+v.low < S.L v.era
  · rw [Nat.mod_eq_of_lt h] at hm
    left; ext <;> simp [hm, ← two_mul]
  · have hh : (v.low+v.low) % S.L v.era = v.low+v.low-S.L v.era := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]
      exact Nat.mod_eq_of_lt (by have := hv.1; omega)
    right; ext <;> try rfl
    change v.low = (n%S.L v.era+S.L v.era)/2
    rw [hm,hh]
    omega

/-- Bounding the sum of the diagonal entries costs at most twice their maximal
size. This applies also to the independent-copy (`fake mean`) diagonal. -/
theorem diagonal_sum_le {n W : ℕ} (D E : Raw → Table S.radix) (F : Finset Raw)
    (hv : ∀ v∈F, S.valid v)
    (hk : ∀ v∈F, kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E v) n 0 0 ≤ W) :
    (∑ v ∈ F, kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E v) n 0 0) ≤ 2*W := by
  classical
  let f (v:Raw) := kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E v) n 0 0
  let J := F.filter fun v => f v ≠ 0
  have hs : ∑ v ∈ F, f v = ∑ v ∈ J, f v := by
    simp only [J, Finset.sum_filter]
    apply sum_congr rfl; intro x _; split_ifs <;> simp_all
  have hc : #J ≤ 2 := by
    apply le_trans (card_le_card ?_) (S.card_diagonalFrames n)
    intro a ha
    obtain ⟨hF,hr⟩ := mem_filter.mp ha
    exact S.mem_diagonalFrames_of_kernel (hv _ hF) D E hr
  change F.sum f ≤ 2*W
  rw [hs]
  calc
    _ ≤ ∑ _ ∈ J, W := sum_le_sum (fun v hv => hk v (mem_filter.mp hv).1)
    _ ≤ 2*W := by simpa using Nat.mul_le_mul_right W hc

end Layout
end
end Erdos66.Window
