import Submission.Proof66.Work66.BaseCount
import Submission.Proof66.Work66.PathExpand
import Submission.Proof66.Work66.ChainAvg

/-! Uniform transfer estimate for an archive, active field masks and arbitrary global tags. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Radix
open Erdos66.SlotGuard Erdos66.Period Finset
open scoped Classical

/-- A query starts after a freely ranging archive. A (possibly restricted) set of tags fixes
    two chart indices throughout the word. Either side can be unconstrained on any slot. -/
structure WordQuery where
  base : ℕ
  depth : ℕ
  J : ℕ
  t : ℕ
  keep : Finset (Fin J)
  leftOn : ℕ → Prop
  rightOn : ℕ → Prop
  leftLabel : Fin J → ℕ
  rightLabel : Fin J → ℕ

namespace WordQuery
variable (q : WordQuery) (L : Layout)

def LP (j : Fin q.J) (s z : ℕ) : Prop := q.leftOn s → (L.slot s).mask (q.leftLabel j) z
def RP (j : Fin q.J) (s z : ℕ) : Prop := q.rightOn s → (L.slot s).mask (q.rightLabel j) z
noncomputable def pre (j : Fin q.J) (k : ℕ) (c : Bit) : ℕ :=
  preCount L q.base (q.base+k) (fun x => x%q.J=j.val) (fun _ => True) (q.LP L j) (q.RP L j) q.t 0 c
noncomputable def total : ℕ := ∑ j : q.keep, ∑ d, q.pre L j.val q.depth d

abbrev slotAt (k : ℕ) : Slot := L.slot (q.base+k)
abbrev place (k : ℕ) : Fin (q.slotAt L k).size := ⟨L.dig (q.base+k) q.t, Nat.mod_lt _ (Nat.zero_lt_one.trans (L.slot _).size_gt_one)⟩
abbrev W (k : ℕ) := (q.slotAt L k).wordPack.symm (q.place L k)
noncomputable def block (k : ℕ) (j : Fin q.J) (c d : Bit) : ℕ :=
    cnt (fun a => q.LP L j (q.base+k) a.val) (fun a => q.RP L j (q.base+k) a.val) (q.place L k) c d
abbrev raw (k : ℕ) (j : Fin q.J) (c v : Bit) : ℕ :=
  Fintype.card (Root ((q.slotAt L k).dataPred (q.leftOn (q.base+k)) (q.leftLabel j))
    ((q.slotAt L k).dataPred (q.rightOn (q.base+k)) (q.rightLabel j)) (q.W L k).1 (q.W L k).2.2.1 c v)

def sumFlat (ci cy : Fin q.depth → Bit) : ℝ := ∑ j : q.keep, ∏ s : Fin q.depth, (q.raw L s j.val (ci s) (cy s):ℝ)

lemma pre_step (j : Fin q.J) (k : ℕ) (d : Bit) :
    q.pre L j (k+1) d = ∑ v, q.pre L j k v * q.block L k j v d :=
  preCount_step L q.base (q.base+k) (by omega) _ _ _ _ _ _ _

lemma block_caps (k : ℕ) (j : Fin q.J) (c d : Bit) :
    (∑ v, q.raw L k j c v * lo (q.W L k).2.1 v * lo (q.W L k).2.2.2 d) ≤ q.block L k j c d ∧
    q.block L k j c d ≤ ∑ v, q.raw L k j c v * hi (q.W L k).2.1 v * hi (q.W L k).2.2.2 d := by
  have H : q.block L k j c d = Fintype.card (Sol
      ((q.slotAt L k).dataPred (q.leftOn (q.base+k)) (q.leftLabel j))
      ((q.slotAt L k).dataPred (q.rightOn (q.base+k)) (q.rightLabel j)) (q.W L k) c d) :=
    (q.slotAt L k).slotCnt_eq ..
  rw [H]; have hd := slot_card_bounds ((q.slotAt L k).dataPred (q.leftOn (q.base+k)) (q.leftLabel j)) ((q.slotAt L k).dataPred (q.rightOn (q.base+k)) (q.rightLabel j)) (q.W L k) c d
  simpa only [raw,← Nat.card_eq_fintype_card] using hd

lemma total_as_paths : (q.total L:ℝ) = pathSum (Path.inc (n:=q.depth))
    (fun (j : q.keep) (c:Bit) => (q.pre L j.val 0 c:ℝ))
    (fun (s:Fin q.depth) (j:q.keep) (c e:Bit) => (q.block L s j.val c e:ℝ)) := by
  unfold total pathSum
  push_cast
  apply sum_congr rfl; intro j _
  exact Path.sum_rec (fun k d => (q.pre L j.val k d:ℝ)) (fun k c e => (q.block L k j.val c e:ℝ))
    (fun k d => by exact_mod_cast q.pre_step L j.val k d) q.depth

/-- Lower and upper bounds for the complete mass, with no exponential cost for the possible
    guard carries. `sumFlat` is a sum over tags of products of purely modular root counts. -/
lemma total_bounds {U V : ℝ} (hU : 0≤U)
    (hlow : ∀ cx cy, U ≤ q.sumFlat L cx cy) (hhigh : ∀ cx cy, q.sumFlat L cx cy ≤ V) :
    (((L.M q.base:ℝ)/q.J-2) * (∏ s : Fin q.depth, (((q.slotAt L s).S:ℝ)-1))^2 * U ≤ (q.total L:ℝ)) ∧
    ((q.total L:ℝ) ≤ ((L.M q.base:ℝ)/q.J+2) * (∏ s : Fin q.depth, (((q.slotAt L s).S:ℝ)+1))^2 * V) := by
  let T := finmod (L.M q.base) (L.M_pos _) q.t
  let A (j : q.keep) (c : Bit) : ℝ := q.pre L j.val 0 c
  let M (s : Fin q.depth) (j : q.keep) (c e : Bit) : ℝ := q.block L s j.val c e
  let R (s : Fin q.depth) (j : q.keep) (c e : Bit) : ℝ := q.raw L s j.val c e
  let Gₗ (s : Fin q.depth) (v : Bit) : ℝ := lo (q.W L s).2.1 v
  let Hₗ (s : Fin q.depth) (d : Bit) : ℝ := lo (q.W L s).2.2.2 d
  let Gᵤ (s : Fin q.depth) (v : Bit) : ℝ := hi (q.W L s).2.1 v
  let Hᵤ (s : Fin q.depth) (d : Bit) : ℝ := hi (q.W L s).2.2.2 d
  have hA (j : q.keep) (c : Bit) : arcLo T q.J c ≤ A j c ∧ A j c ≤ arcHi T q.J c :=
    preCount_base_bounds L q.base q.J j.val.isLt _ _ _ c
  have hR (s : Fin q.depth) (j : q.keep) (c d : Bit) :
      guardKernel R Gₗ Hₗ s j c d ≤ M s j c d ∧ M s j c d ≤ guardKernel R Gᵤ Hᵤ s j c d := by
    dsimp only [guardKernel, R,Gₗ,Hₗ,Gᵤ,Hᵤ,M]; exact_mod_cast q.block_caps L s j.val c d
  have L₁ := le_pathSum_real (Path.inc (n:=q.depth)) A M (arcLo T q.J) Gₗ Hₗ R U
    (arcLo_nonneg T q.J) (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ _ _ => Nat.cast_nonneg _) (fun x y => (hA x y).1) (fun a b c d => (hR a b c d).1)
    (fun c z v => hlow (Path.inc c z) v)
  have U₁ := pathSum_le_real (Path.inc (n:=q.depth)) A M (arcHi T q.J) Gᵤ Hᵤ R V
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ _ _ => Nat.cast_nonneg _) (arcHi_nonneg T q.J)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) (fun x y => (hA x y).2)
    (fun a b c d => (hR a b c d).2) (fun c z v => hhigh (Path.inc c z) v)
  have hc1 (s : Fin q.depth) : ∑ d, Hₗ s d = ((q.slotAt L s).S:ℝ)-1 := by
    simp only [Hₗ,← Nat.cast_sum,sum_lo,Nat.cast_sub (q.slotAt L s).hS.le,Nat.cast_one]
  have hc2 (s : Fin q.depth) : ∑ d, Gₗ s d = ((q.slotAt L s).S:ℝ)-1 := by
    simp only [Gₗ,← Nat.cast_sum,sum_lo,Nat.cast_sub (q.slotAt L s).hS.le,Nat.cast_one]
  have hc3 (s : Fin q.depth) : ∑ d, Hᵤ s d = ((q.slotAt L s).S:ℝ)+1 := by simp only [Hᵤ,← Nat.cast_sum,sum_hi,Nat.cast_add,Nat.cast_one]
  have hc4 (s : Fin q.depth) : ∑ d, Gᵤ s d = ((q.slotAt L s).S:ℝ)+1 := by simp only [Gᵤ,← Nat.cast_sum,sum_hi,Nat.cast_add,Nat.cast_one]
  simp_rw [hc1,hc2] at L₁
  simp_rw [hc3,hc4,sum_arcHi] at U₁
  rw [total_as_paths]; change _ ≤ pathSum _ A M ∧ pathSum _ A M ≤ _
  constructor
  · apply le_trans _ L₁; rw [mul_assoc (∑ _, _) _ _,← sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_arcLo T q.J) (sq_nonneg _)) hU
  · convert U₁ using 1; ring

end WordQuery
end E66.Radix
