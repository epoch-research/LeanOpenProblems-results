import Submission.Erdos713.WedgeCounts

/-! # Local cell kernel

Starting from a walk `a-u-b`, resample a common neighbor `v` of `a,b`, then
resample a common neighbor `x` of `u,v`. This gives the five-vertex cell
`a,u,b,v,x`. All weights are unnormalized, so counting measures and clipped
marginals can be composed directly.
-/
namespace E713.Wedge

open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def ind (D : SimpleGraph V) (a b : V) : ℝ := if D.Adj a b then 1 else 0

lemma ind_comm (D : SimpleGraph V) (a b : V) : ind D a b = ind D b a := by
  simp [ind, D.adj_comm a b]

lemma ind_nonneg (D : SimpleGraph V) (a b : V) : 0 ≤ ind D a b := by
  unfold ind; split <;> norm_num

lemma ind_le_one (D : SimpleGraph V) (a b : V) : ind D a b ≤ 1 := by
  unfold ind; split <;> norm_num

lemma ind_eq_one (D : SimpleGraph V) {a b : V} (h : D.Adj a b) : ind D a b = 1 := if_pos h
lemma ind_eq_zero (D : SimpleGraph V) {a b : V} (h : ¬ D.Adj a b) : ind D a b = 0 := if_neg h

variable [Fintype V]

abbrev cd (D : SimpleGraph V) (a b : V) : ℕ := (common D a b).card

lemma cd_comm (D : SimpleGraph V) (a b : V) : cd D a b = cd D b a := congrArg card (common_comm ..)

lemma sum_ind (D : SimpleGraph V) (a : V) : ∑ b, ind D a b = D.degree a := by
  simp only [ind, sum_boole]
  congr 1
  rw [← D.card_neighborFinset_eq_degree]
  congr 1
  ext b
  simp

/-- Uniform law on common neighbors, zero if no common neighbor exists. -/
def blend (D : SimpleGraph V) (a b v : V) : ℝ :=
  if v ∈ common D a b then (cd D a b : ℝ)⁻¹ else 0

lemma blend_nonneg (D : SimpleGraph V) (a b v : V) : 0 ≤ blend D a b v := by
  dsimp [blend]; split <;> positivity

lemma blend_comm (D : SimpleGraph V) (a b v : V) : blend D a b v = blend D b a v := by
  unfold blend cd; rw [common_comm D a b]

lemma sum_blend (D : SimpleGraph V) (a b : V) :
    (∑ v, blend D a b v) = if cd D a b = 0 then 0 else 1 := by
  have hsum : (∑ v, blend D a b v) = cd D a b * ((cd D a b : ℝ)⁻¹) := by
    simp only [blend, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, cd]
  rw [hsum]
  by_cases h : cd D a b = 0 <;> simp [h]

lemma sum_blend_of_mem (D : SimpleGraph V) {a b v : V} (hv : v ∈ common D a b) :
    (∑ z, blend D a b z) = 1 := by
  rw [sum_blend, if_neg (Nat.ne_zero_of_lt (card_pos.mpr ⟨v,hv⟩))]

lemma sum_blend_le_one (D : SimpleGraph V) (a b : V) : (∑ z, blend D a b z) ≤ 1 := by
  rw [sum_blend]; split <;> norm_num

lemma blend_le_one (D : SimpleGraph V) (a b v : V) : blend D a b v ≤ 1 := by
  apply le_trans _ (sum_blend_le_one D a b)
  exact single_le_sum (fun z _ => blend_nonneg D a b z) (mem_univ v)

lemma blend_eq (D : SimpleGraph V) (a b v : V) :
    blend D a b v = ind D a v * ind D b v * ((cd D a b : ℝ)⁻¹) := by
  unfold blend ind; simp only [mem_common]
  by_cases ha : D.Adj a v <;> by_cases hb : D.Adj b v <;> simp [ha,hb]

/-- Native unnormalized cell kernel. -/
def cell (D : SimpleGraph V) (a u b v x : V) : ℝ :=
  ind D a u * ind D u b * blend D a b v * blend D u v x

lemma cell_nonneg (D : SimpleGraph V) (a u b v x : V) : 0 ≤ cell D a u b v x := by
  unfold cell
  exact mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg ..) (ind_nonneg ..)) (blend_nonneg ..)) (blend_nonneg ..)

lemma cell_swap_ab (D : SimpleGraph V) (a u b v x : V) :
    cell D a u b v x = cell D b u a v x := by
  rw [cell,cell,blend_comm D a b,ind_comm D u b,ind_comm D a u]
  ring

lemma cell_swap_uv (D : SimpleGraph V) (a u b v x : V) :
    cell D a u b v x = cell D a v b u x := by
  simp only [cell,blend_eq]
  rw [ind_comm D u b,ind_comm D v b,cd_comm D u v]
  ring

lemma sum_cell_x (D : SimpleGraph V) (a u b v : V) :
    (∑ x, cell D a u b v x) = ind D a u * ind D u b * blend D a b v := by
  simp only [cell, ← Finset.mul_sum]
  by_cases hau : D.Adj a u
  · by_cases hb : v ∈ common D a b
    · rw [sum_blend_of_mem D (mem_common.mpr ⟨hau.symm,(mem_common.mp hb).1.symm⟩ : a ∈ common D u v), mul_one]
    · simp [blend,hb]
  · simp [ind_eq_zero D hau]

lemma cell_marginal (D : SimpleGraph V) (a u b : V) :
    (∑ v, ∑ x, cell D a u b v x) = ind D a u * ind D u b := by
  simp only [sum_cell_x, ← Finset.mul_sum]
  by_cases hau : D.Adj a u <;> by_cases hub : D.Adj u b
  · rw [sum_blend_of_mem D (mem_common.mpr ⟨hau,hub.symm⟩ : u ∈ common D a b), mul_one]
  all_goals simp_all [ind]

/-- Logical endpoint codegrees range from `T` through `K`, and the middle
    codegree is strictly larger than `J`. -/
def cellGood (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) : Prop :=
  a ≠ b ∧ u ≠ v ∧ T ≤ cd D a b ∧ cd D a b ≤ K ∧ J < cd D u v ∧
  x ≠ a ∧ x ≠ b ∧ cd D a x ≤ K ∧ cd D b x ≤ K

/-- Clipped cell kernel. -/
def cellClip (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) : ℝ :=
  if cellGood D T K J a u b v x then cell D a u b v x else 0

lemma cellClip_nonneg (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) :
    0 ≤ cellClip D T K J a u b v x := by unfold cellClip; split <;> simp [cell_nonneg]

lemma cellClip_le (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) :
    cellClip D T K J a u b v x ≤ cell D a u b v x := by unfold cellClip; split <;> simp [cell_nonneg]

lemma cellGood_swap_ab (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) :
    cellGood D T K J a u b v x ↔ cellGood D T K J b u a v x := by
  simp only [cellGood,cd_comm D a b]; tauto

lemma cellGood_swap_uv (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) :
    cellGood D T K J a u b v x ↔ cellGood D T K J a v b u x := by
  simp only [cellGood,cd_comm D u v]; tauto

lemma cellClip_swap_ab (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) :
    cellClip D T K J a u b v x = cellClip D T K J b u a v x := by
  unfold cellClip; rw [cellGood_swap_ab,cell_swap_ab]

lemma cellClip_swap_uv (D : SimpleGraph V) (T K J : ℕ) (a u b v x : V) :
    cellClip D T K J a u b v x = cellClip D T K J a v b u x := by
  unfold cellClip; rw [cellGood_swap_uv,cell_swap_uv]

lemma cell_le_center_bridge (D : SimpleGraph V) (a u b v x : V) :
    cell D a u b v x ≤ ind D a u * ind D u x *
      (if v ∈ common D a x then blend D u v b else 0) := by
  by_cases hau : D.Adj a u <;> by_cases hub : D.Adj u b <;>
    by_cases hav : D.Adj a v <;> by_cases hbv : D.Adj b v <;>
    by_cases hux : D.Adj u x <;> by_cases hvx : D.Adj v x
  all_goals simp_all [cell,ind,blend, D.adj_comm x v, D.adj_comm v b]
  apply mul_le_of_le_one_left (by positivity)
  simpa [blend,hav,hbv] using blend_le_one D a b v

lemma cell_center_marginal (D : SimpleGraph V) (a u x : V) :
    (∑ b, ∑ v, cell D a u b v x) ≤ ind D a u * ind D u x * cd D a x := by
  have hw := mul_nonneg (ind_nonneg D a u) (ind_nonneg D u x)
  calc
    _ = ∑ v, ∑ b, cell D a u b v x := sum_comm
    _ ≤ ∑ v, ∑ b, ind D a u * ind D u x *
        (if v ∈ common D a x then blend D u v b else 0) := by
      gcongr with v _ b _; exact cell_le_center_bridge ..
    _ ≤ ∑ v, ind D a u * ind D u x * (if v ∈ common D a x then 1 else 0) := by
      refine sum_le_sum (fun v _ => ?_)
      by_cases hv : v ∈ common D a x
      · simp only [hv, if_true, ← Finset.mul_sum, mul_one]
        simpa using mul_le_mul_of_nonneg_left (sum_blend_le_one D u v) hw
      · simp [hv]
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [sum_boole, filter_mem_eq_inter, univ_inter, cd]

lemma clip_base_marginal (D : SimpleGraph V) (T K J : ℕ) (a u b : V) :
    (∑ v, ∑ x, cellClip D T K J a u b v x) ≤ ind D a u * ind D u b := by
  rw [← cell_marginal]
  gcongr with v _ x _; exact cellClip_le ..

lemma clip_center_marginal (D : SimpleGraph V) (T K J : ℕ) (a u x : V) :
    (∑ b, ∑ v, cellClip D T K J a u b v x) ≤ ind D a u * ind D u x * K := by
  by_cases h : cd D a x ≤ K
  · calc
      _ ≤ ∑ b, ∑ v, cell D a u b v x := by gcongr with b _ v _; exact cellClip_le ..
      _ ≤ ind D a u * ind D u x * cd D a x := cell_center_marginal ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (mul_nonneg (ind_nonneg ..) (ind_nonneg ..))
  · have hz : ∀ b v, ¬cellGood D T K J a u b v x := fun b v H => h H.2.2.2.2.2.2.2.1
    simp only [cellClip,hz,if_false,sum_const_zero]
    exact mul_nonneg (mul_nonneg (ind_nonneg ..) (ind_nonneg ..)) (Nat.cast_nonneg _)

/-- Fraction of the possible centers that may be lost on a good diagonal. -/
def centerFrac (r J : ℕ) : ℝ := ((2 * (r+1) : ℕ) : ℝ) / ((J+1 : ℕ) : ℝ)

lemma centerFrac_nonneg (r J : ℕ) : 0 ≤ centerFrac r J := by unfold centerFrac; positivity

lemma sum_miss_blend (D : SimpleGraph V) (u v : V) (S : Finset V) :
    (∑ x, if x ∈ S then 0 else blend D u v x) = ((common D u v \ S).card : ℝ) / cd D u v := by
  have h (x : V) : (if x ∈ S then 0 else blend D u v x) =
      if x ∈ common D u v \ S then (cd D u v : ℝ)⁻¹ else 0 := by
    by_cases hs : x ∈ S <;> by_cases hc : x ∈ common D u v <;>
      simp only [blend, mem_sdiff, hs, hc, and_true, and_false,
        not_true_eq_false, not_false_eq_true, if_true, if_false]
  simp only [h, ←sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

lemma miss_centers_le (D : SimpleGraph V) {r K J : ℕ}
    (H : HasBoundedCovers D r) (hK : r + 1 ≤ K) {a u b v : V}
    (hau : D.Adj a u) (hbu : D.Adj b u) (hJ : J < cd D u v) :
    (∑ x, if x ∈ Centers D a u b v K ∅ then 0 else blend D u v x) ≤ centerFrac r J := by
  rw [sum_miss_blend]
  have h := center_loss (v := v) D H hK hau hbu ∅
  simp only [card_empty, Nat.add_zero] at h
  apply div_le_div₀ (by positivity) (by exact_mod_cast h) (by positivity)
  exact_mod_cast (Nat.succ_le_iff.mpr hJ)

lemma clip_center_loss_row (D : SimpleGraph V) {T K J r : ℕ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) {a u b v : V}
    (hau : D.Adj a u) (hub : D.Adj u b) (hne : a ≠ b) (hvu : u ≠ v)
    (hlo : T ≤ cd D a b) (hhi : cd D a b ≤ K) (hJ : J < cd D u v) :
    (∑ x, (cell D a u b v x - cellClip D T K J a u b v x)) ≤
      blend D a b v * centerFrac r J := by
  have hp (x : V) : cell D a u b v x - cellClip D T K J a u b v x = blend D a b v *
      (if x ∈ Centers D a u b v K ∅ then 0 else blend D u v x) := by
    have he : x ∈ Centers D a u b v K ∅ ↔ x ∈ common D u v ∧ cellGood D T K J a u b v x := by
      simp only [Centers,mem_filter,notMem_empty,cellGood]
      tauto
    by_cases hg : cellGood D T K J a u b v x
    · rw [cellClip,if_pos hg,sub_self]
      by_cases hm : x ∈ common D u v
      · rw [if_pos (he.mpr ⟨hm,hg⟩), mul_zero]
      · simp [blend,hm]
    · rw [cellClip, if_neg hg, sub_zero, if_neg (fun ha => hg (he.mp ha).2)]
      simp only [cell,ind_eq_one D hau,ind_eq_one D hub,one_mul]
  simp only [hp, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (miss_centers_le D H hK hau hub.symm hJ) (blend_nonneg ..)

lemma sum_clip_nonneg (D : SimpleGraph V) (T K J : ℕ) (a u b : V) :
    0 ≤ ∑ v, ∑ x, cellClip D T K J a u b v x :=
  sum_nonneg fun _v _ => sum_nonneg fun _x _ => cellClip_nonneg ..

lemma clean_base_loss_le (D : SimpleGraph V) {r T K J : ℕ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) {a u b : V}
    (hau : D.Adj a u) (hub : D.Adj u b) (hnD : b ∉ DirtyEnd D a u K J) (hlo : T ≤ cd D a b) :
    1 - (∑ v, ∑ x, cellClip D T K J a u b v x) ≤ (cd D a b : ℝ)⁻¹ + centerFrac r J := by
  have hDu : ¬ (b = a ∨ K < cd D a b ∨ ∃ v ∈ common D a b, v ≠ u ∧ cd D u v ≤ J) :=
    fun hc => hnD (mem_filter.mpr ⟨(D.mem_neighborFinset ..).mpr hub,hc⟩)
  have hne : a ≠ b := fun h => hDu (Or.inl h.symm)
  have hhi : cd D a b ≤ K := not_lt.mp (fun h => hDu (Or.inr (Or.inl h)))
  have huv : u ∈ common D a b := mem_common.mpr ⟨hau,hub.symm⟩
  have hj {v : V} (h : v ∈ common D a b) (hne : v ≠ u) : J < cd D u v :=
    lt_of_not_ge (fun hh => hDu (Or.inr (Or.inr ⟨v,h,hne,hh⟩)))
  have rowbound (v : V) : (∑ x, (cell D a u b v x - cellClip D T K J a u b v x)) ≤
      (if v = u then (cd D a b : ℝ)⁻¹ else 0) + blend D a b v * centerFrac r J := by
    by_cases he : v = u
    · subst v
      simp only [if_true, sum_sub_distrib, sum_cell_x, ind_eq_one D hau, ind_eq_one D hub, one_mul]
      have hnn := sum_nonneg (s := univ) fun x _ => cellClip_nonneg D T K J a u b u x
      rw [show blend D a b u = (cd D a b : ℝ)⁻¹ from if_pos huv]
      have := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (cd D a b) : (0:ℝ) ≤ _)) (centerFrac_nonneg r J)
      linarith
    · simp only [he,if_false,zero_add]
      by_cases h : v ∈ common D a b
      · exact clip_center_loss_row D H hK hau hub hne (Ne.symm he) hlo hhi (hj h he)
      · simp only [sum_sub_distrib, sum_cell_x, show blend D a b v = 0 from if_neg h,
          mul_zero,zero_mul,zero_sub,neg_nonpos]
        exact sum_nonneg fun x _ => cellClip_nonneg ..
  have htotal := sum_le_sum (s := univ) fun v _ => rowbound v
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
    ← Finset.sum_mul, sum_blend_of_mem D huv, one_mul,
    cell_marginal, ind_eq_one D hau, ind_eq_one D hub] at htotal
  simpa using htotal

/-- Unweighted ordered two-walk indicator. -/
def base (D : SimpleGraph V) (a u b : V) : ℝ := ind D a u * ind D u b

omit [Fintype V] in
lemma base_nonneg (D : SimpleGraph V) (a u b : V) : 0 ≤ base D a u b :=
  mul_nonneg (ind_nonneg ..) (ind_nonneg ..)

lemma base_eq (D : SimpleGraph V) (a u b : V) :
    base D a u b = if u ∈ common D a b then 1 else 0 := by
  unfold base ind; simp only [mem_common]
  by_cases ha : D.Adj a u <;> by_cases hb : D.Adj u b <;> simp [ha,hb, D.adj_comm b u]

lemma sum_base_mid (D : SimpleGraph V) (a b : V) :
    (∑ u, base D a u b) = cd D a b := by
  simp only [base_eq, sum_boole, filter_mem_eq_inter, univ_inter, cd]

lemma base_loss_le (D : SimpleGraph V) {r T K J : ℕ} (H : HasBoundedCovers D r)
    (hK : r+1 ≤ K) (a u b : V) :
    base D a u b - (∑ v, ∑ x, cellClip D T K J a u b v x) ≤
      (if D.Adj a u then (if b ∈ DirtyEnd D a u K J then 1 else 0) else 0) +
      (if cd D a b < T then base D a u b else 0) +
      base D a u b * (cd D a b : ℝ)⁻¹ + base D a u b * centerFrac r J := by
  have hnn := sum_clip_nonneg D T K J a u b
  have hni : 0 ≤ (cd D a b : ℝ)⁻¹ := by positivity
  have hnf := centerFrac_nonneg r J
  by_cases hau : D.Adj a u
  · simp only [hau, if_true]
    by_cases hub : D.Adj u b
    · simp only [base,ind_eq_one D hau, ind_eq_one D hub, one_mul]
      by_cases hD : b ∈ DirtyEnd D a u K J
      · simp only [hD, if_true]; split <;> linarith
      · simp only [hD, if_false,zero_add]
        by_cases hc : cd D a b < T
        · simp only [hc, if_true]; linarith
        · simp only [hc, if_false,zero_add]
          exact clean_base_loss_le D H hK hau hub hD (le_of_not_gt hc)
    · simp only [base, ind_eq_zero D hub, mul_zero, ite_self, zero_mul, add_zero,zero_sub]
      split <;> linarith
  · simp only [hau, if_false,base,ind_eq_zero D hau,zero_mul, ite_self, add_zero, zero_sub,neg_nonpos]
    exact hnn

/-- Sum over all ordered base wedges, including non-walks with zero weight. -/
def wedgeMass (D : SimpleGraph V) : ℝ := ∑ a, ∑ u, ∑ b, base D a u b

def clipMass (D : SimpleGraph V) (T K J : ℕ) : ℝ :=
  ∑ a, ∑ u, ∑ b, ∑ v, ∑ x, cellClip D T K J a u b v x

lemma wedgeMass_eq (D : SimpleGraph V) : wedgeMass D = ∑ u, (D.degree u : ℝ)^2 := by
  unfold wedgeMass
  rw [sum_comm]
  congr 1
  ext u
  simp_rw [base, ← Finset.mul_sum, sum_ind, ← Finset.sum_mul, ind_comm D _ u, sum_ind, sq]

lemma sum_dirty_real (D : SimpleGraph V) (K J : ℕ) :
    (∑ a, ∑ u, ∑ b, (if D.Adj a u then (if b ∈ DirtyEnd D a u K J then (1:ℝ) else 0) else 0)) =
      ((∑ a, ∑ u ∈ D.neighborFinset a, (DirtyEnd D a u K J).card : ℕ) : ℝ) := by
  push_cast
  apply sum_congr rfl
  intro a _
  have hA : (univ.filter (D.Adj a)) = D.neighborFinset a := by ext; simp
  rw [← hA, sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hau : D.Adj a u <;>
    simp only [hau, if_true, if_false, sum_boole,filter_mem_eq_inter,univ_inter, sum_const_zero]

lemma sum_small_base (D : SimpleGraph V) (T : ℕ) :
    (∑ a, ∑ u, ∑ b, if cd D a b < T then base D a u b else 0) ≤
      (Fintype.card V : ℝ)^2 * T := by
  calc
    _ = ∑ a, ∑ b, ∑ u, if cd D a b < T then base D a u b else 0 :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _a : V, ∑ _b : V, (T:ℝ) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases h : cd D a b < T
      · simpa [h,sum_base_mid] using (show (cd D a b : ℝ) ≤ T by exact_mod_cast h.le)
      · simp [h]
    _ = _ := by simp [sq, mul_assoc]

lemma sum_repeat_base (D : SimpleGraph V) :
    (∑ a, ∑ u, ∑ b, base D a u b * (cd D a b : ℝ)⁻¹) ≤ (Fintype.card V : ℝ)^2 := by
  calc
    _ = ∑ a, ∑ b, ∑ u, base D a u b * (cd D a b : ℝ)⁻¹ := sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _a : V, ∑ _b : V, (1:ℝ) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [←Finset.sum_mul, sum_base_mid]
      by_cases h : cd D a b = 0 <;> simp [h]
    _ = _ := by simp [sq]

/-- Quantitative global clipping estimate. The first term counts defective
    wedges by the link covers, the second handles a small codegree or a
    repeated middle vertex, and the third pays for lightness of the center. -/
lemma global_clip_loss (D : SimpleGraph V) {r T K J : ℕ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) :
    wedgeMass D - clipMass D T K J ≤
      ((2 * D.edgeFinset.card * (1+r+r*J) : ℕ) : ℝ) +
      (Fintype.card V : ℝ)^2 * ((T:ℝ)+1) + wedgeMass D * centerFrac r J := by
  have hw := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun b _ => base_loss_le (T := T) (J := J) D H hK a u b
  simp only [sum_sub_distrib, sum_add_distrib, sum_dirty_real, ← Finset.sum_mul] at hw
  have hD : ((∑ a, ∑ u ∈ D.neighborFinset a, (DirtyEnd D a u K J).card : ℕ) : ℝ) ≤
      ((2 * D.edgeFinset.card * (1+r+r*J) : ℕ) : ℝ) := by
    exact_mod_cast global_dirty D H hK
  unfold wedgeMass clipMass
  linarith only [hw,hD,sum_small_base D T,sum_repeat_base D]

end
end E713.Wedge
