import Submission.Erdos713.CellKernel

/-! # Integration API for clean cells

Endpoint arguments `a,b` precede all auxiliary roles `u,v,x`. Clean cells
are injective on their five roles and have bounded codegree from the extra
center to either endpoint.
-/
namespace E713.Wedge
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev weight (D : SimpleGraph V) (a b u v x : V) := cell D a u b v x

def clean (D : SimpleGraph V) (K : ℕ) (a b u v x : V) : Prop :=
  a ≠ b ∧ u ≠ v ∧ x ≠ a ∧ x ≠ b ∧ cd D a x ≤ K ∧ cd D b x ≤ K

def cleanWeight (D : SimpleGraph V) (K : ℕ) (a b u v x : V) : ℝ :=
  if clean D K a b u v x then weight D a b u v x else 0

lemma cleanWeight_nonneg (D : SimpleGraph V) (K : ℕ) (a b u v x : V) :
    0 ≤ cleanWeight D K a b u v x := by unfold cleanWeight; split <;> simp [weight,cell_nonneg]

lemma cleanWeight_le_weight (D : SimpleGraph V) (K : ℕ) (a b u v x : V) :
    cleanWeight D K a b u v x ≤ weight D a b u v x := by unfold cleanWeight; split <;> simp [weight,cell_nonneg]

lemma clip_le_cleanWeight (D : SimpleGraph V) (T K J : ℕ) (a b u v x : V) :
    cellClip D T K J a u b v x ≤ cleanWeight D K a b u v x := by
  by_cases h : cellGood D T K J a u b v x
  · have hc : clean D K a b u v x := by unfold clean cellGood at *; tauto
    simp [h,hc,cellClip,cleanWeight]
  · simp [cellClip,h,cleanWeight_nonneg]

lemma cleanWeight_swap_ab (D : SimpleGraph V) (K : ℕ) (a b u v x : V) :
    cleanWeight D K a b u v x = cleanWeight D K b a u v x := by
  have h : clean D K a b u v x ↔ clean D K b a u v x := by unfold clean; tauto
  unfold cleanWeight; rw [h,weight,weight,cell_swap_ab]

lemma cleanWeight_swap_uv (D : SimpleGraph V) (K : ℕ) (a b u v x : V) :
    cleanWeight D K a b u v x = cleanWeight D K a b v u x := by
  have h : clean D K a b u v x ↔ clean D K a b v u x := by unfold clean; tauto
  unfold cleanWeight; rw [h,weight,weight,cell_swap_uv]

structure CellShape (D : SimpleGraph V) (K : ℕ) (a b u v x : V) : Prop where
  nodup : [a,b,u,v,x].Nodup
  au : D.Adj a u
  av : D.Adj a v
  bu : D.Adj b u
  bv : D.Adj b v
  xu : D.Adj x u
  xv : D.Adj x v
  ax : cd D a x ≤ K
  bx : cd D b x ≤ K

lemma shape_of_cleanWeight_pos (D : SimpleGraph V) {K : ℕ} {a b u v x : V}
    (h : 0 < cleanWeight D K a b u v x) : CellShape D K a b u v x := by
  unfold cleanWeight at h
  split at h
  · rename_i hg
    obtain ⟨hab,huv,hxa,hxb,hax,hbx⟩ := hg
    have hau : D.Adj a u := by by_contra hn; simp [weight,cell,ind_eq_zero D hn] at h
    have hbu : D.Adj b u := by
      by_contra hn; have hn' : ¬ D.Adj u b := fun h => hn h.symm
      simp [weight,cell,ind_eq_zero D hn'] at h
    have hv : v ∈ common D a b := by
      by_contra hn; simp only [weight,cell, show blend D a b v = 0 from if_neg hn, mul_zero,zero_mul,lt_self_iff_false] at h
    have hx : x ∈ common D u v := by
      by_contra hn; simp only [weight,cell, show blend D u v x = 0 from if_neg hn, mul_zero,lt_self_iff_false] at h
    obtain ⟨hav,hbv⟩ := mem_common.mp hv
    obtain ⟨hux,hvx⟩ := mem_common.mp hx
    exact ⟨by simp [hab,hau.ne,hav.ne,Ne.symm hxa,hbu.ne,hbv.ne,Ne.symm hxb,huv,hux.ne,hvx.ne],
      hau,hav,hbu,hbv,hux.symm,hvx.symm,hax,hbx⟩
  · linarith

lemma clean_base_marginal (D : SimpleGraph V) (K : ℕ) (a b u : V) :
    (∑ v, ∑ x, cleanWeight D K a b u v x) ≤ ind D a u * ind D u b := by
  rw [← cell_marginal]; gcongr with v _ x _; exact cleanWeight_le_weight ..

lemma clean_center_marginal (D : SimpleGraph V) (K : ℕ) (a u x : V) :
    (∑ b, ∑ v, cleanWeight D K a b u v x) ≤ ind D a u * ind D u x * K := by
  by_cases hc : cd D a x ≤ K
  · calc
      _ ≤ ∑ b, ∑ v, cell D a u b v x := by gcongr with b _ v _; exact cleanWeight_le_weight ..
      _ ≤ ind D a u * ind D u x * cd D a x := cell_center_marginal ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (mul_nonneg (ind_nonneg ..) (ind_nonneg ..))
  · have hn (b v) : ¬clean D K a b u v x := fun h => hc h.2.2.2.2.1
    simp only [cleanWeight, hn, if_false, sum_const_zero]
    exact mul_nonneg (mul_nonneg (ind_nonneg ..) (ind_nonneg ..)) (Nat.cast_nonneg _)

/-- Endpoint pair marginal, without a degree normalization. -/
def cleanPair (D : SimpleGraph V) (K : ℕ) (a b : V) : ℝ := ∑ u, ∑ v, ∑ x, cleanWeight D K a b u v x

lemma cleanPair_prod (D : SimpleGraph V) (K : ℕ) (a b : V) :
    (∑ l : V × V × V, cleanWeight D K a b l.1 l.2.1 l.2.2) = cleanPair D K a b := by
  simp [Fintype.sum_prod_type,cleanPair]

lemma cleanPair_le_cd (D : SimpleGraph V) (K : ℕ) (a b : V) : cleanPair D K a b ≤ cd D a b := by
  rw [←sum_base_mid]
  exact sum_le_sum fun u _ => clean_base_marginal D K a b u

lemma cleanPair_nonneg (D : SimpleGraph V) (K : ℕ) (a b : V) : 0 ≤ cleanPair D K a b :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => sum_nonneg fun x _ => cleanWeight_nonneg D K a b u v x

lemma cleanPair_swap (D : SimpleGraph V) (K : ℕ) (a b : V) : cleanPair D K a b = cleanPair D K b a := by
  unfold cleanPair; simp_rw [cleanWeight_swap_ab D K a b]

lemma cleanPair_norm_le (D : SimpleGraph V) (K : ℕ) (σ : ℝ) (a b : V) :
    cleanPair D K a b / σ^2 ≤ ∑ u, (ind D a u / σ) * (ind D u b / σ) := by
  simpa only [←mul_div_mul_comm, ←sq, ←Finset.sum_div, ←sum_base_mid, base] using
    (div_le_div_of_nonneg_right (cleanPair_le_cd D K a b) (sq_nonneg σ))

/-- Total mass of the clean endpoint marginal. -/
def cleanMass (D : SimpleGraph V) (K : ℕ) : ℝ := ∑ a, ∑ b, cleanPair D K a b

lemma clipMass_le_cleanMass (D : SimpleGraph V) (T K J : ℕ) : clipMass D T K J ≤ cleanMass D K := by
  unfold cleanMass clipMass cleanPair
  apply sum_le_sum; intro a _
  rw [sum_comm (f := fun u b => ∑ v, ∑ x, cellClip D T K J a u b v x)]
  gcongr with b _ u _ v _ x _
  exact clip_le_cleanWeight ..

lemma global_clean_loss (D : SimpleGraph V) {r K J : ℕ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) :
    wedgeMass D - cleanMass D K ≤
      ((2 * D.edgeFinset.card * (1+r+r*J) : ℕ) : ℝ) +
        (Fintype.card V : ℝ)^2 + wedgeMass D * centerFrac r J := by
  have h := global_clip_loss (T := 0) (J := J) D H hK
  simp only [Nat.cast_zero, zero_add, mul_one] at h
  linarith only [h,clipMass_le_cleanMass D 0 K J]

lemma wedgeMass_le (D : SimpleGraph V) {Δ : ℝ} (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) :
    wedgeMass D ≤ Fintype.card V * Δ^2 := by
  rw [wedgeMass_eq]
  calc
    _ ≤ ∑ _u : V, Δ^2 := sum_le_sum (fun u _ => pow_le_pow_left₀ (by positivity) (hΔ u) _)
    _ = _ := by simp

lemma twice_edges_le (D : SimpleGraph V) {Δ : ℝ} (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) :
    ((2 * D.edgeFinset.card : ℕ) : ℝ) ≤ Fintype.card V * Δ := by
  rw [← D.sum_degrees_eq_twice_card_edges, Nat.cast_sum]
  simpa using (sum_le_sum (s := univ) fun u _ => hΔ u)

lemma normal_clean_loss [Nonempty V] (D : SimpleGraph V) {r K J : ℕ} {Δ : ℝ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) (hpos : 0 < Δ) :
    (wedgeMass D - cleanMass D K) / ((Fintype.card V : ℝ) * Δ^2) ≤
      ((1 + r + r*J : ℕ) : ℝ) / Δ + Fintype.card V / Δ^2 + centerFrac r J := by
  have hn : (0:ℝ) < Fintype.card V := by positivity
  rw [div_le_iff₀ (mul_pos hn (sq_pos_of_pos hpos))]
  calc
    _ ≤ ((2 * D.edgeFinset.card * (1+r+r*J) : ℕ) : ℝ) +
        (Fintype.card V : ℝ)^2 + wedgeMass D * centerFrac r J := global_clean_loss D H hK
    _ ≤ (Fintype.card V * Δ) * ((1+r+r*J : ℕ) : ℝ) +
        (Fintype.card V : ℝ)^2 + (Fintype.card V * Δ^2) * centerFrac r J := by
      rw [Nat.cast_mul]
      apply add_le_add
      · apply add_le_add_left
        exact mul_le_mul_of_nonneg_right (twice_edges_le D hΔ) (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_right (wedgeMass_le D hΔ) (centerFrac_nonneg ..)
    _ = _ := by field_simp [hpos.ne']

/-- Reorder records by choosing either pin side and either base wing. -/
def cardOrder (A U : Bool) (a b u v x : V) : V × V × V × V × V :=
  (if A then b else a, if A then a else b,
   if U then v else u, if U then u else v, x)

lemma cleanWeight_order (D : SimpleGraph V) (K : ℕ) (A U : Bool) (a b u v x : V) :
    (let o := cardOrder A U a b u v x
    cleanWeight D K o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) =
      cleanWeight D K a b u v x := by
  cases A <;> cases U <;> simp only [cardOrder, Bool.false_eq_true,if_true,if_false]
  · exact cleanWeight_swap_uv ..
  · exact cleanWeight_swap_ab ..
  · rw [cleanWeight_swap_uv,cleanWeight_swap_ab]

/-- An adjacency transition with uniform normalization; totalized at zero. -/
def adjWeight (D : SimpleGraph V) (Δ : ℝ) (a u : V) : ℝ := ind D a u / Δ

/-- The proposed degree-normalized triple-record cell kernel. -/
def recordWt (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (a b : V) (l : V × V × V) : ℝ :=
  cleanWeight D K a b l.1 l.2.1 l.2.2 / Δ^2

def recordPair (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (a b : V) : ℝ :=
  ∑ l, recordWt D K Δ a b l

lemma recordPair_eq (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (a b : V) :
    recordPair D K Δ a b = cleanPair D K a b / Δ^2 := by simp only [recordPair,recordWt,←sum_div,cleanPair_prod]

lemma recordPair_le (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (a b : V) :
    recordPair D K Δ a b ≤ ∑ u, adjWeight D Δ a u * adjWeight D Δ u b := by
  rw [recordPair_eq]; exact cleanPair_norm_le ..

lemma pin_marginal (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (A U : Bool) (a u x : V) :
    (∑ b, ∑ v, (let o := cardOrder A U a b u v x
      recordWt D K Δ o.1 o.2.1 (o.2.2.1,o.2.2.2.1,o.2.2.2.2))) ≤
      K * adjWeight D Δ a u * adjWeight D Δ u x := by
  change (∑ b, ∑ v,
    (let o := cardOrder A U a b u v x
     cleanWeight D K o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) / Δ^2) ≤ _
  simp only [cleanWeight_order, ←sum_div]
  calc
    _ ≤ (ind D a u * ind D u x * K) / Δ^2 := div_le_div_of_nonneg_right (clean_center_marginal ..) (sq_nonneg _)
    _ = _ := by unfold adjWeight; simp only [div_eq_mul_inv, sq]; ring

end
end E713.Wedge
