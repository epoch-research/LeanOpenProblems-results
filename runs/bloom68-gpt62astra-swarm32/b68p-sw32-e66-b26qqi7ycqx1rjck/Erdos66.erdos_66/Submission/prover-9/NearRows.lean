import Submission.Chart
import Submission.MaskRows

/-! # The near row as a finite loop-free weighted graph

A single *stage-wide* finite vertex set suffices for every target in the stage. The
near row uses two successive stages for the summands. At vertices of this graph the
truncated row multiplicities are identically the full physical fiber multiplicities,
which are what the slot digit DP computes. Upper-triangle aggregation removes loops
and opposite orientations without changing the Bernoulli vertex activations.
-/
namespace Erdos66.NearRows
open Finset Roll ChartRows
noncomputable section

/-- Both operands must be at least `place (k-1)`. -/
def D (c : Chart) (k n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun ab => c.place (k-1) ≤ ab.1 ∧ c.place (k-1) ≤ ab.2

lemma mem_D {c : Chart} {k n : ℕ} {ab : ℕ × ℕ} : ab ∈ D c k n ↔
    ab.1 + ab.2 = n ∧ c.place (k-1) ≤ ab.1 ∧ c.place (k-1) ≤ ab.2 := by
  simp [D]

/-- All keys possibly incident to any near row in target stage `k`. -/
def V (c : Chart) (k : ℕ) : Finset Key :=
  (Ico (c.place (k-1)) (c.place (k+1))).biUnion (fun a => (c.key a).toFinset)

lemma mem_V {c : Chart} {k : ℕ} {v : Key} : v ∈ V c k ↔
    ∃ a, c.place (k-1) ≤ a ∧ a < c.place (k+1) ∧ c.inFiber v a := by
  simp [V, Chart.inFiber, Option.mem_def, and_assoc]

lemma key_place {c : Chart} {a : ℕ} {v : Key} (h : c.inFiber v a) :
    c.place v.i ≤ a ∧ a < c.place (v.i + 1) := by
  rw [← c.stage_of_mem_fiber h]
  exact ⟨c.place_stage_le (c.key_eq_some.mp h).1.1, c.lt_place_succ_stage _⟩

lemma mem_V_stage {c : Chart} {k : ℕ} {v : Key} (hv : v ∈ V c k) : k-1 ≤ v.i ∧ v.i ≤ k := by
  obtain ⟨a, h₁, h₂, h⟩ := mem_V.mp hv
  obtain ⟨hv₁,hv₂⟩ := key_place h
  have hl : k - 1 < v.i + 1 := c.strictMono_place.lt_iff_lt.mp (h₁.trans_lt hv₂)
  have hu : v.i < k + 1 := c.strictMono_place.lt_iff_lt.mp (hv₁.trans_lt h₂)
  omega

lemma cover_D {c : Chart} {k n : ℕ} (hn : n < c.place (k+1)) {ab : ℕ × ℕ} (hab : ab ∈ D c k n) :
    Mask.Covers (V c k) (c.key ab.1) ∧ Mask.Covers (V c k) (c.key ab.2) := by
  obtain ⟨hsum, h₁, h₂⟩ := mem_D.mp hab
  constructor
  · exact fun _ h => mem_V.mpr ⟨ab.1,h₁,by omega,h⟩
  · exact fun _ h => mem_V.mpr ⟨ab.2,h₂,by omega,h⟩

/-- Ordered fiber multiplicity, before aggregating the two orientations. -/
def W (c : Chart) (k n : ℕ) (u v : Key) : ℕ := Mask.edge c.key (D c k n) u v

theorem W_symmetric (c : Chart) (k n : ℕ) (u v : Key) : W c k n u v = W c k n v u := by
  simp only [W, Mask.edge]
  apply card_nbij' Prod.swap Prod.swap
  · rintro ⟨a,b⟩ h
    simp only [mem_coe, mem_filter, mem_D] at h ⊢
    exact ⟨⟨(Nat.add_comm ..).trans h.1.1,h.1.2.2,h.1.2.1⟩, h.2.2, h.2.1⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_coe, mem_filter, mem_D] at h ⊢
    exact ⟨⟨(Nat.add_comm ..).trans h.1.1,h.1.2.2,h.1.2.1⟩, h.2.2, h.2.1⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem W_eq_full_of_stage {c : Chart} {k : ℕ} {u v : Key} (hu : k-1 ≤ u.i) (hv : k-1 ≤ v.i) (n : ℕ) :
    W c k n u v = Mask.edge c.key (antidiagonal n) u v := by
  simp only [W, Mask.edge, D, filter_filter]
  congr 1
  ext ab
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro ⟨hn,ha,hb⟩
    exact ⟨hn,⟨(c.strictMono_place.monotone hu).trans (key_place ha).1,
      (c.strictMono_place.monotone hv).trans (key_place hb).1⟩, ha, hb⟩

/-- The DP may always use the full fiber row on vertices of the near graph, including loops. -/
theorem W_eq_full {c : Chart} {k : ℕ} {u v : Key} (hu : u ∈ V c k) (hv : v ∈ V c k) (n : ℕ) :
    W c k n u v = Mask.edge c.key (antidiagonal n) u v :=
  W_eq_full_of_stage (mem_V_stage hu).1 (mem_V_stage hv).1 n

theorem W_pos_vertices {c : Chart} {k n : ℕ} {u v : Key} (hn : n < c.place (k+1)) (h : 0 < W c k n u v) :
    u ∈ V c k ∧ v ∈ V c k := by
  unfold W Mask.edge at h
  obtain ⟨ab,hab⟩ := card_pos.mp h
  simp only [mem_filter] at hab
  obtain ⟨hD, ha, hb⟩ := hab
  exact ⟨(cover_D hn hD).1 u ha,(cover_D hn hD).2 v hb⟩

/-- Relates the antidiagonal convention here to an ordinary sum over the near interval. -/
theorem sum_D_eq_Ico {M : Type*} [AddCommMonoid M] (c : Chart) (k n : ℕ) (f : ℕ × ℕ → M) :
    ∑ ab ∈ D c k n, f ab = ∑ a ∈ Ico (c.place (k-1)) (n+1-c.place (k-1)), f (a,n-a) := by
  apply sum_nbij' Prod.fst (fun a => (a,n-a))
  · rintro ⟨a,b⟩ hab
    obtain ⟨hs,h₁,h₂⟩ := mem_D.mp hab
    exact mem_Ico.mpr ⟨h₁,by dsimp at *; omega⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    exact mem_D.mpr (by dsimp; omega)
  · rintro ⟨a,b⟩ hab
    obtain ⟨hs,_,_⟩ := mem_D.mp hab
    dsimp at hs ⊢; congr 1; omega
  · exact fun _ _ => rfl
  · rintro ⟨a,b⟩ hab
    obtain ⟨hs,_,_⟩ := mem_D.mp hab
    dsimp at hs ⊢; congr 2; omega

open scoped Classical in
/-- Canonical orientation on an arbitrary finite vertex set. This uses choice only
for a fixed strict order, never chosen depending on samples or targets. -/
def upper {K : Type*} (I : Finset K) : Finset (K × K) :=
  (I ×ˢ I).filter (fun ab => WellOrderingRel ab.1 ab.2)

theorem mem_upper {K : Type*} {I : Finset K} {u v : K} : (u,v) ∈ upper I ↔
    (u ∈ I ∧ v ∈ I) ∧ WellOrderingRel u v := by classical simp [upper]

theorem upper_ne {K : Type*} {I : Finset K} {ab : K × K} (h : ab ∈ upper I) : ab.1 ≠ ab.2 := by
  rcases ab with ⟨a,b⟩
  rintro (e : a=b); cases e
  exact irrefl_of WellOrderingRel a (mem_upper.mp h).2

/-- General upper-triangle identity, allowing nonsymmetric values as inputs. -/
theorem off_eq_upper {K : Type*} (I : Finset K) (w : K → K → ℝ) (z : K → ℝ) :
    Mask.off I w z = ∑ e ∈ upper I, (w e.1 e.2 + w e.2 e.1) * z e.1 * z e.2 := by
  classical
  let F (u v : K) := w u v * z u * z v
  let A (u v : K) := if WellOrderingRel u v then F u v else 0
  let B (u v : K) := if WellOrderingRel v u then F u v else 0
  have split (u v : K) : (if v = u then 0 else F u v) = A u v + B u v := by
    rcases trichotomous_of WellOrderingRel u v with h | rfl | h
    · have hn : v ≠ u := fun e => (irrefl_of WellOrderingRel u) (e ▸ h)
      simp [A, B, h, hn, asymm_of WellOrderingRel h]
    · simp [A, B, irrefl_of WellOrderingRel]
    · have hn : v ≠ u := fun e => (irrefl_of WellOrderingRel u) (e ▸ h)
      simp [A, B, h, hn, asymm_of WellOrderingRel h]
  have hF (u : K) : ∑ v ∈ I.erase u, F u v = ∑ v ∈ I, (if v=u then 0 else F u v) := by
    have : I.erase u = I.filter (fun v => v ≠ u) := by ext v; simp [and_comm]
    rw [this, sum_filter]
    apply sum_congr rfl; intro v _
    by_cases h : v=u <;> simp [h]
  change (∑ u ∈ I, ∑ v ∈ I.erase u, F u v) = _
  simp_rw [hF, split, sum_add_distrib]
  rw [sum_comm (f := B)]
  simp only [upper, sum_filter, sum_product, ← sum_add_distrib]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : WellOrderingRel u v <;> simp [A, B, F, h]
  ring

open scoped Classical in
/-- The actual near count on a Boolean mask. -/
def count (c : Chart) (k n : ℕ) (x : Key → Bool) : ℕ :=
  ((D c k n).filter (fun ab => ab.1 ∈ Mask.realize c.key x ∧ ab.2 ∈ Mask.realize c.key x)).card

/-- The baseline uses independent activations on *each* endpoint even in a same-key pair. -/
def baseline (c : Chart) (k n : ℕ) (p : Key → ℝ) : ℝ :=
  ∑ ab ∈ D c k n, Mask.value p (c.key ab.1) * Mask.value p (c.key ab.2)

/-- Off-diagonal score on distinct, canonically oriented unordered keys. Uses ordered
pair multiplicities scaled by two. Under a Bernoulli law, replacing `z` by the
marginal probabilities exactly gives its expectation (no independent loop convention). -/
def score (c : Chart) (k n : ℕ) (z : Key → ℝ) : ℝ :=
  ∑ e ∈ upper (V c k), 2 * (W c k n e.1 e.2 : ℝ) * z e.1 * z e.2

def loops (c : Chart) (k n : ℕ) : ℝ := ∑ i ∈ V c k, (W c k n i i : ℝ)

lemma off_eq_score (c : Chart) (k n : ℕ) (z : Key → ℝ) :
    Mask.off (V c k) (fun u v => W c k n u v) z = score c k n z := by
  rw [off_eq_upper, score]; apply sum_congr rfl; rintro ⟨u,v⟩ _
  dsimp only
  rw [W_symmetric c k n v u, two_mul]

theorem count_eq {c : Chart} {k n : ℕ} (hn : n < c.place (k+1)) (x : Key → Bool) :
    (count c k n x : ℝ) = score c k n (Mask.bit x) +
      Mask.diag (V c k) (fun u v => W c k n u v) (Mask.bit x) := by
  rw [← off_eq_score, ← Mask.sum_split]
  exact (Mask.sum_edge_bits c.key x (D c k n) (V c k) (V c k)
    (fun _ h => (cover_D hn h).1) (fun _ h => (cover_D hn h).2)).symm

theorem baseline_eq {c : Chart} {k n : ℕ} (hn : n < c.place (k+1)) (p : Key → ℝ) :
    baseline c k n p = score c k n p + Mask.diag (V c k) (fun u v => W c k n u v) p := by
  rw [← off_eq_score, ← Mask.sum_split]
  exact (Mask.sum_edge_value c.key p p (D c k n) (V c k) (V c k)
    (fun _ h => (cover_D hn h).1) (fun _ h => (cover_D hn h).2)).symm

theorem error_le {c : Chart} {k n : ℕ} (hn : n < c.place (k+1)) (x : Key → Bool)
    (p : Key → ℝ) (hp : ∀ v, p v ∈ Set.Icc (0 : ℝ) 1) :
    |(count c k n x : ℝ) - baseline c k n p| ≤
      |score c k n (Mask.bit x) - score c k n p| + loops c k n := by
  rw [count_eq hn, baseline_eq hn, add_sub_add_comm]
  let w : Key → Key → ℝ := fun u v => W c k n u v
  have h₁ := Mask.diag_mem_Icc (V c k) w (Mask.bit x) (fun _ _ => Nat.cast_nonneg _) (fun v _ => by
    unfold Mask.bit; split_ifs <;> norm_num)
  have h₂ := Mask.diag_mem_Icc (V c k) w p (fun _ _ => Nat.cast_nonneg _) (fun v _ => hp v)
  have he : |Mask.diag (V c k) w (Mask.bit x) - Mask.diag (V c k) w p| ≤ loops c k n := by
    unfold loops; change _ ≤ ∑ v ∈ V c k, w v v
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  exact (abs_add_le _ _).trans (add_le_add_right he _)

/-- The large edge mass (`2W > 2`) is controlled by any marked physical row containing
all representations in cells with `W > 1`. No converse, mark symmetry, or classification
of loops is required of the marked row. -/
theorem heavyScore_le {c : Chart} {k n : ℕ} (hn : n < c.place (k+1))
    (T : Finset (ℕ × ℕ)) (hT : T ⊆ D c k n)
    (hmark : ∀ ab ∈ D c k n, ∀ u v, c.key ab.1 = some u → c.key ab.2 = some v →
      1 < W c k n u v → ab ∈ T)
    (p : Key → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ e ∈ (upper (V c k)).filter (fun e => 1 < W c k n e.1 e.2),
      2 * (W c k n e.1 e.2 : ℝ) * p e.1 * p e.2) ≤
      ∑ ab ∈ T, Mask.value p (c.key ab.1) * Mask.value p (c.key ab.2) := by
  classical
  let Z (u v : Key) : ℝ := Mask.edge c.key T u v
  have hbig (u v : Key) (huv : 1 < W c k n u v) : (W c k n u v : ℝ) ≤ Z u v := by
    apply Nat.cast_le.mpr
    unfold W Mask.edge
    apply card_le_card; intro ab hab
    simp only [mem_filter] at hab ⊢
    exact ⟨hmark _ hab.1 u v hab.2.1 hab.2.2 huv,hab.2⟩
  have hnon (u v) : 0 ≤ Z u v := Nat.cast_nonneg _
  calc
    _ ≤ ∑ e ∈ upper (V c k), (Z e.1 e.2 + Z e.2 e.1) * p e.1 * p e.2 := by
      rw [sum_filter]
      apply sum_le_sum; rintro ⟨u,v⟩ _; dsimp only
      by_cases h : 1 < W c k n u v
      · rw [if_pos h]
        have h₁ := hbig u v h
        have h₂ := hbig v u ((W_symmetric c k n u v) ▸ h)
        rw [W_symmetric c k n v u] at h₂
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hp u)) (hp v)
      · rw [if_neg h]; exact mul_nonneg (mul_nonneg (add_nonneg (hnon ..) (hnon ..)) (hp u)) (hp v)
    _ = Mask.off (V c k) Z p := (off_eq_upper _ _ _).symm
    _ ≤ Mask.off (V c k) Z p + Mask.diag (V c k) Z p := le_add_of_nonneg_right
      (sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hnon ..) (hp u)) (hp u))
    _ = ∑ u ∈ V c k, ∑ v ∈ V c k, Z u v * p u * p v := (Mask.sum_split _ _ _).symm
    _ = _ := Mask.sum_edge_value c.key p p T (V c k) (V c k)
      (fun _ h => (cover_D hn (hT h)).1) (fun _ h => (cover_D hn (hT h)).2)

open scoped Classical in
/-- Exact deterministic loop mass, counting physical representations in the same
*existing* key. In particular comparing to a coarser raw-key equality costs no
factor for the number of refined labels. -/
lemma loops_eq_card {c : Chart} {k n : ℕ} (hn : n < c.place (k+1)) :
    loops c k n = (((D c k n).filter (fun ab =>
      (c.key ab.1).isSome ∧ c.key ab.1 = c.key ab.2)).card : ℝ) := by
  unfold loops W
  simp_rw [Mask.edge_cast]
  rw [sum_comm]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl; intro ab hab
  cases h : c.key ab.1 with
  | none => simp
  | some u =>
    have hu := (cover_D hn hab).1 u h
    simp only [Option.some.injEq, Option.isSome_some, true_and]
    calc _ = ∑ v ∈ V c k, if u = v then (if c.key ab.2 = some v then (1:ℝ) else 0) else 0 := by
           apply sum_congr rfl; intro v _; split_ifs <;> tauto
         _ = _ := by simp [hu, eq_comm]

end
end Erdos66.NearRows
