import Submission.D713Interfaces

/-! Finite regularization for §3. All edge counts here count **ordered** edges.
The reference order in the hereditary estimate is not changed by trimming. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} (G : SimpleGraph V)

def row (s : Finset V) (x : V) := s.filter (G.Adj x)
def cut (s t : Finset V) : ℕ := ∑ x ∈ s, (row G t x).card

theorem row_mono {s t : Finset V} (h : s ⊆ t) (x : V) : row G s x ⊆ row G t x := filter_subset_filter _ h

theorem cut_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') : cut G s t ≤ cut G s' t' :=
  (sum_le_sum fun x _ ↦ card_le_card (row_mono G ht x)).trans (sum_le_sum_of_subset hs)

theorem cut_comm (s t : Finset V) : cut G s t = cut G t s := by
  unfold cut row; simp_rw [card_eq_sum_ones, sum_filter]; rw [sum_comm]; simp_rw [G.adj_comm]

theorem cut_insert {s t : Finset V} {x : V} (hx : x ∉ s) :
    cut G (insert x s) t = (row G t x).card + cut G s t := by simp [cut,hx]

theorem cut_erase {s : Finset V} {x : V} (hx : x ∈ s) :
    cut G s s = cut G (s.erase x) (s.erase x) + 2*(row G s x).card := by
  conv_lhs => lhs; rw [← insert_erase hx]
  rw [cut_insert G (show x ∉ s.erase x by simp), cut_comm G (s.erase x) s]
  conv_lhs => rhs; lhs; rw [← insert_erase hx]
  rw [cut_insert G (show x ∉ s.erase x by simp)]
  have : row G (s.erase x) x = row G s x := by ext y; simp [row]; grind [G.ne_of_adj]
  rw [this]; omega

/-- A fixed-size sample capturing its fair share of an arbitrary nonnegative row sum. -/
theorem sample_rows (s : Finset V) (w : V → ℕ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ k * (∑ x ∈ s, w x) ≤ s.card * ∑ x ∈ t, w x := by
  classical
  obtain ⟨t,ht,hm⟩ := (s.powersetCard k).exists_max_image (fun t ↦ ∑ x ∈ t, w x)
    (powersetCard_nonempty.mpr hk)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
  have cmp {x y} (hx : x ∈ s \ t) (hy : y ∈ t) : w x ≤ w y := by
    have nx := (mem_sdiff.mp hx).2
    have ny : x ∉ t.erase y := fun h ↦ nx (mem_of_mem_erase h)
    have hb := hm (insert x (t.erase y)) (mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp hx).1
      ((erase_subset ..).trans hsub), by rw [card_insert_of_notMem ny, card_erase_of_mem hy, ← hcard]; have := card_pos.mpr ⟨y,hy⟩; omega⟩)
    rw [sum_insert ny] at hb
    have := add_sum_erase t w hy; omega
  have le (x) (hx : x ∈ s \ t) : k*w x ≤ ∑ y ∈ t, w y := by
    simpa [hcard] using sum_le_sum (s := t) fun y hy ↦ cmp hx hy
  have h := sum_le_sum le
  simp only [← mul_sum, sum_const,smul_eq_mul,card_sdiff_of_subset hsub] at h
  refine ⟨t,hsub,hcard,?_⟩
  rw [← sum_sdiff hsub, mul_add]
  have hs := card_le_card hsub; rw [← hcard] at h ⊢
  calc _ ≤ (s.card - t.card)*(∑ y ∈ t, w y) + t.card * _ := Nat.add_le_add_right h _
       _ = _ := by rw [← add_mul, Nat.sub_add_cancel hs]

/-- A density maximizer and the hereditary budget it enforces, including on overlapping cuts. -/
theorem maximize (s : Finset V) {p : ℝ} (_hp : 0 < p) (he : 0 < cut G s s) :
    ∃ X ⊆ s, ∃ M : ℝ, 0 < M ∧ X.Nonempty ∧
      M * (X.card : ℝ)^p = cut G X X ∧ (cut G s s : ℝ)/(s.card : ℝ)^p ≤ M ∧
      ∀ a b : Finset V, a ⊆ X → b ⊆ X → (cut G a b : ℝ) ≤ M*((a ∪ b).card : ℝ)^p := by
  let f (t : Finset V) := (cut G t t : ℝ)/(t.card : ℝ)^p
  have ns : s.Nonempty := by contrapose! he; simp_all [cut]
  obtain ⟨X,hX,hmax⟩ := s.powerset.exists_max_image f ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hm := hmax s (by simp)
  have hs : 0 < f s := div_pos (by exact_mod_cast he) (Real.rpow_pos_of_pos (by exact_mod_cast ns.card_pos) _)
  have hM := hs.trans_le hm
  have nX : X.Nonempty := by contrapose! hM; simp_all [f,cut]
  have eqn (t : Finset V) : f t * (t.card : ℝ)^p = cut G t t := by
    rcases t.eq_empty_or_nonempty with rfl|ht
    · simp [f,cut]
    · exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast ht.card_pos) _).ne'
  refine ⟨X,mem_powerset.mp hX,f X,hM,nX,eqn _,hm,fun a b ha hb ↦ ?_⟩
  calc (cut G a b : ℝ) ≤ cut G (a ∪ b) (a ∪ b) := by exact_mod_cast cut_mono G subset_union_left subset_union_right
    _ = _ := (eqn _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hmax _ (mem_powerset.mpr ((union_subset ha hb).trans (mem_powerset.mp hX)))) (by positivity)

/-- Rectangular budget with one small shore (no division by its size in the statement). -/
theorem cut_budget {X a : Finset V} {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M) (ha : a ⊆ X)
    (budget : ∀ s t : Finset V, s ⊆ X → t ⊆ X → (cut G s t : ℝ) ≤ M*((s ∪ t).card : ℝ)^(1+g)) :
    (cut G X a : ℝ) ≤ X.card * M * (2:ℝ)^(1+g) * (a.card : ℝ)^g := by
  rcases a.eq_empty_or_nonempty with rfl|hna
  · simp [cut,row,Real.zero_rpow hg.ne']
  obtain ⟨t,ht,he,hs⟩ := sample_rows X (fun y ↦ (row G a y).card) (card_le_card ha)
  have hb := budget t a ht ha
  have hsize : ((t ∪ a).card : ℝ) ≤ 2*a.card := by exact_mod_cast (card_union_le t a).trans (by omega : t.card+a.card ≤ 2*a.card)
  have h := hs.trans_eq rfl
  change a.card * cut G X a ≤ X.card * cut G t a at h
  have h' : (a.card:ℝ)*cut G X a ≤ X.card * (M * (2*(a.card:ℝ))^(1+g)) :=
    (show (a.card:ℝ)*cut G X a ≤ X.card * (cut G t a : ℝ) by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize (by linarith)) hM)) (by positivity))
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_add (x := (a.card:ℝ)) (by exact_mod_cast hna.card_pos),Real.rpow_one] at h'
  apply le_of_mul_le_mul_left (a := (a.card:ℝ)) _ (by exact_mod_cast hna.card_pos)
  linarith only [h']

/-- Trim high degrees and peel low degrees. `d` is the mean degree **before** trimming;
`A` may be any constant satisfying the displayed inequality. -/
theorem regularize {X : Finset V} {g M d A : ℝ} (hg : 0 < g) (hA : 0 < A)
    (large : 8*(2:ℝ)^(1+g) ≤ A^g) (hM : 0 < M) (hn : X.Nonempty)
    (hd : d = M*(X.card : ℝ)^g) (he : (cut G X X : ℝ) = X.card * d)
    (budget : ∀ s t : Finset V, s ⊆ X → t ⊆ X → (cut G s t : ℝ) ≤ M*((s ∪ t).card : ℝ)^(1+g)) :
    ∃ Y ⊆ X, X.card*d/2 ≤ cut G Y Y ∧ ∀ x ∈ Y, d/8 ≤ (row G Y x).card ∧ (row G Y x).card ≤ A*d := by
  classical
  let H := X.filter (fun x ↦ A*d < (row G X x).card)
  let B := X \ H
  have hN : (0:ℝ) < X.card := by exact_mod_cast hn.card_pos
  have hd' : 0 < d := hd ▸ mul_pos hM (Real.rpow_pos_of_pos hN _)
  have hs : (H.card : ℝ)*(A*d) ≤ cut G X X := by
    calc _ ≤ ∑ x ∈ H, ((row G X x).card:ℝ) := by simpa using sum_le_sum (s := H) fun x hx ↦ (mem_filter.mp hx).2.le
         _ = (cut G H X : ℝ) := by simp [cut]
         _ ≤ _ := by exact_mod_cast cut_mono G (filter_subset ..) Subset.rfl
  rw [he] at hs
  have hsize : (H.card : ℝ)*A ≤ X.card := le_of_mul_le_mul_right (by linarith only [hs] : (H.card : ℝ)*A*d ≤ X.card*d) hd'
  have hh := Real.rpow_le_rpow (by positivity) hsize hg.le
  rw [Real.mul_rpow (by positivity) hA.le] at hh
  have cap := cut_budget G hg hM.le (filter_subset _ X : H ⊆ X) budget
  have loss : 8*(cut G X H : ℝ) ≤ X.card*d := by
    rw [hd]
    have h₁ := mul_le_mul_of_nonneg_left large (Real.rpow_nonneg (Nat.cast_nonneg H.card) g)
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hh) (show 0 ≤ (X.card:ℝ)*M by positivity)
    linarith only [h₂,cap]
  have part (t) : cut G B t + cut G H t = cut G X t := sum_sdiff (filter_subset ..)
  have h₁ := part X; have h₂ := part B
  rw [cut_comm G B X, cut_comm G H X] at h₁
  have h₄ : cut G H B ≤ cut G X H := (cut_comm G H B) ▸ cut_mono G sdiff_subset Subset.rfl
  have hgood : X.card*d ≤ 4/3*(cut G B B : ℝ) := by
    have h : cut G X X ≤ cut G B B + 2*cut G X H := by omega
    have h' : (cut G X X : ℝ) ≤ cut G B B + 2*(cut G X H : ℝ) := by exact_mod_cast h
    linarith only [he,loss,h']
  let f (s : Finset V) := (cut G s s : ℝ) - (s.card:ℝ)*(d/4)
  obtain ⟨Y,hY,hy⟩ := B.powerset.exists_max_image f ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hY' := mem_powerset.mp hY
  have hyB := hy B (by simp)
  dsimp [f] at hyB
  have hB : (B.card:ℝ) ≤ X.card := by exact_mod_cast card_le_card (sdiff_subset : B ⊆ X)
  refine ⟨Y,hY'.trans sdiff_subset,?_,fun x hx ↦ ⟨?_,?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right hB hd'.le, mul_nonneg (Nat.cast_nonneg Y.card) hd'.le,hyB,hgood]
  · have hh := hy (Y.erase x) (mem_powerset.mpr ((erase_subset ..).trans hY'))
    dsimp [f] at hh
    have ec := cut_erase G hx
    have ec' : (cut G Y Y:ℝ) = cut G (Y.erase x) (Y.erase x) + 2*((row G Y x).card:ℝ) := by exact_mod_cast ec
    have cc : ((Y.erase x).card:ℝ) + 1 = Y.card := by exact_mod_cast card_erase_add_one hx
    nlinarith only [hh,ec',congrArg (· * (d/4)) cc]
  · have hxb := mem_sdiff.mp (hY' hx)
    have hnx : ¬ A*d < (row G X x).card := fun h ↦ hxb.2 (mem_filter.mpr ⟨hxb.1,h⟩)
    exact (show ((row G Y x).card:ℝ) ≤ (row G X x).card by exact_mod_cast card_le_card (row_mono G (hY'.trans sdiff_subset) _)).trans (le_of_not_gt hnx)

end
end D713.Route
