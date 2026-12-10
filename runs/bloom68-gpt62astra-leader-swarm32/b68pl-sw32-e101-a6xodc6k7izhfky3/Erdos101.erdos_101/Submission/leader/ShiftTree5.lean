import Mathlib

/-! ShiftTree5 -/
namespace Erdos101.ShiftTree
noncomputable section
open Finset
open scoped Classical

abbrev Shift := Fin 30

def cell (s : Shift) (k : ℤ) (x : ℝ) : ℤ :=
  ⌊(32:ℝ)^k * x + ((s.val:ℝ)+1)/31⌋

def box (s : Shift) (k : ℤ) (z : ℂ) : ℤ × ℤ :=
  (cell s k z.re, cell s k z.im)

lemma cell_succ (s : Shift) (k : ℤ) (x : ℝ) :
    cell s k x = (cell s (k+1) x + ((s:ℕ):ℤ) + 1) / 32 := by
  unfold cell
  have h : (32:ℝ)^k * x + ((s:ℕ)+1)/31 =
      (((32:ℝ)^(k+1) * x + ((s:ℕ)+1)/31) + (((s:ℕ):ℝ)+1))/(32:ℕ) := by
    rw [zpow_add_one₀ (by norm_num)]
    push_cast
    ring
  rw [h, Int.floor_div_natCast]
  rw [show (((s:ℕ):ℝ)+1) = (((s.val:ℤ)+1:ℤ):ℝ) by norm_cast]
  rw [Int.floor_add_intCast]
  push_cast
  omega

lemma box_mono {s : Shift} {j k : ℤ} {z w : ℂ} (hjk : j ≤ k)
    (h : box s k z = box s k w) : box s j z = box s j w := by
  obtain ⟨n,hn⟩ := Int.le.dest hjk
  rw [← hn] at h
  clear hn hjk k
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rcases Prod.mk.inj h with ⟨h₁,h₂⟩
    apply Prod.ext
    · change cell s (j+n) z.re = cell s (j+n) w.re
      rw [cell_succ, cell_succ s _ w.re]
      simpa only [Nat.cast_succ, ← add_assoc] using congrArg (fun c : ℤ => (c + s.val + 1) / 32) h₁
    · change cell s (j+n) z.im = cell s (j+n) w.im
      rw [cell_succ, cell_succ s _ w.im]
      simpa only [Nat.cast_succ, ← add_assoc] using congrArg (fun c : ℤ => (c + s.val + 1) / 32) h₂

private lemma bad_unique_of_le {A B : ℝ} (h : A ≤ B) (hsmall : 31*(B-A)<1) :
    Set.Subsingleton {s : Shift | ⌊A+((s.val:ℝ)+1)/31⌋ ≠ ⌊B+((s.val:ℝ)+1)/31⌋} := by
  intro s hs t ht
  let j (r : Shift) : ℤ := 31 * ⌊B+((r.val:ℝ)+1)/31⌋ - (r.val:ℤ) - 1
  have bounds (r : Shift) (hh : ⌊A+((r.val:ℝ)+1)/31⌋ ≠ ⌊B+((r.val:ℝ)+1)/31⌋) :
      31*A < (j r:ℝ) ∧ (j r:ℝ) ≤ 31*B := by
    have h1 : A+((r.val:ℝ)+1)/31 < (⌊B+((r.val:ℝ)+1)/31⌋:ℝ) :=
      Int.floor_lt.mp (lt_of_le_of_ne (Int.floor_mono (by linarith)) hh)
    have h2 := Int.floor_le (B+((r.val:ℝ)+1)/31)
    dsimp [j]; push_cast; constructor <;> linarith
  obtain ⟨h1,h2⟩ := bounds s hs
  obtain ⟨h3,h4⟩ := bounds t ht
  have h5 : j s < j t + 1 := by exact_mod_cast (show (j s:ℝ) < (j t:ℝ)+1 by linarith)
  have h6 : j t < j s + 1 := by exact_mod_cast (show (j t:ℝ) < (j s:ℝ)+1 by linarith)
  have h7 : j s = j t := by omega
  dsimp [j] at h7
  apply Fin.ext
  have := s.isLt; have := t.isLt
  omega

lemma rare_split {k : ℤ} {x y : ℝ} (h : 31*((32:ℝ)^k)*|x-y|<1) :
    Set.Subsingleton {s | cell s k x ≠ cell s k y} := by
  have hp : (0:ℝ)<32^k := by positivity
  rcases le_total x y with hxy|hyx
  · apply bad_unique_of_le (mul_le_mul_of_nonneg_left hxy hp.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    linarith
  · intro s hs t ht
    apply bad_unique_of_le (mul_le_mul_of_nonneg_left hyx hp.le) ?_ (ne_comm.mp hs) (ne_comm.mp ht)
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
    linarith

lemma exists_scale {d : ℝ} (hd : 0 < d) : ∃ k : ℤ,
    (31*(32:ℝ)^k*d < 1) ∧ 1 ≤ 992*(32:ℝ)^k*d := by
  obtain ⟨k,h1,h2⟩ := exists_mem_Ioc_zpow (show 0 < 1 / (31*d) by positivity) (show (1:ℝ) < 32 by norm_num)
  use k
  rw [zpow_add_one₀ (by norm_num)] at h2
  have h3 := (lt_div_iff₀ (show 0 < 31*d by positivity)).1 h1
  have h4 := (div_le_iff₀ (show 0 < 31*d by positivity)).1 h2
  constructor <;> linarith

private lemma cell_zero {x : ℝ} {k : ℤ} (s : Shift) (h : 31*(32:ℝ)^k*|x|<1) : cell s k x = 0 := by
  unfold cell
  apply Int.floor_eq_iff.mpr
  norm_num
  have hs : (s.val:ℝ) ≤ 29 := by exact_mod_cast (show s.val ≤ 29 from Nat.le_pred_of_lt s.isLt)
  have hs0 : 0 ≤ (s.val:ℝ) := by positivity
  have hp : 0 ≤ (32:ℝ)^k := by positivity
  have h1 := mul_le_mul_of_nonneg_left (neg_abs_le x) hp
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self x) hp
  constructor <;> linarith

lemma box_exists (s : Shift) (z w : ℂ) : ∃ k, box s k z = box s k w := by
  obtain ⟨k,hK,-⟩ := exists_scale (show 0<‖z‖+‖w‖+1 by positivity)
  have hp : 0 ≤ 31*(32:ℝ)^k := by positivity
  have aux (x : ℝ) (h : |x| ≤ ‖z‖+‖w‖+1) :=
    cell_zero (x := x) s (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hp) hK)
  have hz := norm_nonneg z; have hw := norm_nonneg w
  use k
  simp [box, aux _ (by linarith [Complex.abs_re_le_norm z] : |z.re| ≤ _),
    aux _ (by linarith [Complex.abs_re_le_norm w] : |w.re| ≤ _),
    aux _ (by linarith [Complex.abs_im_le_norm z] : |z.im| ≤ _),
    aux _ (by linarith [Complex.abs_im_le_norm w] : |w.im| ≤ _)]

lemma cell_diam {s : Shift} {k : ℤ} {x y : ℝ} (h : cell s k x = cell s k y) :
    (32:ℝ)^k * |x-y| < 1 := by
  let t : ℝ := ((s:ℕ)+1)/31
  have ha : ((cell s k x:ℤ):ℝ) ≤ (32:ℝ)^k*x+t := Int.floor_le _
  have hb : ((cell s k y:ℤ):ℝ) ≤ (32:ℝ)^k*y+t := Int.floor_le _
  have hc : (32:ℝ)^k*x+t < ((cell s k x:ℤ):ℝ)+1 := Int.lt_floor_add_one _
  have hd : (32:ℝ)^k*y+t < ((cell s k y:ℤ):ℝ)+1 := Int.lt_floor_add_one _
  rw [h] at ha hc
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith

lemma box_diam {s : Shift} {k : ℤ} {z w : ℂ} (h : box s k z = box s k w) :
    (32:ℝ)^k * ‖z-w‖ < 2 := by
  rcases Prod.mk.inj h with ⟨h₁,h₂⟩
  have a := cell_diam h₁; have b := cell_diam h₂
  have c := Complex.norm_le_abs_re_add_abs_im (z-w)
  simp only [Complex.sub_re, Complex.sub_im] at c
  have := mul_le_mul_of_nonneg_left c (show 0 ≤ (32:ℝ)^k by positivity)
  linarith

def depth (s : Shift) (z w : ℂ) : ℤ := sSup {k | box s k z = box s k w}

lemma depth_spec {s : Shift} {z w : ℂ} (hne : z ≠ w) :
    IsGreatest {k | box s k z = box s k w} (depth s z w) := by
  have hd : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m,-,hm⟩ := exists_mem_Ico_zpow (show 0<2/‖z-w‖ by positivity) (show (1:ℝ)<32 by norm_num)
  have bound : BddAbove {k | box s k z = box s k w} := by
    use m+1
    intro k hk
    have hK := (lt_div_iff₀ hd).2 (box_diam hk)
    exact ((zpow_lt_zpow_iff_right₀ (show (1:ℝ)<32 by norm_num)).mp (lt_trans hK hm)).le
  exact ⟨Int.csSup_mem (box_exists s z w) bound, fun _ h => le_csSup bound h⟩

lemma depth_comm (s : Shift) (z w : ℂ) : depth s z w = depth s w z := by simp [depth, eq_comm]

lemma depth_min_le {s : Shift} {x y z : ℂ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    min (depth s x y) (depth s y z) ≤ depth s x z := by
  apply (depth_spec hxz).2
  exact (box_mono (min_le_left _ _) (depth_spec hxy).1).trans
    (box_mono (min_le_right _ _) (depth_spec hyz).1)

def Padded (s : Shift) (z w : ℂ) : Prop :=
  1 ≤ 992 * (32:ℝ)^(depth s z w) * ‖z-w‖

lemma padded_comm (s : Shift) (z w : ℂ) : Padded s z w ↔ Padded s w z := by
  simp only [Padded, depth_comm s z w, norm_sub_rev z w]

lemma few_bad_shifts {z w : ℂ} (hne : z ≠ w) :
    (univ.filter fun s => ¬ Padded s z w).card ≤ 2 := by
  classical
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k,hK,hkp⟩ := exists_scale hd
  let A : Finset Shift := univ.filter (fun s => cell s k z.re ≠ cell s k w.re)
  let B : Finset Shift := univ.filter (fun s => cell s k z.im ≠ cell s k w.im)
  have ha : A.card ≤ 1 := by
    apply card_le_one.mpr
    have hsmall := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z-w))
      (show 0 ≤ 31*(32:ℝ)^k by positivity)).trans_lt hK
    intro s hs t ht
    exact rare_split (x:=z.re) (y:=w.re) (by simpa using hsmall) (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hb : B.card ≤ 1 := by
    apply card_le_one.mpr
    have hsmall := (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (z-w))
      (show 0 ≤ 31*(32:ℝ)^k by positivity)).trans_lt hK
    intro s hs t ht
    exact rare_split (x:=z.im) (y:=w.im) (by simpa using hsmall) (mem_filter.mp hs).2 (mem_filter.mp ht).2
  suffices h : (univ.filter fun s => ¬ Padded s z w) ⊆ A ∪ B by
    linarith only [card_le_card h, card_union_le A B, ha, hb]
  intro s hs
  by_contra! he
  simp only [A, B, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at he
  have hle := (depth_spec (s:=s) hne).2 (show box s k z = box s k w from Prod.ext he.1 he.2)
  have hle' := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 32 by norm_num) hle
  apply (mem_filter.mp hs).2
  exact hkp.trans (by gcongr)

private def pairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1<p.2
private lemma pairs_card : pairs.card = 6 := by decide

lemma exists_padded (z : Fin 4 → ℂ) (h : Function.Injective z) :
    ∃ s : Shift, ∀ i j, i ≠ j → Padded s (z i) (z j) := by
  classical
  let B (p : Fin 4 × Fin 4) := univ.filter fun s => ¬ Padded s (z p.1) (z p.2)
  let D := pairs.biUnion B
  have hB : ∀ p ∈ pairs, (B p).card ≤ 2 := by
    intro p hp
    exact few_bad_shifts (h.ne (lt_of_lt_of_le (mem_filter.mp hp).2 le_rfl).ne)
  have hD : D.card ≤ 12 := calc
    _ ≤ ∑ p ∈ pairs, (B p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, 2 := sum_le_sum hB
    _ = _ := by simp [pairs_card]
  obtain ⟨s,-,hs⟩ := exists_mem_notMem_of_card_lt_card (s:=D) (t:=univ)
    (show D.card < (univ : Finset Shift).card by simpa [Shift] using (show D.card < 30 by omega))
  refine ⟨s, fun i j hij => ?_⟩
  have aux (i j : Fin 4) (hij : i < j) : Padded s (z i) (z j) := by
    by_contra hh
    exact hs (mem_biUnion.mpr ⟨(i,j), by simpa [pairs], by simpa [B]⟩)
  rcases lt_or_gt_of_ne hij with hij|hji
  · exact aux i j hij
  · exact (padded_comm s _ _).mpr (aux j i hji)

lemma padded_log {s : Shift} {z w : ℂ} (hne : z ≠ w) (h : Padded s z w) :
    |(depth s z w : ℝ) + Real.logb 32 ‖z-w‖| ≤ 2 := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let k := depth s z w
  have ht := box_diam (depth_spec hne).1 (s:=s)
  have hp : 0 < (32:ℝ)^k := by positivity
  have hu : (32:ℝ)^k * ‖z-w‖ ≤ 32^((2:ℤ):ℝ) := by
    change (32:ℝ)^k * ‖z-w‖ < 2 at ht
    norm_num; linarith
  have hl : (32:ℝ)^((-2:ℤ):ℝ) ≤ (32:ℝ)^k * ‖z-w‖ := by
    change 1 ≤ 992 * (32:ℝ)^k * ‖z-w‖ at h
    norm_num; linarith
  have hua := (Real.logb_le_iff_le_rpow (show (1:ℝ)<32 by norm_num) (mul_pos hp hd)).mpr hu
  have hla := (Real.le_logb_iff_rpow_le (show (1:ℝ)<32 by norm_num) (mul_pos hp hd)).mpr hl
  have heq : Real.logb 32 ((32:ℝ)^k * ‖z-w‖) = (k:ℝ) + Real.logb 32 ‖z-w‖ := by
    rw [Real.logb_mul hp.ne' hd.ne', ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
  exact abs_le.mpr ⟨by simpa [heq,k] using hla, by simpa [heq,k] using hua⟩

theorem simultaneous_tree {α : Type*} (E : Finset α) (z : α → Fin 4 → ℂ)
    (h : ∀ e ∈ E, Function.Injective (z e)) :
    ∃ (s : Shift) (F : Finset α), F ⊆ E ∧ E.card ≤ 30*F.card ∧
    ∀ e ∈ F, ∀ i j, i ≠ j → |(depth s (z e i) (z e j):ℝ) + Real.logb 32 ‖z e i-z e j‖| ≤ 2 := by
  classical
  let f (e : α) : Shift := if he : e ∈ E then (exists_padded (z e) (h e he)).choose else 0
  let c (s : Shift) := (E.filter fun e => f e = s).card
  have hc : ∑ s : Shift, c s = E.card := by simp [c, sum_card_fiberwise_eq_card_filter]
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image (univ : Finset Shift) c univ_nonempty
  refine ⟨s, _, filter_subset (fun e => f e=s) E, ?_, ?_⟩
  · calc
      E.card = ∑ i : Shift, c i := hc.symm
      _ ≤ ∑ _ : Shift, c s := sum_le_sum hmax
      _ = _ := by simp [Shift,c]
  · intro e he i j hij
    obtain ⟨heE,hfe⟩ := mem_filter.mp he
    apply padded_log ((h e heE).ne hij)
    rw [←hfe]
    dsimp [f]
    rw [dif_pos heE]
    exact (exists_padded (z e) (h e heE)).choose_spec i j hij

def shape (z : Fin 4 → ℂ) : ℂ := ((z 0-z 2)/(z 1-z 2))/((z 0-z 3)/(z 1-z 3))

def treeShape (s : Shift) (z : Fin 4 → ℂ) : ℤ :=
  depth s (z 0) (z 2) - depth s (z 1) (z 2) - (depth s (z 0) (z 3) - depth s (z 1) (z 3))

theorem shape_log_error (s : Shift) (z : Fin 4 → ℂ) (hi : Function.Injective z)
    (H : ∀ i j, i ≠ j → |(depth s (z i) (z j):ℝ) + Real.logb 32 ‖z i-z j‖| ≤ 2) :
    |(treeShape s z:ℝ) + Real.logb 32 ‖shape z‖| ≤ 8 := by
  have h0 : ∀ i j : Fin 4, i ≠ j → ‖z i-z j‖ ≠ 0 := fun i j h => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hi.ne h))
  have a := abs_le.mp (H 0 2 (by decide))
  have b := abs_le.mp (H 1 2 (by decide))
  have c := abs_le.mp (H 0 3 (by decide))
  have d := abs_le.mp (H 1 3 (by decide))
  simp only [shape, treeShape, Complex.norm_div, Int.cast_sub]
  rw [Real.logb_div (div_ne_zero (h0 _ _ (by decide)) (h0 _ _ (by decide)))
       (div_ne_zero (h0 _ _ (by decide)) (h0 _ _ (by decide))),
      Real.logb_div (h0 _ _ (by decide)) (h0 _ _ (by decide)),
      Real.logb_div (h0 _ _ (by decide)) (h0 _ _ (by decide))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exact_tree_shape {α : Type*} (E : Finset α) (z : α → Fin 4 → ℂ) (L : ℝ)
    (hi : ∀ e ∈ E, Function.Injective (z e)) (hL : ∀ e ∈ E, Real.logb 32 ‖shape (z e)‖=L) :
    ∃ (s : Shift) (n : ℤ) (F : Finset α), F ⊆ E ∧ E.card ≤ 540*F.card ∧
      (∀ e ∈ F, treeShape s (z e) = n) ∧
      ∀ e ∈ F, ∀ i j, i ≠ j → |(depth s (z e i) (z e j):ℝ) + Real.logb 32 ‖z e i-z e j‖| ≤ 2 := by
  classical
  obtain ⟨s,G,hGE,hG,hpad⟩ := simultaneous_tree E z hi
  let J : Finset ℤ := Icc (⌊-L⌋-8) (⌊-L⌋+9)
  have hcard : J.card = 18 := by simp only [J, Int.card_Icc]; omega
  have hnon : J.Nonempty := ⟨⌊-L⌋, by simp [J]⟩
  have hval (e) (he : e ∈ G) : treeShape s (z e) ∈ J := by
    have hc := shape_log_error s _ (hi e (hGE he)) (hpad e he)
    rw [hL e (hGE he)] at hc
    obtain ⟨h1,h2⟩ := abs_le.mp hc
    have ha := Int.floor_le (-L); have hb := Int.lt_floor_add_one (-L)
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊-L⌋:ℝ)-8 ≤ (treeShape s (z e):ℝ) by linarith)
    · exact_mod_cast (show (treeShape s (z e):ℝ) ≤ (⌊-L⌋:ℝ)+9 by linarith)
  let c (j : ℤ) := (G.filter fun e => treeShape s (z e)=j).card
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image J c hnon
  let F := G.filter fun e => treeShape s (z e)=k
  have hGF : G.card ≤ 18*F.card := calc
    _ = ∑ j ∈ J, c j := by simp only [c,sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr hval]
    _ ≤ ∑ _ ∈ J, c k := sum_le_sum hmax
    _ = _ := by simp [F,c,hcard]
  refine ⟨s,k,F,(filter_subset _ _).trans hGE, by omega, ?_, ?_⟩
  · exact fun e he => (mem_filter.mp he).2
  · exact fun e he => hpad e (mem_filter.mp he).1

end
end Erdos101.ShiftTree
