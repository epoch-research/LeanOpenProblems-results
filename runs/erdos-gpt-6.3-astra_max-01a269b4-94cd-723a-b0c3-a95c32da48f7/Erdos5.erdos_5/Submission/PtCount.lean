import Submission.PtSetup

/-! # Counting marked prime hits in a dilation interval -/

open Finset Real
namespace Erdos5.Av

/-- Above the initial segment, two marked hits force a consecutive pair
unless a skipped position is prime. -/
private lemma hits_le_one {k X Y L M T t n : ℕ} {W : ℕ → ℕ}
    (hno : ¬ Found k Y X M T W) (ht : t ∈ times M T) (hn : Y < n)
    (hi : ∀ i j : Fin k, W i.val = W j.val → i = j)
    (hb : ∀ i : Fin k, W i.val*t ≤ L)
    (hs : ∀ h ∈ skips k W t L, ¬ (n+h).Prime) :
    (univ.filter fun i : Fin k => (n + W i.val*t).Prime ∧ n + W i.val*t ≤ X).card ≤ 1 := by
  let p (i : Fin k) := n + W i.val*t
  have sep (i j : Fin k) (hip : (p i).Prime) (hix : p i ≤ X) (hjp : (p j).Prime)
      (hij : p i < p j) : False := by
    -- Take the first marked prime strictly above p i.
    let J := univ.filter fun a : Fin k => p i < p a ∧ (p a).Prime
    obtain ⟨b, hbJ, hmin⟩ := J.exists_min_image p
      ⟨j, mem_filter.mpr ⟨mem_univ _, hij, hjp⟩⟩
    obtain ⟨hib, hbp⟩ := (mem_filter.mp hbJ).2
    have hni : n ≤ p i := Nat.le_add_right _ _
    have hbn : p b ≤ n + L := Nat.add_le_add_left (hb b) n
    apply hno
    refine ⟨t, ht, n, i, b, fun e => hib.ne (congrArg p e), hn.trans_le hni, hix,
      hip, hbp, hib, ?_⟩
    intro r hir hrb hr
    change p i < r at hir
    change r < p b at hrb
    have he : n + (r-n) = r := by omega
    refine hs (r-n) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩) (by rwa [he])
    intro a ha
    have ha' : p a = r := by rw [ha] at he; exact he
    have haJ : a ∈ J := mem_filter.mpr ⟨mem_univ _, by rw [ha']; exact ⟨hir, hr⟩⟩
    exact hrb.not_ge ((hmin a haJ).trans_eq ha')
  refine card_le_one.mpr fun i hi' j hj' => ?_
  obtain ⟨hip, hix⟩ := (mem_filter.mp hi').2
  obtain ⟨hjp, hjx⟩ := (mem_filter.mp hj').2
  rcases lt_trichotomy (p i) (p j) with h | h | h
  · exact (sep i j hip hix hjp h).elim
  · have ht' : 0 < t := (Nat.zero_le _).trans_lt (mem_Ioc.mp ht).1
    exact hi i j (Nat.mul_right_cancel ht' (Nat.add_left_cancel h))
  · exact (sep j i hjp hjx hip h).elim

/-- Move the sum at a single site back to its coprime base points. -/
private lemma shift_le_hits {w V X d : ℕ} {g : ℕ → ℝ}
    (hv : w ≤ V) (hd : d ≤ V) (hw : primorial w ∣ d) (hg : ∀ n, 0 ≤ g n) :
    (∑ m ∈ (Ioc V X).filter Nat.Prime, g (m-d)) ≤
      ∑ n ∈ (Icc 1 X).filter (fun n => (primorial w).Coprime n),
        if (n+d).Prime ∧ n+d ≤ X then g n else 0 := by
  let P := (Ioc V X).filter Nat.Prime
  have inj : Set.InjOn (fun m => m-d) ↑P := by
    intro a ha b hb he
    have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).1
    have hb' := (mem_Ioc.mp (mem_filter.mp hb).1).1
    change a-d = b-d at he
    omega
  rw [← sum_filter, ← sum_image (f := g) inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hg n
  intro n hn
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
  obtain ⟨hmV, hmp⟩ := mem_filter.mp hm
  obtain ⟨hVm, hmX⟩ := mem_Ioc.mp hmV
  have hdm := hd.trans_lt hVm
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt hdm,
    (Nat.sub_le _ _).trans hmX⟩, ?_⟩, ?_⟩
  · rw [← Nat.coprime_add_iff_left hw, Nat.sub_add_cancel hdm.le, Nat.coprime_comm,
      hmp.coprime_iff_not_dvd, hmp.dvd_primorial_iff]
    exact (hv.trans_lt hVm).not_ge
  · rw [Nat.sub_add_cancel hdm.le]
    exact ⟨hmp, hmX⟩

/-- Charge at most one hit to each base point, with up to k extra hits
charged to the initial segment or to an unmarked prime. -/
private lemma hits_le_worth {k w X V Y L M T t : ℕ} {W : ℕ → ℕ} {g : ℕ → ℝ}
    (hno : ¬ Found k Y X M T W) (ht : t ∈ times M T)
    (hv : w ≤ V) (hy : V+L ≤ Y) (hl : L ≤ V)
    (hw : ∀ i : Fin k, primorial w ∣ W i.val) (hi : ∀ i j : Fin k, W i.val = W j.val → i = j)
    (hb : ∀ i : Fin k, W i.val*t ≤ L) (hg : ∀ n, 0 ≤ g n) :
    (∑ i : Fin k, ∑ m ∈ (Ioc V X).filter Nat.Prime, g (m-W i.val*t)) ≤
      worth w X g + k * (worth w Y g + ∑ h ∈ skips k W t L, event w X V h g) := by
  let S := (Icc 1 X).filter (fun n => (primorial w).Coprime n)
  let B := (Icc 1 Y).filter (fun n => (primorial w).Coprime n)
  let E (h : ℕ) := (scene w X V).filter (fun n => (n+h).Prime)
  let cost (s : Finset ℕ) (n : ℕ) := if n ∈ s then g n else 0
  have nn (s n) : 0 ≤ cost s n := by unfold cost; split; exact hg _; exact le_rfl
  have total (s) : ∑ n ∈ S, cost s n ≤ ∑ n ∈ s, g n := by
    unfold cost
    rw [sum_ite_mem]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ => hg n
  calc
    _ ≤ ∑ i : Fin k, ∑ n ∈ S,
          if (n + W i.val*t).Prime ∧ n + W i.val*t ≤ X then g n else 0 :=
      sum_le_sum fun i _ => shift_le_hits hv ((hb i).trans hl) (dvd_mul_of_dvd_left (hw i) t) hg
    _ ≤ ∑ n ∈ S, (g n + k * (cost B n + ∑ h ∈ skips k W t L, cost (E h) n)) := by
      rw [sum_comm]
      refine sum_le_sum fun n hn => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      let H := univ.filter fun i : Fin k => (n + W i.val*t).Prime ∧ n + W i.val*t ≤ X
      have hc : 0 ≤ ∑ h ∈ skips k W t L, cost (E h) n := sum_nonneg fun _ _ => nn _ _
      by_cases hone : H.card ≤ 1
      · have h1 : (H.card : ℝ) ≤ 1 := by exact_mod_cast hone
        exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (hg n) h1)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (nn B n) hc))
      have hk : (H.card : ℝ) ≤ k := Nat.cast_le.mpr ((card_le_univ H).trans_eq (Fintype.card_fin k))
      refine le_add_of_nonneg_of_le (hg n) (mul_le_mul hk ?_ (hg n) (Nat.cast_nonneg _))
      obtain ⟨hnX, hnc⟩ := mem_filter.mp hn
      obtain ⟨hn1, hX⟩ := mem_Icc.mp hnX
      by_cases hnY : n ≤ Y
      · have hB : n ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnY⟩, hnc⟩
        exact le_add_of_le_of_nonneg (by simp [cost, hB]) hc
      have hex : ∃ h ∈ skips k W t L, (n+h).Prime := by
        by_contra! hs
        exact hone (hits_le_one hno ht (lt_of_not_ge hnY) hi hb hs)
      obtain ⟨h, hh, hp⟩ := hex
      have he : n ∈ E h := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hX⟩, hnc⟩, hp⟩
      refine le_add_of_nonneg_of_le (nn B n) ?_
      simpa only [cost, if_pos he] using
        single_le_sum (f := fun a => cost (E a) n) (fun _ _ => nn _ _) hh
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_comm (s := S) (t := skips k W t L)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (total B) (sum_le_sum fun h _ => total (E h))) (Nat.cast_nonneg _))

theorem count_found {k w X V Y L M T : ℕ} {W : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {A : ℝ}
    (ht : 0 < T) (hv : w ≤ V) (hy : V+L ≤ Y) (hl : L ≤ V)
    (hw : ∀ i : Fin k, primorial w ∣ W i.val) (hi : ∀ i j : Fin k, W i.val = W j.val → i = j)
    (hb : ∀ t ∈ times M T, ∀ i : Fin k, W i.val*t ≤ L)
    (hf : ∀ n t, 0 ≤ f n t)
    (hu : ∀ t ∈ times M T, worth w X (fun n => f n t) +
      k * (worth w Y (fun n => f n t) + ∑ h ∈ skips k W t L, event w X V h (fun n => f n t)) ≤ A)
    (hg : log X * A < ∑ j : Fin k, intGain V X W M T j f) : Found k Y X M T W := by
  by_contra hno
  apply hg.not_ge
  have hav : (∑ _t ∈ times M T, log X * (A / T)) = log X * A := by
    rw [sum_const, nsmul_eq_mul, times, Nat.card_Ioc, add_mul, one_mul, Nat.add_sub_cancel_left]
    field_simp
  unfold intGain
  rw [← hav, ← sum_product']
  simp only [sum_div, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun t htm => ?_
  have hbound := (hits_le_worth (g := fun n => f n t) hno htm hv hy hl hw hi
    (hb t htm) (fun n => hf n t)).trans (hu t htm)
  rw [← sum_product'] at hbound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)) (log_natCast_nonneg X))
  rw [sum_div, mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm, hp⟩ := mem_filter.mp (mem_product.mp hx).2
  exact mul_le_mul_of_nonneg_right
    (log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hm).2))
    (div_nonneg (hf _ _) (Nat.cast_nonneg _))

end Erdos5.Av
