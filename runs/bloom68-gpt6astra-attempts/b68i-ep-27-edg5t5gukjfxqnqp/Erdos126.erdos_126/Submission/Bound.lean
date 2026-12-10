import Submission.Arithmetic
import Submission.Local

/-! A finite energy bound for positive integer sum cliques. -/
open scoped BigOperators
open Classical
namespace Erdos126Proof

private lemma exchange (B S : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ B, ∑ b ∈ B, ∑ p ∈ S, F p a b) =
      ∑ p ∈ S, ∑ a ∈ B, ∑ b ∈ B, F p a b := by
  simp_rw [Finset.sum_comm (s := B) (t := S)]

set_option maxHeartbeats 1600000 in
theorem positive_card_bound (A S : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hAS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 1 + 8 * S.card ^ 3 := by
  by_cases hn : A.card ≤ 1
  · omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hAA : (A ×ˢ A).Nonempty := ⟨(a₀,a₀), Finset.mem_product.mpr ⟨ha₀,ha₀⟩⟩
  let C : ℕ → ℕ → ℝ := fun a b => ∑ p ∈ S, cross p a b
  have hClog {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
      C a b = Real.log (ratio a b).den := by
    by_cases hab : a = b
    · subst b; simp [C, cross_self, ratio_diag]
    · exact sum_cross_eq_log_den S hS (hA a ha) (hA b hb) (hAS a ha b hb hab)
  have hCpos : 0 < C a₀ b₀ := by
    rw [hClog ha₀ hb₀]
    apply Real.log_pos
    exact_mod_cast (by have := ratio_den_two_le (hA a₀ ha₀) (hA b₀ hb₀) hab₀; omega : 1 < (ratio a₀ b₀).den)
  have hSne : S.Nonempty := by
    by_contra h
    have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [C, this] at hCpos
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  obtain ⟨⟨u,v⟩, huv, hmax⟩ := (A ×ˢ A).exists_max_image (fun ab => C ab.1 ab.2) hAA
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  let R := C u v
  have hR : 0 < R := lt_of_lt_of_le hCpos (hmax (a₀,b₀) (Finset.mem_product.mpr ⟨ha₀,hb₀⟩))
  let M : ℕ → ℕ := fun p => (A ×ˢ A).sup (fun ab => depth p ab.1 ab.2)
  have hd {p a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : depth p a b ≤ M p :=
    Finset.le_sup (s := A ×ˢ A) (b := (a,b))
      (f := fun ab : ℕ × ℕ => depth p ab.1 ab.2)
      (Finset.mem_product.mpr ⟨ha,hb⟩)
  have hM {p : ℕ} (hp : p ∈ S) : (M p : ℝ) * Real.log p ≤ R := by
    obtain ⟨⟨a,b⟩, hab, hm⟩ := (A ×ˢ A).exists_mem_eq_sup hAA (fun ab => depth p ab.1 ab.2)
    have hm' : M p = depth p a b := hm
    rw [hm']
    exact (Finset.single_le_sum (fun q hq => cross_nonneg (hS q hq) a b) hp).trans (hmax (a,b) hab)
  have hKoff {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
      (∑ p ∈ S, kernel p (M p) a b) ≤ 0 := by
    apply le_trans (Finset.sum_le_sum (fun p hp => kernel_le_valuation (hS p hp) hne (hd ha hb)))
    exact (sum_padicValRat_log_neg S hS (hA a ha) (hA b hb) hne (hAS a ha b hb hne)).le
  have hKdiag (a : ℕ) : (∑ p ∈ S, kernel p (M p) a a) ≤ (S.card : ℝ) * R := by
    calc
      _ ≤ ∑ p ∈ S, R := Finset.sum_le_sum (fun p hp => by rw [kernel_self]; exact hM hp)
      _ = _ := by simp
  have henergy {B : Finset ℕ} (hB : B ⊆ A) {p : ℕ} (hp : p ∈ S) :
      (∑ a ∈ B, ∑ b ∈ B, kernel p (M p) a b) ≤ (B.card : ℝ) * S.card * R := by
    have hlo : (∑ a ∈ B, ∑ b ∈ B, kernel p (M p) a b) ≤
        ∑ q ∈ S, ∑ a ∈ B, ∑ b ∈ B, kernel q (M q) a b :=
      Finset.single_le_sum (fun q hq => kernel_sum_nonneg (hS q hq) (M q) B (fun a ha => hA a (hB ha))) hp
    rw [← exchange B S] at hlo
    apply hlo.trans
    calc
      _ ≤ ∑ a ∈ B, (S.card : ℝ) * R := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          _ ≤ ∑ b ∈ B, if b = a then (∑ q ∈ S, kernel q (M q) a a) else 0 := by
            apply Finset.sum_le_sum
            intro b hb
            by_cases hba : b = a
            · simp [hba]
            · simp only [if_neg hba]
              exact hKoff (hB ha) (hB hb) (Ne.symm hba)
          _ = ∑ q ∈ S, kernel q (M q) a a := by simp [ha]
          _ ≤ _ := hKdiag a
      _ = _ := by simp; ring
  let t : ℝ := R / (4 * S.card)
  have ht : 0 < t := div_pos hR (by positivity)
  have htR : t * (4 * (S.card : ℝ)^2) = (S.card : ℝ) * R := by
    dsimp [t]
    field_simp
  let T : ℕ → ℕ → Finset ℕ := fun p i => A.filter (fun j => t ≤ cross p i j)
  have hT {p i : ℕ} (hp : p ∈ S) (hi : i ∈ A) : (T p i).card ≤ 4 * S.card ^ 2 := by
    have hsub : T p i ⊆ A := Finset.filter_subset _ _
    have hl : t * ((T p i).card : ℝ)^2 ≤
        ∑ a ∈ T p i, ∑ b ∈ T p i, kernel p (M p) a b := by
      calc
        _ = ∑ a ∈ T p i, ∑ b ∈ T p i, t := by simp; ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a ha
          apply Finset.sum_le_sum
          intro b hb
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          exact (le_min ha'.2 hb'.2).trans
            (min_cross_le_kernel (hS p hp) (hA i hi) (hA a ha'.1) (hA b hb'.1)
              (ht.trans_le ha'.2) (ht.trans_le hb'.2) (hd hi ha'.1) (hd hi hb'.1))
    have hh := hl.trans (henergy hsub hp)
    have hm : (0 : ℝ) ≤ (T p i).card := Nat.cast_nonneg _
    have hb : ((T p i).card : ℝ) ≤ 4 * (S.card : ℝ)^2 := by
      rw [mul_assoc, ← htR] at hh
      rcases eq_or_lt_of_le hm with hz | hmpos
      · rw [← hz]; positivity
      · have hz : ((T p i).card : ℝ) * (t * (T p i).card) ≤
            ((T p i).card : ℝ) * (t * (4 * (S.card : ℝ)^2)) := by nlinarith [hh]
        exact (mul_le_mul_iff_right₀ ht).mp ((mul_le_mul_iff_right₀ hmpos).mp hz)
    exact_mod_cast hb
  have hcover : A ⊆ S.biUnion (fun p => T p u ∪ T p v) := by
    intro x hx
    by_contra hnot
    have hux : C u x < (S.card : ℝ) * t := by
      calc
        _ < ∑ p ∈ S, t := by
          apply Finset.sum_lt_sum
          · intro p hp
            have : cross p u x < t := by
              by_contra h
              apply hnot
              apply Finset.mem_biUnion.mpr
              exact ⟨p,hp,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, le_of_not_gt h⟩)⟩
            exact this.le
          · obtain ⟨p,hp⟩ := hSne
            refine ⟨p,hp,?_⟩
            by_contra h
            apply hnot
            exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, le_of_not_gt h⟩)⟩
        _ = _ := by simp
    have hvx : C v x < (S.card : ℝ) * t := by
      calc
        _ < ∑ p ∈ S, t := by
          apply Finset.sum_lt_sum
          · intro p hp
            have : cross p v x < t := by
              by_contra h
              apply hnot
              exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, le_of_not_gt h⟩)⟩
            exact this.le
          · obtain ⟨p,hp⟩ := hSne
            refine ⟨p,hp,?_⟩
            by_contra h
            apply hnot
            exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, le_of_not_gt h⟩)⟩
        _ = _ := by simp
    have htri : R ≤ 2 * (C u x + C v x) := by
      dsimp [R]
      rw [hClog hu hv, hClog hu hx, hClog hv hx]
      exact log_ratio_den_triangle (hA u hu) (hA v hv) (hA x hx)
    have heq : 4 * ((S.card : ℝ) * t) = R := by
      dsimp [t]
      field_simp
    linarith
  have hbound : A.card ≤ 8 * S.card ^ 3 := by
    calc
      A.card ≤ (S.biUnion (fun p => T p u ∪ T p v)).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ S, (T p u ∪ T p v).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ S, (4 * S.card ^ 2 + 4 * S.card ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hT hp hu) (hT hp hv))
      _ = _ := by simp; ring
  omega

/-- A possible zero vertex costs at most one additional element. -/
theorem card_bound (A : Finset ℕ) :
    A.card ≤ 2 + 8 * (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card ^ 3 := by
  classical
  let P : ℕ := ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)
  have hP : P ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro ab hab
    have := (Finset.mem_offDiag.mp hab).2.2
    dsimp
    omega
  have hS : ∀ p ∈ P.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hB : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    have := (Finset.mem_erase.mp ha).1
    omega
  have hAS : ∀ a ∈ A.erase 0, ∀ b ∈ A.erase 0, a ≠ b → (a+b).primeFactors ⊆ P.primeFactors := by
    intro a ha b hb hab
    apply Nat.primeFactors_mono _ hP
    exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2) (a := (a,b)) (s := A.offDiag)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩)
  have hh := positive_card_bound (A.erase 0) P.primeFactors hB hS hAS
  have hc : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [Finset.erase_eq_of_notMem hz]
  change A.card ≤ 2 + 8 * P.primeFactors.card ^ 3
  omega

end Erdos126Proof
