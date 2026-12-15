import Submission.AvBase

/-! # Disjoint centered marks on residue classes -/

open Finset Real

namespace Erdos5.Av

structure Marks (p k : ℕ) (W : ℕ → ℕ) (x : Fin k → ℕ → ℝ) : Prop where
  per : ∀ i, ∀ u v : ℕ, u ≡ v [MOD p] → x i u = x i v
  bound : ∀ i n, |x i n| ≤ 1
  mass : ∀ i, ∑ n ∈ range p, |x i n| ≤ 2
  mean : ∀ i, ∑ n ∈ range p, x i n = 0
  square : ∀ i, 1 + 1 / (p : ℝ) ≤ (∑ n ∈ range p, (x i n)^2) ∧
    (∑ n ∈ range p, (x i n)^2) ≤ 1 + 4 * k / (p : ℝ)
  cross : ∀ i j, i ≠ j → ∀ n, x i n * x j n = 0
  target : ∀ i j : Fin k, ∀ n : ℕ, p ∣ n + W j.val → x i n = if i = j then -1 else 0
  gentle : ∀ (i : Fin k) (n : ℕ), ¬p ∣ n + W i.val → |x i n| ≤ 4*k/(p:ℝ)

/-- The block for `i` consists of the residues `-W * (i + a*k)` for `0 ≤ a ≤ s`.
Its distinguished element is the one with `a = 0`. -/
private lemma mark_blocks {p k W s : ℕ} (hk : 1 ≤ k) (hs : (s+1)*k ≤ p) (hw : p.Coprime W) :
    ∃ (A : Fin k → Finset ℕ) (r : Fin k → ℕ),
      (∀ i, A i ⊆ range p) ∧ (∀ i, (A i).card = s + 1) ∧ (∀ i, r i ∈ A i) ∧
      (∀ i j n, n ∈ A i → n ∈ A j → i = j) ∧
      (∀ (j : Fin k) n, p ∣ n + W*j.val → n % p = r j) ∧
      (∀ i : Fin k, p ∣ r i + W*i.val) := by
  have hp : 0 < p := (Nat.mul_pos (Nat.succ_pos s) hk).trans_le hs
  let f (a : ℕ) := ((p - 1) * (W*a)) % p
  have hlt (a) : f a < p := Nat.mod_lt _ hp
  have hf (a) : f a + W*a ≡ 0 [MOD p] := by
    refine ((Nat.mod_modEq ((p - 1) * (W*a)) p).add_right _).trans ?_
    rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
    exact (dvd_mul_right p _).modEq_zero_nat
  have inj {a b} (ha : a < p) (hb : b < p) (h : f a = f b) : a = b := by
    have e := (hf a).trans (hf b).symm
    rw [h] at e
    exact (Nat.ModEq.cancel_left_of_coprime hw (Nat.ModEq.rfl.add_left_cancel e)).eq_of_lt_of_lt ha hb
  let B (i : Fin k) (a : ℕ) := f (i.val + a*k)
  have hidx (i : Fin k) {a : ℕ} (ha : a ∈ range (s+1)) : i.val + a*k < p := by
    calc
      _ < (a+1)*k := by rw [Nat.succ_mul, add_comm]; exact Nat.add_lt_add_left i.isLt _
      _ ≤ (s+1)*k := Nat.mul_le_mul_right _ (mem_range.mp ha)
      _ ≤ p := hs
  have hB (i j : Fin k) {a b : ℕ} (ha : a ∈ range (s+1)) (hb : b ∈ range (s+1))
      (e : B i a = B j b) : i = j ∧ a = b := by
    have h := inj (hidx i ha) (hidx j hb) e
    have hij : i = j := Fin.ext (by
      simpa only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
        using congrArg (· % k) h)
    subst j
    exact ⟨rfl, Nat.mul_right_cancel hk (Nat.add_left_cancel h)⟩
  refine ⟨fun i => (range (s+1)).image (B i), fun i => f i.val, ?_, ?_, ?_, ?_, ?_, fun i => Nat.modEq_zero_iff_dvd.mp (hf i.val)⟩
  · intro i n hn
    obtain ⟨a, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (hlt _)
  · intro i
    rw [card_image_iff.mpr, card_range]
    exact fun a ha b hb e => (hB i i ha hb e).2
  · intro i
    exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos s), by simp [B]⟩
  · intro i j n hi hj
    obtain ⟨a, ha, ea⟩ := mem_image.mp hi
    obtain ⟨b, hb, eb⟩ := mem_image.mp hj
    exact (hB i j ha hb (ea.trans eb.symm)).1
  · intro j n hn
    have e : n ≡ f j.val [MOD p] :=
      Nat.ModEq.rfl.add_right_cancel (hn.modEq_zero_nat.trans (hf j.val).symm)
    exact Eq.trans e (Nat.mod_eq_of_lt (hlt _))

theorem marks {p k W : ℕ} (hk : 1 ≤ k) (hp : 4*k < p) (hw : p.Coprime W) :
    ∃ x : Fin k → ℕ → ℝ, Marks p k (fun n => W*n) x := by
  let s := p / k - 1
  have hfour : 4 ≤ p / k := (Nat.le_div_iff_mul_le hk).mpr hp.le
  have hs : 0 < s := by omega
  have hsize : (s+1)*k ≤ p := (Nat.le_div_iff_mul_le hk).mp (by omega)
  have hsp : s ≤ p := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have hps : p ≤ 4*k*s := by
    have h : p < (s+2)*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    rw [add_mul, mul_comm s k] at h
    rw [mul_assoc]
    omega
  obtain ⟨A, r, hsub, hcard, hr, hdis, htarget, hforbid⟩ := mark_blocks hk hsize hw
  let c : ℝ := 1 / (s : ℝ)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (hs.trans_le hsp)
  have hc : 0 < c := one_div_pos.mpr hs'
  have hc1 : c ≤ 1 := (div_le_iff₀ hs').mpr (by rw [one_mul]; exact_mod_cast hs)
  have hsc : (s : ℝ) * c = 1 := by unfold c; field_simp
  let x (i : Fin k) (n : ℕ) : ℝ :=
    if n % p ∈ A i then (if n % p = r i then -1 else c) else 0
  have hsum (i : Fin k) (g : ℝ → ℝ) (hg : g 0 = 0) :
      ∑ n ∈ range p, g (x i n) = g (-1) + (s : ℝ) * g c := by
    calc
      _ = ∑ n ∈ A i, g (x i n) := (sum_subset (hsub i) fun n hn h => by
        simp only [x, Nat.mod_eq_of_lt (mem_range.mp hn), if_neg h, hg]).symm
      _ = g (-1) + ∑ _n ∈ (A i).erase (r i), g c := by
        rw [← add_sum_erase _ _ (hr i)]
        refine congrArg₂ (· + ·) ?_ (sum_congr rfl ?_)
        · simp [x, Nat.mod_eq_of_lt (mem_range.mp (hsub i (hr i))), hr i]
        · intro n hn
          obtain ⟨hne, hm⟩ := mem_erase.mp hn
          simp [x, Nat.mod_eq_of_lt (mem_range.mp (hsub i hm)), hm, hne]
      _ = _ := by simp [sum_const, card_erase_of_mem (hr i), hcard, nsmul_eq_mul]
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u v h
    change u % p = v % p at h
    simp only [x, h]
  · intro i n
    unfold x
    split_ifs <;> norm_num [abs_of_pos hc, hc1]
  · intro i
    rw [hsum i (fun t => |t|) abs_zero, abs_of_pos hc, hsc]
    norm_num
  · intro i
    rw [hsum i (fun t => t) rfl, hsc]
    norm_num
  · intro i
    have hsq : ∑ n ∈ range p, (x i n)^2 = 1 + c := by
      rw [hsum i (fun t => t^2) (by norm_num), neg_one_sq, sq, ← mul_assoc, hsc, one_mul]
    rw [hsq]
    constructor
    · gcongr
      exact one_div_le_one_div_of_le hs' (by exact_mod_cast hsp)
    · apply add_le_add_right
      exact (div_le_div_iff₀ hs' hp').mpr (by rw [one_mul]; exact_mod_cast hps)
  · intro i j hij n
    by_cases hi : n % p ∈ A i
    · have hj : n % p ∉ A j := fun hj => hij (hdis i j _ hi hj)
      simp only [x, if_neg hj, mul_zero]
    · simp only [x, if_neg hi, zero_mul]
  · intro i j n hn
    by_cases hij : i = j
    · subst j
      simp [x, htarget i n hn, hr i]
    · have hi : r j ∉ A i := fun hi => hij (hdis i j _ hi (hr j))
      simp [x, htarget j n hn, hi, hij]
  · intro i n hn
    have hne : n % p ≠ r i := by
      intro he
      exact hn (((Nat.mod_modEq n p).add_right _).dvd_iff (dvd_refl p) |>.mp (he.symm ▸ hforbid i))
    simp only [x, if_neg hne]
    split
    · rw [abs_of_pos hc]
      exact (div_le_div_iff₀ hs' hp').mpr (by rw [one_mul]; exact_mod_cast hps)
    · rw [abs_zero]; positivity

end Erdos5.Av
