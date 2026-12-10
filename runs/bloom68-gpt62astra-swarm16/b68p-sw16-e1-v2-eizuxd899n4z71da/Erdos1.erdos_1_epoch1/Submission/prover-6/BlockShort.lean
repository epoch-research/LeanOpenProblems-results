import FormalConjecturesUtil

/-! A cyclic odd block and its short integer strings. -/
namespace CyclicPack

/-- Consecutive short edges starting at integral entries alternate signs as long
as a nonzero entry has already appeared. -/
private theorem next_neg_of_pos {a b : ℚ} (ha : ∃ k : ℤ, a = k)
    (h : |a + b / 2| < 1) (hp : 0 < a) : b < 0 := by
  obtain ⟨k, rfl⟩ := ha
  have hk : (0 : ℤ) < k := by exact_mod_cast hp
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  linarith [(abs_lt.mp h).2]

private theorem next_pos_of_neg {a b : ℚ} (ha : ∃ k : ℤ, a = k)
    (h : |a + b / 2| < 1) (hn : a < 0) : 0 < b := by
  obtain ⟨k, rfl⟩ := ha
  have hk : k < (0 : ℤ) := by exact_mod_cast hn
  have hk' : (k : ℚ) ≤ -1 := by exact_mod_cast (show k ≤ (-1 : ℤ) by omega)
  linarith [(abs_lt.mp h).1]

private theorem even_same_sign (k : ℕ) (f : Fin (2*k+1) → ℚ)
    (hi : ∀ i : Fin (2*k), ∃ j : ℤ, f i.castSucc = j)
    (hs : ∀ i : Fin (2*k), |f i.castSucc + f i.succ / 2| < 1) :
    (0 < f 0 → 0 < f (Fin.last _)) ∧ (f 0 < 0 → f (Fin.last _) < 0) := by
  have hprop : ∀ (j : ℕ) (hj : j ≤ k),
      (0 < f 0 → 0 < f ⟨2*j, by omega⟩) ∧
      (f 0 < 0 → f ⟨2*j, by omega⟩ < 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      obtain ⟨hp, hn⟩ := ih (show j ≤ k by omega)
      let a : Fin (2*k) := ⟨2*j, by omega⟩
      let b : Fin (2*k) := ⟨2*j+1, by omega⟩
      have hfinal : (b.succ : Fin (2*k+1)) = ⟨2*(j+1), by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [← hfinal]
      exact ⟨fun h => next_pos_of_neg (hi b) (hs b) (next_neg_of_pos (hi a) (hs a) (hp h)),
        fun h => next_neg_of_pos (hi b) (hs b) (next_pos_of_neg (hi a) (hs a) (hn h))⟩
  exact hprop k le_rfl

private theorem chain_short : ∀ (n : ℕ) (f : Fin (n+1) → ℚ)
    (_ : ∀ i : Fin n, ∃ j : ℤ, f i.castSucc = j)
    (_ : ∀ i : Fin n, |f i.castSucc + f i.succ / 2| < 1)
    (_ : |f (Fin.last n)| < 1),
    |f 0| ≤ 1 ∧ |∑ i, f i| < 1 ∧
      (0 < f 0 → 0 < ∑ i, f i) ∧ (f 0 < 0 → (∑ i, f i) < 0) ∧
      ((∑ i, f i) = 0 → f = 0) := by
  intro n
  induction n with
  | zero =>
    intro f _ _ hlast
    have h : |f 0| < 1 := hlast
    simpa using (show |f 0| ≤ 1 ∧ |f 0| < 1 ∧ (0 < f 0 → 0 < f 0) ∧
      (f 0 < 0 → f 0 < 0) ∧ (f 0 = 0 → f = 0) from
      ⟨h.le, h, id, id, fun hz => funext (fun i => by simpa [show i = 0 from Fin.ext (by omega)] using hz)⟩)
  | succ n ih =>
    intro f hi hs hlast
    let g : Fin (n+1) → ℚ := fun i => f i.succ
    obtain ⟨hb, hsum, hp, hn, hzero⟩ := ih g (fun i => hi i.succ) (fun i => hs i.succ) hlast
    obtain ⟨a, ha⟩ : ∃ a : ℤ, f 0 = a := hi 0
    have hstep : |f 0 + g 0 / 2| < 1 := hs 0
    have ha₁ : (a : ℚ) < 2 := by linarith [(abs_le.mp hb).1, (abs_lt.mp hstep).2]
    have ha₂ : -(2 : ℚ) < a := by linarith [(abs_le.mp hb).2, (abs_lt.mp hstep).1]
    have ha₃ : a < (2 : ℤ) := by exact_mod_cast ha₁
    have ha₄ : (-2 : ℤ) < a := by exact_mod_cast ha₂
    have hmain : (∑ i, f i) = f 0 + ∑ i, g i := Fin.sum_univ_succ f
    rw [hmain]
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with h | h | h
    · have hf : f 0 = -1 := by simp [ha, h]
      have H := hp (show 0 < g 0 by linarith [(abs_lt.mp hstep).1])
      rw [hf]; norm_num
      constructor
      · exact abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hsum).2]⟩
      · constructor
        · linarith [(abs_lt.mp hsum).2]
        · intro hz; exfalso; linarith [(abs_lt.mp hsum).2]
    · have hf : f 0 = 0 := by simp [ha, h]
      rw [hf]; simp only [abs_zero, zero_le_one, zero_add, lt_self_iff_false, false_implies,
        true_and]
      exact ⟨hsum, fun hz => funext <| Fin.cases hf (fun i => congrFun (hzero hz) i)⟩
    · have hf : f 0 = 1 := by simp [ha, h]
      have H := hn (show g 0 < 0 by linarith [(abs_lt.mp hstep).2])
      rw [hf]; norm_num
      constructor
      · exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hsum).1], by linarith⟩
      · constructor
        · linarith [(abs_lt.mp hsum).1]
        · intro hz; exfalso; linarith [(abs_lt.mp hsum).1]

/-- Odd cyclic block contraction with one unrestricted input coordinate. -/
theorem blockShort (k : ℕ) (f : Fin (2*k+1) → ℚ)
    (hi : ∀ i : Fin (2*k), ∃ j : ℤ, f i.castSucc = j)
    (hs : ∀ i, |f i + f (finRotate (2*k+1) i) / 2| < 1) :
    |∑ i, f i| < 1 ∧ ((∑ i, f i) = 0 → f = 0) := by
  have hstep (i : Fin (2*k)) : |f i.castSucc + f i.succ / 2| < 1 := by
    have heq : finRotate (2*k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simpa only [heq] using hs i.castSucc
  have wrap : |f (Fin.last _) + f 0 / 2| < 1 := by simpa only [finRotate_last] using hs (Fin.last _)
  obtain ⟨hp, hn⟩ := even_same_sign k f hi hstep
  have he : |f (Fin.last _)| < 1 := by
    rcases lt_trichotomy (f 0) 0 with h | h | h
    · rw [abs_of_neg (hn h)]; linarith [(abs_lt.mp wrap).1]
    · simpa [h] using wrap
    · rw [abs_of_pos (hp h)]; linarith [(abs_lt.mp wrap).2]
  have H := chain_short _ f hi hstep he
  exact ⟨H.2.1, H.2.2.2.2⟩

end CyclicPack
