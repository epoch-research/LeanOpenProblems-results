import Submission.High

/-!
# Closing a fragment to obtain a packing block

Set `q = 2^n - b`. A word with digit sum `h*q` satisfies the transfer
identity with input and output counts both `h`. Thus its *unweighted*
signed sum is `s*h`. Adding `3*q` to every weight makes all weights positive
and changes the resulting multiple of `q` from `h` to `(1+3*s)*h`.
-/
namespace SumWalk

private theorem equalTransfer {s : ℤ} (f : Fragment s) (h : ℤ) (e : Fin f.n → ℤ)
    (he : Ternary e) (hd : dot e f.d = h*(2^f.n-f.b)) :
    ((∑ i, e i) = s*h) ∧ (h = 0 → ∀ i, e i = 0) := by
  by_cases hp : 0 ≤ h
  · have ht := f.transfer h h e hp he (by linear_combination hd)
    exact ⟨ht.2.1 rfl, ht.2.2⟩
  · let e' := fun i => -e i
    have he' : Ternary e' := fun i => (abs_neg _).le.trans (he i)
    have hd' : dot e' f.d = -dot e f.d := by simp [e', dot, Finset.sum_neg_distrib]
    have hx := f.transfer (-h) (-h) e' (by omega) he' (by rw [hd']; linear_combination -hd)
    have hs := hx.2.1 rfl
    simp only [e', Finset.sum_neg_distrib, mul_neg] at hs
    exact ⟨by omega, by omega⟩

theorem packOfHigh (B : ℕ) (f : Fragment ((B:ℤ)+1))
    (hl : (2:ℤ)^f.n ≤ 4*f.b) (hu : 2*f.b ≤ (2:ℤ)^f.n) : Nonempty (PackingBlock B) := by
  let q := (2:ℤ)^f.n - f.b
  have hq : 0 < q := by dsimp [q]; linarith only [f.bpos,hu]
  have hc : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hp : 0 < q.toNat := by omega
  refine ⟨{ n := f.n, q := q.toNat, pos := hp, saving := ?_,
            w := fun i => f.d i + 3*q, bounds := ?_, carry := ?_ }⟩
  · have hs : (4:ℤ)*q.toNat ≤ 3*2^f.n := by rw [hc]; dsimp [q]; linarith only [hl]
    exact_mod_cast hs
  · intro i
    have ha := abs_le.mp (f.dbound i)
    rw [hc]
    dsimp [q] at hq ⊢
    constructor <;> linarith only [ha.1, ha.2, hu, hq]
  · intro e t he hz
    rw [hc] at hz
    have hz' : dot e f.d + (∑ i, e i)*(3*q) = t*q := by
      simpa only [dot, mul_add, Finset.sum_add_distrib, Finset.sum_mul] using hz
    let h := t - 3 * ∑ i, e i
    have hd : dot e f.d = h*((2:ℤ)^f.n-f.b) := by
      change dot e f.d = (t-3*∑ i, e i)*q
      linear_combination hz'
    obtain ⟨hs,hzero⟩ := equalTransfer f h e he hd
    by_cases h0 : h = 0
    · exact Or.inl (hzero h0)
    · right
      have ht : t = (1+3*((B:ℤ)+1))*h := by
        have heq : t = h + 3*∑ i, e i := by dsimp only [h]; ring
        rw [heq, hs]; ring
      rw [ht, abs_mul, abs_of_pos (show 0 < 1+3*((B:ℤ)+1) by positivity)]
      have h1 : (1:ℤ) ≤ |h| := by have := abs_pos.mpr h0; omega
      calc
        (B:ℤ) < 1+3*((B:ℤ)+1) := by omega
        _ ≤ (1+3*((B:ℤ)+1))*|h| := le_mul_of_one_le_right (by positivity) h1

theorem blocksExist (B : ℕ) : Nonempty (PackingBlock B) := by
  obtain ⟨f, hl, hu⟩ := highFragment B
  exact packOfHigh B f hl hu

end SumWalk
