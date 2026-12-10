import Mathlib

/-!
# A symmetric vertical patch with few nonzero sum representations

Encode the nonzero integers `i ∈ [-k,k]` by `i + (4*k+1)*i^3`.
The low digit recovers `i+j` from a pair sum, and the high digit recovers
`i^3+j^3`. These determine the unordered pair unless `i+j = 0`.
-/

namespace Erdos66.Patch

private def scale (k : ℕ) : ℕ := 4*k + 1
private def radius (k : ℕ) : ℕ := k + scale k * k^3
private def code (k : ℕ) (x : ℤ) : ℤ := x + (scale k : ℤ) * x^3

private lemma small_multiple {n : ℕ} {z : ℤ} (h : (n : ℤ) ∣ z) (hz : |z| < n) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
  exact hz

private lemma code_bound {k : ℕ} {x : ℤ} (hx : |x| ≤ k) : |code k x| ≤ (radius k : ℤ) := by
  calc
    _ ≤ |x| + |(scale k : ℤ) * x^3| := abs_add_le ..
    _ = |x| + (scale k : ℤ) * |x|^3 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_pow]
    _ ≤ (k : ℤ) + (scale k : ℤ) * (k : ℤ)^3 := by gcongr
    _ = (radius k : ℤ) := by simp [radius]

private lemma four_bound {a b c d m : ℤ} (ha : |a| ≤ m) (hb : |b| ≤ m)
    (hc : |c| ≤ m) (hd : |d| ≤ m) : |(a+b)-(c+d)| ≤ 4*m := by
  simp only [abs_le] at *
  omega

/-- First lift a pair-sum equality to the integers, then recover both moments. -/
private lemma code_moments {k p : ℕ} (hp : 4 * radius k < p) {a b c d : ℤ}
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hc : |c| ≤ k) (hd : |d| ≤ k)
    (h : (code k a : ZMod p) + (code k b : ZMod p) =
         (code k c : ZMod p) + (code k d : ZMod p)) :
    a + b = c + d ∧ a^3 + b^3 = c^3 + d^3 := by
  have hcast : ((code k c + code k d : ℤ) : ZMod p) = ((code k a + code k b : ℤ) : ZMod p) := by
    simpa only [Int.cast_add] using h.symm
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have hpr : 4 * (radius k : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hcode := small_multiple hdiv (lt_of_le_of_lt
    (four_bound (code_bound ha) (code_bound hb) (code_bound hc) (code_bound hd)) hpr)
  dsimp only [code] at hcode
  have hsdiv : (scale k : ℤ) ∣ (a+b)-(c+d) := by
    refine ⟨(c^3 + d^3) - (a^3 + b^3), ?_⟩
    linear_combination hcode
  have hslt : 4 * (k : ℤ) < (scale k : ℤ) := by simp [scale]
  have hsum := sub_eq_zero.mp (small_multiple hsdiv ((four_bound ha hb hc hd).trans_lt hslt))
  refine ⟨hsum, ?_⟩
  have hn : (scale k : ℤ) ≠ 0 := ne_of_gt (lt_of_le_of_lt (by positivity) hslt)
  apply mul_left_cancel₀ hn
  linear_combination hcode - hsum

private lemma moment_rigidity {a b c d : ℤ} (hs : a+b = c+d)
    (hc : a^3+b^3 = c^3+d^3) (hn : a+b ≠ 0) : a = c ∨ a = d := by
  have hfac : 3 * (a+b) * (a-c) * (a-d) = 0 := by
    have hd : d = a+b-c := by omega
    rw [hd] at hc ⊢
    linear_combination hc
  simpa [mul_eq_zero, hn, sub_eq_zero] using hfac

/-- The construction already works for arbitrary moduli beyond a quartic bound. -/
theorem exists_patch_of_large (k p : ℕ) (hp : 4 * (k + (4*k+1)*k^3) < p) :
    ∃ V : Finset (ZMod p), V.card = 2*k ∧ (∀ x, x ∈ V → -x ∈ V) ∧
      ∀ t : ZMod p, t ≠ 0 → (V.filter (fun x => t - x ∈ V)).card ≤ 2 := by
  classical
  let S := (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0
  let f : ℤ → ZMod p := fun a => (code k a : ZMod p)
  let V := S.image f
  have hb {a : ℤ} (ha : a ∈ S) : |a| ≤ k :=
    abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_of_mem_erase ha))
  have hneg (a : ℤ) : f (-a) = -f a := by
    have h : code k (-a) = -code k a := by unfold code; ring
    simp [f, h]
  have hnegS {a : ℤ} (ha : a ∈ S) : -a ∈ S := by
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp ha
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn f (↑S) := by
    intro a ha b hb' heq
    have hz : |(0 : ℤ)| ≤ (k : ℤ) := by simp
    have h := code_moments hp (hb ha) hz (hb hb') hz (by
      change f a + f 0 = f b + f 0
      rw [heq])
    simpa using h.1
  refine ⟨V, ?_, ?_, ?_⟩
  · change (S.image f).card = _
    rw [Finset.card_image_of_injOn hinj]
    have hz : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp
    rw [show S = (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 from rfl,
        Finset.card_erase_of_mem hz, Int.card_Icc]
    omega
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨-a, hnegS ha, hneg a⟩
  · intro t ht
    let W := V.filter (fun x => t - x ∈ V)
    change W.card ≤ 2
    by_cases hW : W.Nonempty
    · obtain ⟨y, hy⟩ := hW
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_filter.mp hy
      obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp hy₁
      obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp hy₂
      have hcd : f c + f d = t := by rw [hcy, hdy]; abel
      refine (Finset.card_le_card (t := ({f c, f d} : Finset (ZMod p))) ?_).trans Finset.card_le_two
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx₁
      obtain ⟨b, hb', hbx⟩ := Finset.mem_image.mp hx₂
      have hab : f a + f b = t := by rw [hax, hbx]; abel
      have hm := code_moments hp (hb ha) (hb hb') (hb hc) (hb hd) (hab.trans hcd.symm)
      have hn : a+b ≠ 0 := by
        intro he
        have he' : b = -a := by omega
        apply ht
        rw [← hab, he', hneg, add_neg_cancel]
      rw [← hax]
      rcases moment_rigidity hm.1 hm.2 hn with he | he <;> simp [he]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hW]

theorem exists_patch (k : ℕ) : ∃ N, ∀ p : ℕ, N ≤ p → p.Prime →
    ∃ V : Finset (ZMod p), V.card = 2*k ∧ (∀ x, x ∈ V → -x ∈ V) ∧
      ∀ t : ZMod p, t ≠ 0 → (V.filter (fun x => t - x ∈ V)).card ≤ 2 := by
  exact ⟨4 * (k + (4*k+1)*k^3) + 1, fun p hp _ => exists_patch_of_large k p (by omega)⟩

end Erdos66.Patch
