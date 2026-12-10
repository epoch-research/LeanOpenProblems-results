import Submission.Erdos713.BoolNetCommon

/-! Completion of a partial Latin square and normalization of its rows.
Four good cells imply that the quotient of the corresponding two rows squares to the identity at
that column. Averaging controls Hamming defects of both involutions and commuting pairs. -/

namespace Erdos713.BoolNet

open scoped Classical

namespace Latin
variable {X : Type*} [Fintype X]

lemma extend_rows (t : PartialLatin X) :
    ∃ L : X → Equiv.Perm X, ∀ i x, t.filled i x → L i x = t.val i x := by
  classical
  have each (i : X) : ∃ l : Equiv.Perm X, ∀ x, t.filled i x → l x = t.val i x := by
    let f (x : {x // t.filled i x}) : X := x.1
    let g (x : {x // t.filled i x}) : X := t.val i x.1
    have hf : Function.Injective f := Subtype.val_injective
    have hg : Function.Injective g := fun x y h => Subtype.ext (t.row_inj x.2 y.2 h)
    obtain ⟨l, h⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    exact ⟨l, fun x hx => h ⟨x,hx⟩⟩
  choose L hL using each
  exact ⟨L,hL⟩

lemma avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x _ => h x

lemma avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_comp (p : Equiv.Perm X) (f : X → ℝ) : avg (fun x => f (p x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp p f]

lemma avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  have hN : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma exists_le_avg [Nonempty X] (f : X → ℝ) : ∃ b, f b ≤ avg f := by
  have hp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hle : ∑ x, f x ≤ ∑ _x : X, avg f := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
    field_simp
    rfl
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty hle
  exact ⟨x, hx⟩

/-- Distance from the identity of the square of a row quotient, bounded by the row holes. -/
lemma pair_bound (t : PartialLatin X) (L : X → Equiv.Perm X)
    (hL : ∀ i x, t.filled i x → L i x = t.val i x) (i j : X) :
    ham ((L i)⁻¹ * L j * ((L i)⁻¹ * L j)) 1 ≤
    miss (t.filled i) + miss (t.filled j) + miss (t.filled i) + miss (t.filled j) := by
  classical
  let p := (L i)⁻¹ * L j
  let u (k x : X) : ℝ := if t.filled k x then 0 else 1
  have hsq (x : X) (hi : t.filled i x) (hj : t.filled j x)
      (hiy : t.filled i (p x)) (hjy : t.filled j (p x)) : p (p x) = x := by
    have h0 : L i (p x) = L j x := by simp [p]
    have h1 := t.swap hiy hj hi hjy ((hL i _ hiy).symm.trans (h0.trans (hL j x hj)))
    change (L i).symm (L j (p x)) = x
    rw [Equiv.symm_apply_eq, hL j _ hjy, hL i x hi]
    exact h1.symm
  change avg (fun x => if p (p x) = x then (0:ℝ) else 1) ≤ _
  calc
    _ ≤ avg (fun x => u i x + u j x + u i (p x) + u j (p x)) := by
      apply avg_mono
      intro x
      by_cases hi : t.filled i x <;> by_cases hj : t.filled j x <;>
        by_cases hiy : t.filled i (p x) <;> by_cases hjy : t.filled j (p x) <;>
        simp [u, hi, hj, hiy, hjy, hsq] <;> split <;> norm_num
    _ = _ := by rw [avg_add, avg_add, avg_add, avg_comp, avg_comp]; rfl

lemma square_bound [Nonempty X] (t : PartialLatin X) (L : X → Equiv.Perm X)
    (hL : ∀ i x, t.filled i x → L i x = t.val i x) :
    (avg fun i => avg fun j => ham ((L i)⁻¹ * L j * ((L i)⁻¹ * L j)) 1) ≤ 4 * t.holes := by
  calc
    _ ≤ avg (fun i => avg (fun j => miss (t.filled i) + miss (t.filled j) +
        miss (t.filled i) + miss (t.filled j))) := by
      exact avg_mono (fun i => avg_mono (fun j => pair_bound t L hL i j))
    _ = _ := by simp only [avg_add, avg_const, PartialLatin.holes]; ring

lemma ham_symm (a b : Equiv.Perm X) : ham a b = ham b a := by
  simp only [ham, eq_comm]

lemma ham_tri (a b c : Equiv.Perm X) : ham a c ≤ ham a b + ham b c := by
  classical
  unfold ham miss
  rw [←avg_add]
  apply avg_mono
  intro x
  by_cases h : a x = b x <;> by_cases h' : b x = c x <;>
    simp [h,h'] <;> split <;> norm_num

lemma ham_right (a b k : Equiv.Perm X) : ham (a*k) (b*k) = ham a b := by
  classical
  exact avg_comp k (fun x => if a x = b x then (0:ℝ) else 1)

lemma ham_inv_sq (a : Equiv.Perm X) : ham a a⁻¹ = ham (a*a) 1 := by
  simpa using (ham_right a a⁻¹ a).symm

lemma commute_bound (a b : Equiv.Perm X) :
    ham (a*b) (b*a) ≤ ham (a*a) 1 + ham (b*b) 1 + ham (a⁻¹*b*(a⁻¹*b)) 1 := by
  have h0 := ham_tri (a*b) (a⁻¹*b) (b*a)
  have h1 := ham_tri (a⁻¹*b) (b⁻¹*a) (b*a)
  rw [ham_right, ham_inv_sq] at h0
  have h2 : ham (a⁻¹*b) (b⁻¹*a) = ham (a⁻¹*b*(a⁻¹*b)) 1 := by
    simpa only [mul_inv_rev, inv_inv] using ham_inv_sq (a⁻¹*b)
  rw [h2, ham_right, ham_symm b⁻¹, ham_inv_sq] at h1
  linarith

end Latin

/-- Choose a base row and divide all rows by this row on the left. The resulting family
has the same filled cells, and its average square and commutation defects are small. -/
theorem PartialLatin.toNormRows {X : Type*} [Fintype X] [Nonempty X] (t : PartialLatin X)
    (hh : t.holes ≤ (1:ℝ)/10^26) : Nonempty (NormRows X) := by
  classical
  obtain ⟨L,hL⟩ := Latin.extend_rows t
  have h4 := Latin.square_bound t L hL
  obtain ⟨b,hb⟩ := Latin.exists_le_avg (fun i => avg fun j => ham ((L i)⁻¹ * L j * ((L i)⁻¹ * L j)) 1)
  let S (i : X) := (L b)⁻¹ * L i
  have hb' : (avg fun i => ham (S i * S i) 1) ≤ 4 * t.holes := hb.trans h4
  have heq (i j) : (S i)⁻¹ * S j = (L i)⁻¹ * L j := by dsimp [S]; group
  refine ⟨⟨S,t.filled, ?_, ?_, ?_, ?_⟩⟩
  · intro i j k hi hk h
    have he : L i j = L k j := ((L b)⁻¹).injective h
    rw [hL i j hi, hL k j hk] at he
    exact t.col_inj hi hk he
  · exact hh.trans (by norm_num)
  · calc
      _ ≤ 4*t.holes := hb'
      _ ≤ _ := by linarith
  · calc
      _ ≤ avg (fun i => avg fun j => ham (S i * S i) 1 + ham (S j * S j) 1 +
          ham ((L i)⁻¹ * L j * ((L i)⁻¹ * L j)) 1) := by
        apply Latin.avg_mono
        intro i
        apply Latin.avg_mono
        intro j
        simpa only [heq] using Latin.commute_bound (S i) (S j)
      _ ≤ _ := by simp only [Latin.avg_add, Latin.avg_const]; linarith

end Erdos713.BoolNet
