import Submission.VW.Layout
import Submission.VW.Flip

/-!
# Hard and soft flip dockets

A hard docket names a physical progression and a target. A soft docket only
names a price, a payload word of that price, a guard word and a target. All
physical progressions represented by the same docket query the same flip bits.
-/

namespace VW

open Finset PolyPrice

/-- For a fixed price, independently choose a word, a guard name and a target. -/
private abbrev Fibre (G : Type*) (p k D j : ℕ) [Fact p.Prime] :=
  ↥(cat p k D j) × G × Bool

private abbrev Index (H G : Type*) (p k D : ℕ) [Fact p.Prime] :=
  (H × Bool) ⊕ (Σ j : Icc 1 (D + 1), Fibre G p k D j.val)

private def exposure {H G : Type*} {p k D : ℕ} [Fact p.Prime] : Index H G p k D → ℕ :=
  Sum.elim (fun _ ↦ k / 8) (fun i ↦ (k / (2*D)) * i.1.val)

/-- Sum the charges over targets and then prices. At price `j`, the factor
`p^(2*j)` in the word count combines with the exposure to give `softUnit^j`. -/
private theorem docketCost_le {H G : Type*} [Fintype H] [Fintype G] {N p k D T J : ℕ}
    [Fact p.Prime] (hH : Fintype.card H ≤ N^2) (hG : Fintype.card G ≤ T)
    (hkp : k < p) (hDk : D < k) (hJ : 2 ≤ J) (hu : softUnit p k D J ≤ 1) :
    (∑ i : Index H G p k D,
      (if i.isLeft then 1 / (J : ℝ) else 1 - 1 / (J : ℝ)) ^ exposure i) ≤
      flipCost N p k D T J := by
  classical
  let b := 1 - 1 / (J : ℝ)
  let K := k^(D+1) * (D+1)^(D+1)
  have hJ₁ : 1 ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one₀ (by linarith)).mpr hJ₁)
  have hu₀ : 0 ≤ softUnit p k D J := mul_nonneg (sq_nonneg _) (pow_nonneg hb _)
  have hcount (j : ℕ) : Fintype.card (Fibre G p k D j) ≤ 2*T*K * p^(2*j) := calc
    _ = (cat p k D j).card * (Fintype.card G * 2) := by simp [Fibre]
    _ ≤ (K * p^(2*j)) * (T*2) := Nat.mul_le_mul (card_cat_le hkp hDk j) (Nat.mul_le_mul_right 2 hG)
    _ = _ := by ac_rfl
  have hprice (j : Icc 1 (D+1)) :
      (Fintype.card (Fibre G p k D j.val) : ℝ) * b ^ ((k / (2*D)) * j.val) ≤
      ((2*T*K : ℕ) : ℝ) * softUnit p k D J := calc
    _ ≤ (((2*T*K : ℕ) : ℝ) * (p : ℝ)^(2*j.val)) * b ^ ((k / (2*D)) * j.val) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount j.val) (pow_nonneg hb _)
    _ = ((2*T*K : ℕ) : ℝ) * (softUnit p k D J)^j.val := by
      simp only [softUnit, b, mul_pow, pow_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hu₀ hu (Nat.ne_of_gt (mem_Icc.mp j.property).1)) (Nat.cast_nonneg _)
  have hhard : (Fintype.card (H × Bool) : ℝ) * (1 / (J : ℝ))^(k/8) ≤
      2*(N : ℝ)^2 * (1 / (J : ℝ))^(k/8) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (calc
      Fintype.card (H × Bool) = 2 * Fintype.card H := by simp [Nat.mul_comm]
      _ ≤ 2 * N^2 := Nat.mul_le_mul_left 2 hH)
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, if_true, if_false, exposure,
    Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul, flipCost]
  apply add_le_add hhard
  calc
    _ ≤ ∑ _j : Icc 1 (D+1), ((2*T*K : ℕ) : ℝ) * softUnit p k D J :=
      sum_le_sum fun j _ ↦ hprice j
    _ = _ := by simp [K]; ring

/-- Projecting addresses onto their payloads can only shrink the support. -/
private theorem soft_exposure_le {α : Type*} [DecidableEq α] {p k D j : ℕ} [Fact p.Prime]
    (hD : 0 < D) (hkp : k < p) {w : Word p k} (hw : w ∈ cat p k D j) (g : Fin k → α) :
    (k / (2*D)) * j ≤ (univ.image fun t ↦ (g t, w t)).card := by
  classical
  calc
    _ ≤ (univ.image w).card := by
      apply Nat.le_of_mul_le_mul_left (c := 2*D) _ (by omega)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right j (Nat.mul_div_le k (2*D))).trans (support_bound hkp hw)
    _ ≤ _ := by
      simpa only [image_image, Function.comp_def] using
        (card_image_le (s := univ.image fun t ↦ (g t, w t)) (f := Prod.snd))

private theorem color_ne_of_mismatch :
    ∀ b x z : Bool, x ≠ Bool.xor b z → Bool.xor b x ≠ z := by decide

/-- One flip table suffices for every classified progression. The coloring at
`n` is the guard bit at its cell XOR the flip bit at its full address. -/
theorem exists_coloring_of_dockets {m k r p L J : ℕ} [Fact p.Prime] (s : Setting m k r p L J)
    (B : Finset ℝ) (β : Key (m^2) → Bool)
    (hclass : ∀ v ∈ params k (p^(m^2)),
      HardSupport (m := m) (k := k) (p := p) (L := L) B β v.1 v.2 ∨
        IsPolyWord (2*m) (packet (payload m p L k) k v.1 v.2))
    (hnames : (names (cellKey m p L k B) k (p^(m^2))).card ≤
      totalBound (m^2) k L (k^3) (p^(m^2))) :
    ∃ f : ℕ → Bool, ∀ v ∈ params k (p^(m^2)), ∀ z : Bool, ∃ t : Fin k,
      f (v.1 + t.val * v.2) ≠ z := by
  classical
  let D := 2*m
  let N := p^(m^2)
  let H := (params k N).filter fun v ↦ HardSupport (m := m) (k := k) (p := p) (L := L) B β v.1 v.2
  let G := names (cellKey m p L k B) k N
  let ι := Index ↥H ↥G p k D
  let A : ι → Fin k → Key (m^2) × ZMod p × ZMod p :=
    Sum.elim (fun i ↦ packet (addr m p L k B) k i.1.val.1 i.1.val.2)
      (fun i t ↦ (i.2.2.1.val t, i.2.1.val t))
  let target : ι → Bool := Sum.elim Prod.snd (fun i ↦ i.2.2.2)
  let req (i : ι) (t : Fin k) := Bool.xor (β (A i t).1) (target i)
  have hard : ∀ i : ι, i.isLeft →
      exposure i ≤ ((univ.filter fun t ↦ req i t = true).image (A i)).card := by
    rintro (⟨v, z⟩ | i) hi
    · have hv := (mem_filter.mp v.property).2
      simp only [exposure, req, A, target, Sum.elim_inl, packet, addr, Bool.xor_iff_ne]
      convert! hv z
    · simp at hi
  have soft : ∀ i : ι, ¬ i.isLeft → exposure i ≤ (univ.image (A i)).card := by
    rintro (i | ⟨j, w, g, z⟩) hi
    · simp at hi
    · exact soft_exposure_le (Nat.mul_pos (by decide : 0 < 2) s.hm) s.hkp w.property g.val
  have hH : Fintype.card ↥H ≤ N^2 := calc
    _ = H.card := Fintype.card_coe H
    _ ≤ (params k N).card := card_filter_le ..
    _ ≤ ((range N) ×ˢ (range N)).card := card_filter_le ..
    _ = N^2 := by simp [pow_two]
  have hG : Fintype.card ↥G ≤ totalBound (m^2) k L (k^3) N := (Fintype.card_coe G).le.trans hnames
  have budget := (docketCost_le hH hG s.hkp s.hDk s.hJ s.hunit).trans_lt s.hflip
  obtain ⟨ξ, hξ⟩ := exists_flip A req (fun i ↦ i.isLeft) exposure s.hJ hard soft budget
  refine ⟨fun n ↦ Bool.xor (β (cellKey m p L k B n)) (ξ (addr m p L k B n)), ?_⟩
  intro v hv z
  obtain ⟨i, hA, hz⟩ : ∃ i : ι, A i = packet (addr m p L k B) k v.1 v.2 ∧ target i = z := by
    rcases hclass v hv with hh | hp
    · exact ⟨.inl (⟨v, mem_filter.mpr ⟨hv, hh⟩⟩, z), rfl, rfl⟩
    · let w := packet (payload m p L k) k v.1 v.2
      let g := packet (cellKey m p L k B) k v.1 v.2
      have hg : g ∈ G := by
        simp only [G, names, mem_image]
        exact ⟨v, hv, rfl⟩
      exact ⟨.inr ⟨⟨price D w, price_mem_Icc D w⟩, ⟨w, mem_cat.mpr ⟨hp, rfl⟩⟩, ⟨g, hg⟩, z⟩,
        rfl, rfl⟩
  obtain ⟨t, ht⟩ := hξ i
  simp only [req, hA, hz] at ht
  exact ⟨t, color_ne_of_mismatch _ _ _ ht⟩

end VW
