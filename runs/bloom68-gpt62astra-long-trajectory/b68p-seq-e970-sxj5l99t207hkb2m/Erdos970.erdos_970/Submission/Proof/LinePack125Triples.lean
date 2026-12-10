import Submission.Proof.LinePack125Core

/-! # Triple counting for one weak menu

We count three-element subsets of the actual owners. At each target these
split disjointly by the *common* offered symbol; the factors of `3!` cancel.
Only fixed-size subsets occur in the proof. The proof uses rational weights,
including zero weights, and makes no pairwise-to-three-way inference.
-/

namespace Erdos970.Research.LinePack125
open Finset

/-- No three distinct points of the graph lie on a line. -/
def Arc (a : ℕ → ℤ) (U : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z → det a x y z ≠ 0

/-- Finite weighted Jensen for the cube on the nonnegative half-line.
The tangent gap at `c` is `(x-c)^2*(x+2*c)`. -/
private theorem mean_cube (B : Bank) (f : ℕ → ℚ) (hf : ∀ q ∈ B.Q, 0 ≤ f q) :
    (∑ q ∈ B.Q, B.weight q * f q)^3 ≤ ∑ q ∈ B.Q, B.weight q * (f q)^3 := by
  let c := ∑ q ∈ B.Q, B.weight q * f q
  have h0 : 0 ≤ c := sum_nonneg fun q hq => mul_nonneg (B.nonneg _ hq) (hf _ hq)
  have h := sum_le_sum (s := B.Q) (f := fun q => (B.weight q * f q) * (3*c^2) - B.weight q * (2*c^3))
    (g := fun q => B.weight q * (f q)^3) (fun q hq => by
      have hh := mul_nonneg (B.nonneg _ hq) (mul_nonneg (sq_nonneg (f q - c))
        (by linarith [hf _ hq] : 0 ≤ f q + 2*c))
      linarith only [hh])
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, B.total] at h
  change c^3 ≤ _
  change c * (3*c^2) - 1 * (2*c^3) ≤ _ at h
  linarith only [h]

private def fiber (U : Finset ℕ) (g : Glyph) (q : ℕ) (w : ZMod q) :=
  U.filter fun p => g q p = w

private def hits (U : Finset ℕ) (g : Glyph) (M : Menu) (q : ℕ) :=
  (U.filter fun p => g q p ∈ M q).card

private def triples (U : Finset ℕ) (g : Glyph) (M : Menu) (q : ℕ) :=
  (M q).biUnion fun w => (fiber U g q w).powersetCard 3

private theorem hit_mass {U : Finset ℕ} {B : Bank} {g : Glyph} {M : Menu} {ρ : ℚ}
    (fit : ∀ p ∈ U, Fits B g M ρ p) :
    ρ * U.card ≤ ∑ q ∈ B.Q, B.weight q * hits U g M q := by
  calc
    _ = ∑ _p ∈ U, ρ := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fit
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp [hits, sum_ite, nsmul_eq_mul, mul_comm]

private theorem cube_at_target (U : Finset ℕ) (g : Glyph) (M : Menu) (q S : ℕ)
    (hw : (M q).card ≤ S) :
    ((hits U g M q - 2*S : ℕ) : ℚ)^3 ≤ (S : ℚ)^2 * (6 * (triples U g M q).card) := by
  let k := fun w => (fiber U g q w).card
  let t := fun w => k w - 2
  have hsum : ∑ w ∈ M q, k w = hits U g M q := sum_card_fiberwise_eq_card_filter U (M q) (g q)
  have htrim : hits U g M q - 2*S ≤ ∑ w ∈ M q, t w := by
    have h := sum_le_sum (s := M q) (f := k) (g := fun w => t w + 2) (by intro w _; dsimp [t]; omega)
    rw [hsum, sum_add_distrib] at h
    simp only [sum_const, smul_eq_mul] at h
    omega
  have hchoose (w) : (t w : ℚ)^3 ≤ 6 * ((k w).choose 3 : ℚ) := by
    have h := Nat.pow_le_choose (α := ℚ) 3 (k w)
    rw [show k w + 1 - 3 = t w by dsimp [t]; omega] at h
    norm_num [Nat.factorial] at h
    linarith only [h]
  have hcard : (triples U g M q).card = ∑ w ∈ M q, (k w).choose 3 := by
    rw [triples, card_biUnion]
    · simp [k, card_powersetCard]
    · intro w _ v _ hne
      apply disjoint_left.mpr
      intro T hTw hTv
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hTw
      have hT : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hT
      exact hne (((mem_filter.mp (hs hp)).2).symm.trans
        ((mem_filter.mp ((mem_powersetCard.mp hTv).1 hp)).2))
  calc
    _ ≤ (∑ w ∈ M q, (t w : ℚ))^3 := by gcongr; exact_mod_cast htrim
    _ ≤ ((M q).card : ℚ)^2 * ∑ w ∈ M q, (t w : ℚ)^3 :=
      pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.cast_nonneg _) 2
    _ ≤ (S : ℚ)^2 * ∑ w ∈ M q, (6 * ((k w).choose 3 : ℚ)) := by
      gcongr; apply hchoose
    _ = _ := by rw [hcard, Nat.cast_sum, ← mul_sum]

/-- Count incidences `(target, monochromatic three-subset)` in the two orders.
The `common` cap may come from any source, in particular `common_mass_le`. -/
private theorem triple_mass {U : Finset ℕ} {B : Bank} {g : Glyph} {M : Menu} {Δ : ℚ}
    (hc : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      ∑ q ∈ common B g M x y z, B.weight q ≤ Δ) :
    ∑ q ∈ B.Q, B.weight q * (triples U g M q).card ≤ (U.card.choose 3 : ℚ) * Δ := by
  have sub (q) : triples U g M q ⊆ U.powersetCard 3 := by
    intro T hT
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp hT
    exact powersetCard_mono (filter_subset _ _) hw
  have col (q) : B.weight q * (triples U g M q).card =
      ∑ T ∈ U.powersetCard 3, if T ∈ triples U g M q then B.weight q else 0 := by
    have he : (U.powersetCard 3).filter (· ∈ triples U g M q) = triples U g M q := by
      ext T; simp only [mem_filter, and_iff_right_iff_imp]; exact fun ht => sub q ht
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl (fun q _ => col q), sum_comm]
  calc
    _ ≤ ∑ _T ∈ U.powersetCard 3, Δ := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hTU, h3⟩ := mem_powersetCard.mp hT
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
      have hx : x ∈ ({x,y,z} : Finset ℕ) := by simp
      have hy : y ∈ ({x,y,z} : Finset ℕ) := by simp
      have hz : z ∈ ({x,y,z} : Finset ℕ) := by simp
      apply le_trans _ (hc x (hTU hx) y (hTU hy) z (hTU hz) hxy hxz hyz)
      rw [common, sum_filter]
      apply sum_le_sum
      intro q hq
      split_ifs with ht h
      · exact le_rfl
      · exfalso
        obtain ⟨w, hw, hs⟩ := mem_biUnion.mp ht
        have hf := (mem_powersetCard.mp hs).1
        have ex := (mem_filter.mp (hf hx)).2
        have ey := (mem_filter.mp (hf hy)).2
        have ez := (mem_filter.mp (hf hz)).2
        exact h ⟨ex ▸ hw, ey.trans ex.symm, ez.trans ex.symm⟩
      · exact B.nonneg _ hq
      · exact le_rfl
    _ = _ := by simp [card_powersetCard, nsmul_eq_mul]

/-- The finite weak-list bound, independent of the arithmetic proof of the
collision cap. No point need fit at all, or even most, of the targets. -/
theorem weak_list_bound {U : Finset ℕ} {B : Bank} {g : Glyph} {M : Menu} {S : ℕ} {ρ Δ : ℚ}
    (hS : 0 < S) (hρ : 0 < ρ) (hw : Width B M S) (fit : ∀ p ∈ U, Fits B g M ρ p)
    (hc : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      ∑ q ∈ common B g M x y z, B.weight q ≤ Δ)
    (hΔ : 0 ≤ Δ) (gap : 8 * (S : ℚ)^2 * Δ < ρ^3) :
    (U.card : ℚ) < 4 * S / ρ := by
  by_contra! hbig
  have huge := (div_le_iff₀ hρ).mp hbig
  let u : ℚ := U.card
  let t := fun q => ((hits U g M q - 2*S : ℕ) : ℚ)
  have htt (q) : (hits U g M q : ℚ) ≤ t q + 2*S := by
    dsimp only [t]; exact_mod_cast (show hits U g M q ≤ hits U g M q - 2*S + 2*S by omega)
  have hlow := (hit_mass fit).trans (sum_le_sum (fun q hq =>
    mul_le_mul_of_nonneg_left (htt q) (B.nonneg q hq)))
  simp_rw [mul_add] at hlow
  rw [sum_add_distrib, ← sum_mul, B.total, one_mul] at hlow
  have hu : 0 < u := by
    have hs : (0 : ℚ) < S := by exact_mod_cast hS
    dsimp [u]; by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hρ.le]
  have small : ρ*u/2 ≤ ∑ q ∈ B.Q, B.weight q * t q := by dsimp [u]; linarith
  have ht (q) : 0 ≤ t q := Nat.cast_nonneg _
  have hm := triple_mass hc
  have h := calc
    (ρ*u/2)^3 ≤ (∑ q ∈ B.Q, B.weight q * t q)^3 := by gcongr
    _ ≤ _ := mean_cube B t (fun q _ => ht q)
    _ ≤ ∑ q ∈ B.Q, B.weight q * ((S : ℚ)^2 * (6 * (triples U g M q).card)) := by
      apply sum_le_sum; intro q hq
      exact mul_le_mul_of_nonneg_left (cube_at_target U g M q S (hw q hq)) (B.nonneg _ hq)
    _ = ((S : ℚ)^2*6) * (∑ q ∈ B.Q, B.weight q * (triples U g M q).card) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ ((S : ℚ)^2*6) * ((U.card.choose 3 : ℚ)*Δ) := by gcongr
    _ ≤ ((S : ℚ)^2*6) * ((u^3/6)*Δ) := by
      gcongr; simpa [u, Nat.factorial] using Nat.choose_le_pow_div (α := ℚ) 3 U.card
  nlinarith only [h, mul_lt_mul_of_pos_right gap (pow_pos hu 3)]

end Erdos970.Research.LinePack125
