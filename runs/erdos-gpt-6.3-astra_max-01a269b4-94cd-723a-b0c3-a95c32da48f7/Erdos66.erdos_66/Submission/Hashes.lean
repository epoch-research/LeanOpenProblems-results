import Submission.TrimBase
import Submission.Digits

/-! A tail bound for the number of distinct residues sharing a hash. -/
namespace Erdos66.Book
open Finset Real

variable {B : Book} {b i k : ℕ}

/-- Distinct residues require distinct urns. A failure of separation thus
provides a monochromatic set of `k+1` urns, even if `T` repeats residues. -/
private lemma hash_witness {T : Finset ℤ} {u : Table} (h : ¬B.Separated u b i k T) :
    ∃ c ∈ range (B.hashes b), ∃ s ∈ (T.image (B.urn b i)).powersetCard (k+1),
      ∀ v ∈ s, u v % B.hashes b = c := by
  unfold Separated at h
  push Not at h
  obtain ⟨s, hs, heq, hcard⟩ := h
  have hsize : k+1 ≤ (s.image (B.urn b i)).card := by
    let g (v : Node) : ZMod (B.D i) := v.2.2
    refine (Nat.succ_le_of_lt hcard).trans ((card_le_card ?_).trans (card_image_le (f := g)))
    intro z hz
    simp at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact mem_image.mpr ⟨B.urn b i x, mem_image_of_mem _ hx, ZMod.natCast_zmod_val _⟩
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.succ_pos k).trans_le (hsize.trans card_image_le))
  obtain ⟨S, hS, hcardS⟩ := exists_subset_card_eq hsize
  refine ⟨u (B.urn b i x) % B.hashes b, mem_range.mpr (Nat.mod_lt _ (B.pos b)), S,
    mem_powersetCard.mpr ⟨hS.trans (image_mono _ hs), hcardS⟩, ?_⟩
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (hS hv)
  exact heq y hy x hx

private lemma hash_color_prob {x : ℤ} {c : ℕ} (hc : c ∈ range (B.hashes b)) :
    (B.colors (B.urn b i x)).prob (fun d ↦ d % B.hashes b = c) = (B.hashes b : ℝ)⁻¹ := by
  simp only [colors, urn, Law.prob, Law.uniform, card_range]
  rw [sum_eq_single_of_mem c hc]
  · simp [Nat.mod_eq_of_lt (mem_range.mp hc)]
  · intro d hd hdc
    simp [Nat.mod_eq_of_lt (mem_range.mp hd), hdc]

/-- For each set of `k+1` urns, each of the `H` possible common colors
has probability `(1/H)^(k+1)` by independence. Sum over colors and sets. -/
private lemma hash_bound (hi : i ∈ B.active b) (T : Finset ℤ) (k : ℕ)
    {ν : Law Table} (hν : ν.Indep (B.urns b) B.colors) :
    ν.prob (fun u ↦ ¬B.Separated u b i k T) ≤ (T.card : ℝ)^(k+1) / (B.hashes b : ℝ)^k := by
  let H := B.hashes b
  let U := T.image (B.urn b i)
  let W := range H ×ˢ U.powersetCard (k+1)
  let P (w : ℕ × Finset Node) (u : Table) := ∀ v ∈ w.2, u v % H = w.1
  have hU : U ⊆ B.urns b := image_subset_iff.mpr fun x _ ↦ B.urn_mem hi x
  calc
    _ ≤ ν.prob (fun u ↦ ∃ w ∈ W, P w u) := by
      refine ν.prob_mono fun u hu ↦ ?_
      obtain ⟨c, hc, s, hs, hp⟩ := hash_witness hu
      exact ⟨(c, s), mem_product.mpr ⟨hc, hs⟩, hp⟩
    _ ≤ ∑ w ∈ W, ν.prob (P w) := ν.prob_union_le _ _
    _ = ∑ _ ∈ W, ((H : ℝ)⁻¹)^(k+1) := by
      refine sum_congr rfl ?_
      rintro ⟨c, s⟩ hw
      obtain ⟨hc, hs⟩ := mem_product.mp hw
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      dsimp only [P]
      rw [(hν.mono (hsub.trans hU)).prob_conj (fun _ d ↦ d % H = c), ← hcard, ← prod_const]
      refine prod_congr rfl fun v hv ↦ ?_
      obtain ⟨x, _, rfl⟩ := mem_image.mp (hsub hv)
      exact hash_color_prob hc
    _ ≤ _ := by
      have hH : (H : ℝ) ≠ 0 := by exact_mod_cast (B.pos b).ne'
      dsimp only [W]
      rw [sum_const, nsmul_eq_mul, card_product, card_range, card_powersetCard,
        Nat.cast_mul, mul_comm (H : ℝ), mul_assoc, pow_succ' (H : ℝ)⁻¹,
        ← mul_assoc (H : ℝ), mul_inv_cancel₀ hH, one_mul, inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Nat.choose_le_pow U.card (k+1)).trans (Nat.pow_le_pow_left card_image_le _)

/-- For `k ≥ 1`, choosing the urns costs at most half of the exponent `kγb`
supplied by the hashes. -/
theorem hash_tail : HashTail := by
  intro q
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (24 / q.γ))
  obtain ⟨hk1, hk'⟩ := max_le_iff.mp hk
  have hg := q.hg
  have hkγ : 24 ≤ k * q.γ := (div_le_iff₀ hg).mp hk'
  refine ⟨k, ?_⟩
  intro b B hv i hi T hT ν hν
  have hH : exp (q.γ*b) ≤ B.hashes b :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr (B.pos b))).mp (hv b (q.refl b)).hash
  calc
    _ ≤ (T.card : ℝ)^(k+1) / (B.hashes b : ℝ)^k := hash_bound hi T k hν
    _ ≤ exp (q.γ*b/4)^(k+1) / exp (q.γ*b)^k :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hT _)
        (by positivity) (pow_le_pow_left₀ (exp_pos _).le hH _)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_sub, exp_le_exp]
      push_cast
      linear_combination ((b : ℝ)/2) * hkγ + (q.γ*b/4) * hk1

end Erdos66.Book
