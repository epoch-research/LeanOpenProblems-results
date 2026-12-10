import Submission.NonFano.LatinRows
import Submission.NonFano.LatinDecoder
import Submission.NonFano.LatinWords
import Submission.NonFano.LatinRound
import Submission.NonFano.LatinTwo

/-! # A power of two in the size window of a nearly perfect Latin table -/

noncomputable section

namespace NonFano.Latin

open Finset
open scoped Classical

/-- If every discarded label costs at least `k`, its share of the total cost pays for it. -/
private lemma discard_cost {ι : Type*} (S : Finset ι) (ok : ι → Prop) [DecidablePred ok]
    (cost : ι → ℕ) (k : ℕ) (h : ∀ s ∈ S, ¬ok s → k ≤ cost s) :
    (S.card - (S.filter ok).card) * k ≤ ∑ s ∈ S, cost s := by
  let bad := S.filter fun s => ¬ok s
  have hc : (S.filter ok).card + bad.card = S.card := card_filter_add_card_filter_not ok
  calc
    _ = bad.card * k := by rw [show S.card - (S.filter ok).card = bad.card by omega]
    _ = ∑ _s ∈ bad, k := by simp
    _ ≤ ∑ s ∈ bad, cost s := sum_le_sum fun s hs => h s (mem_filter.mp hs).1 (mem_filter.mp hs).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

variable {q E : ℕ}

private def rowHoles (d : ApproxData q E) (s : Fin q) : Finset (Fin q) :=
  univ.filter fun x => (s, x) ∉ d.D

private lemma sum_rowHoles (d : ApproxData q E) : (∑ s, (rowHoles d s).card) = holes d.D := by
  have he : (univ.filter fun p : Fin q × Fin q => p ∉ d.D) = d.Dᶜ := by ext p; simp
  calc
    _ = (univ.filter fun p : Fin q × Fin q => p ∉ d.D).card := by
      simp only [rowHoles, card_filter, Fintype.sum_prod_type]
    _ = _ := by rw [he, card_compl]; simp [holes, pow_two]

private def goodLabel (d : ApproxData q E) (s : Fin q) : Prop :=
  8 * (rowHoles d s).card ≤ q ∧ 8 * ham (d.g s * d.g s) 1 ≤ q

private def retained (d : ApproxData q E) : Finset (Fin q) := univ.filter (goodLabel d)

/-- The sum of the hole and involution charges controls the first discard. -/
private lemma retained_loss (d : ApproxData q E) : (q - (retained d).card) * q^2 ≤ 16 * E := by
  have hc := discard_cost univ (goodLabel d)
    (fun s => 8 * ((rowHoles d s).card + ham (d.g s * d.g s) 1)) q (by
      intro s _ hs
      unfold goodLabel at hs
      omega)
  have hm : (q - (retained d).card) * q ≤ 8 * (holes d.D + ∑ s, ham (d.g s * d.g s) 1) := by
    simpa only [card_univ, Fintype.card_fin, retained, ← mul_sum, sum_add_distrib, sum_rowHoles]
      using hc
  calc
    (q - (retained d).card) * q^2 = ((q - (retained d).card) * q) * q := by ring
    _ ≤ (8 * (holes d.D + ∑ s, ham (d.g s * d.g s) 1)) * q := Nat.mul_le_mul_right q hm
    _ = 8 * (q * holes d.D + q * ∑ s, ham (d.g s * d.g s) 1) := by ring
    _ ≤ 16 * E := by linarith only [d.holeBound, d.invBound]

/-- Two different rows can agree only on the union of their holes: at every other
input they come from different entries of a single column permutation. -/
private lemma retained_sep (d : ApproxData q E) {s t : Fin q}
    (hs : s ∈ retained d) (ht : t ∈ retained d) (hst : s ≠ t) :
    3 * q ≤ 4 * ham (d.g s) (d.g t) := by
  let eqs := univ.filter fun x : Fin q => d.g s x = d.g t x
  have hsub : eqs ⊆ rowHoles d s ∪ rowHoles d t := by
    intro x hx
    apply mem_union.mpr
    by_cases hsx : (s, x) ∈ d.D
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _, fun htx => hst ?_⟩)
      apply (d.p x).injective
      rw [d.agree s x hsx, d.agree t x htx]
      exact (mem_filter.mp hx).2
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hsx⟩)
  have hc : eqs.card + ham (d.g s) (d.g t) = q := by
    simpa only [eqs, ham, hammingDist, card_univ, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun x : Fin q => d.g s x = d.g t x))
  have hAgree := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ : goodLabel d s := (mem_filter.mp hs).2
  have h₂ : goodLabel d t := (mem_filter.mp ht).2
  have hsH := h₁.1
  have htH := h₂.1
  omega

private lemma retained_injOn (hq : 0 < q) (d : ApproxData q E) : Set.InjOn d.g (retained d) := by
  intro s hs t ht he
  by_contra hst
  have hsep := retained_sep d hs ht hst
  rw [he, ham_self] at hsep
  omega

private def represented (g : Fin q → Perm q) (B : Finset (Fin q)) (s t : Fin q) : Prop :=
  ∃ u ∈ B, 100 * ham (g s * g t) (g u) ≤ q

private def badPartners (g : Fin q → Perm q) (B : Finset (Fin q)) (s : Fin q) : ℕ :=
  (B.filter fun t => ¬represented g B s t).card

private lemma sum_badPartners (g : Fin q → Perm q) (B : Finset (Fin q)) :
    (∑ s ∈ B, badPartners g B s) ≤ badPairs g B := by
  calc
    _ ≤ ∑ s ∈ B, (univ.filter fun t => ¬represented g B s t).card :=
      sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (subset_univ B))
    _ ≤ ∑ s, (univ.filter fun t => ¬represented g B s t).card :=
      sum_le_sum_of_subset (subset_univ B)
    _ = _ := by
      conv_rhs => rw [badPairs, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : ∃ u ∈ B, 100 * ham (g s * g t) (g u) ≤ q <;> simp [represented, ht]

private def trimmed (g : Fin q → Perm q) (B : Finset (Fin q)) : Finset (Fin q) :=
  B.filter fun s => 100 * badPartners g B s ≤ B.card

private lemma trim_loss (g : Fin q → Perm q) (B : Finset (Fin q)) :
    (B.card - (trimmed g B).card) * B.card ≤ 100 * badPairs g B := by
  have h := discard_cost B (fun s => 100 * badPartners g B s ≤ B.card)
    (fun s => 100 * badPartners g B s) B.card (fun _ _ hn => le_of_lt (lt_of_not_ge hn))
  rw [← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left 100 (sum_badPartners g B))

/-- At the assumed error scale, even the larger of the two discard costs loses at most `q/200`. -/
private lemma tiny_loss (hq : 0 < q) (h : 10^12 * E ≤ q^3) {n : ℕ}
    (hn : n * q^2 ≤ 250000 * E) : 200 * n ≤ q := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 2)
  calc
    (200 * n) * q^2 = 200 * (n * q^2) := Nat.mul_assoc ..
    _ ≤ 200 * (250000 * E) := Nat.mul_le_mul_left 200 hn
    _ ≤ 10^12 * E := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right E (by norm_num)
    _ ≤ q^3 := h
    _ = q * q^2 := by ring

private lemma trimmed_large (hq : 0 < q) (d : ApproxData q E) (h : 10^12 * E ≤ q^3) :
    99 * q ≤ 100 * (trimmed d.g (retained d)).card := by
  let B := retained d
  let C := trimmed d.g B
  have hB : (q - B.card) * q^2 ≤ 16 * E := retained_loss d
  have hb := badPairs_bound hq d B
  have hN : q * badPairs d.g B ≤ 1216 * E := by omega
  have h₁ : 200 * (q - B.card) ≤ q := tiny_loss hq h (hB.trans (by omega))
  have hhalf : q ≤ 2 * B.card := by omega
  have htrim : (B.card - C.card) * B.card ≤ 100 * badPairs d.g B := trim_loss ..
  have h₂ : 200 * (B.card - C.card) ≤ q := by
    apply tiny_loss hq h
    calc
      (B.card - C.card) * q^2 = ((B.card - C.card) * q) * q := by ring
      _ ≤ ((B.card - C.card) * (2 * B.card)) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hhalf)
      _ = 2 * (((B.card - C.card) * B.card) * q) := by ring
      _ ≤ 2 * ((100 * badPairs d.g B) * q) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q htrim)
      _ = 200 * (q * badPairs d.g B) := by ring
      _ ≤ 250000 * E := by omega
  change 99 * q ≤ 100 * C.card
  omega

private lemma pd_le_unit (hq : 0 < q) {k : ℕ} (hk : 0 < k) {u v : Perm q}
    (h : k * ham u v ≤ q) : pd u v ≤ (1 : ℝ) / k := by
  rw [pd, div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hk), one_mul, mul_comm]
  exact_mod_cast h

/-- For a trimmed label, the represented partners give distinct elements of the dense filter. -/
private lemma image_dense (hq : 0 < q) (g : Fin q → Perm q) (B : Finset (Fin q))
    (hi : Set.InjOn g B) {s : Fin q} (hs : s ∈ trimmed g B) :
    99 * (B.image g).card ≤
      100 * ((B.image g).filter fun y => ∃ z ∈ B.image g, pd (g s * y) z ≤ (1 : ℝ)/100).card := by
  let U := B.filter (represented g B s)
  have hU : U ⊆ B := filter_subset _ _
  have hR : 99 * B.card ≤ 100 * U.card := by
    have hc : U.card + badPartners g B s = B.card := card_filter_add_card_filter_not _
    have hbudget : 100 * badPartners g B s ≤ B.card := (mem_filter.mp hs).2
    omega
  have hsub : U.image g ⊆ (B.image g).filter fun y => ∃ z ∈ B.image g,
      pd (g s * y) z ≤ (1 : ℝ)/100 := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    obtain ⟨u, hu, hclose⟩ : represented g B s t := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hU ht), g u, mem_image_of_mem _ hu,
      pd_le_unit hq (k := 100) (by decide) hclose⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn (hi.mono hU)] at hc
  rw [card_image_of_injOn hi]
  exact hR.trans (Nat.mul_le_mul_left 100 hc)

/-- Retain separated, nearly involutive rows, then trim labels whose products fail too often. -/
theorem roundData_exists (hq : 0 < q) (d : ApproxData q E) (h : 10^12 * E ≤ q^3) :
    Nonempty (RoundData q) := by
  let B := retained d
  let C := trimmed d.g B
  have hCB : C ⊆ B := filter_subset _ _
  have hi : Set.InjOn d.g B := retained_injOn hq d
  refine ⟨{ P := B.image d.g, A := C.image d.g, sub := image_subset_image hCB,
            cardP := ?_, large := ?_, sep := ?_, invol := ?_, dense := ?_ }⟩
  · rw [card_image_of_injOn hi]
    simpa only [Fintype.card_fin] using B.card_le_univ
  · rw [card_image_of_injOn (hi.mono hCB)]
    exact trimmed_large hq d h
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    rw [pd, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hq), mul_comm _ (4 : ℝ)]
    exact_mod_cast retained_sep d hs ht (fun e => hxy (congrArg d.g e))
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    have hg : goodLabel d s := (mem_filter.mp (hCB hs)).2
    exact pd_le_unit hq (k := 8) (by decide) hg.2
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact image_dense hq d.g B hi hs

/-- A positive table with at most one part in `10^12` failing triples has a power of two
between `4*q/5` and `5*q/4`. -/
theorem power_window {q : ℕ} (hq : 0 < q) (T : Table q)
    (h : 10^12 * (q^3 - successCount T) ≤ q^3) :
    ∃ r : ℕ, 4*q ≤ 5 * 2^r ∧ 4 * 2^r ≤ 5*q := by
  obtain ⟨d⟩ := approx_exists hq T
  obtain ⟨D⟩ := roundData_exists hq d h
  obtain ⟨Γ, grp, ft, hlo, hhi, hinv⟩ := round_to_finite_group hq D (wordFacts hq D)
  obtain ⟨r, hr⟩ := card_pow_two_of_many_involutions Γ hinv
  exact ⟨r, by simpa only [hr] using hlo, by simpa only [hr] using hhi⟩

end NonFano.Latin

#print axioms NonFano.Latin.power_window
