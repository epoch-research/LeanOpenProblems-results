import Submission.Core

/-! A small deterministic multiple transversal of a polynomial number of large sets.
If every pending demand sees at least a `1/q` fraction of the domain, some
item hits at least a `1/q` fraction of the pending demands. As long as more
than half the original demands are pending, each such selection hits at least
`I.card/(2q)` new ones. Thus `2q` selections halve the count, even with
integer rounding. Repeat this cover in the as-yet-unselected domain for
each additional layer of distinct hits. -/
namespace EG.Thin

private lemma center {ι : Type*} (I : Finset ι) (Z : VS) (N : ι → VS) (q : ℕ)
    (hz : Z.Nonempty) (h : ∀ i ∈ I, Z.card ≤ q * (Z.filter (· ∈ N i)).card) :
    ∃ z ∈ Z, I.card ≤ q * (I.filter fun i ↦ z ∈ N i).card := by
  classical
  by_contra! hn
  let r := fun i z ↦ z ∈ N i
  have hh := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := I) (t := Z)
  have h₁ := Finset.sum_le_sum h
  have h₂ := Finset.sum_lt_sum_of_nonempty hz hn
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h₁ h₂
  change (∑ i ∈ I, (Z.filter fun z ↦ z ∈ N i).card) = ∑ z ∈ Z, (I.filter fun i ↦ z ∈ N i).card at hh
  rw [hh] at h₁; nlinarith only [h₁, h₂]

private lemma halfCover {ι : Type*} (I : Finset ι) (Z : VS) (N : ι → VS) {q : ℕ}
    (hq : 0 < q) (hz : Z.Nonempty) (h : ∀ i ∈ I, Z.card ≤ q * (Z.filter (· ∈ N i)).card) :
    ∃ T ⊆ Z, T.card ≤ 2*q ∧ 2*(I.filter fun i ↦ Disjoint T (N i)).card ≤ I.card := by
  classical
  let miss := fun T : VS ↦ I.filter (fun i ↦ Disjoint T (N i))
  have aux (j : ℕ) : ∃ T ⊆ Z, T.card ≤ j ∧ (2*(miss T).card ≤ I.card ∨
      j*I.card + 2*q*(miss T).card ≤ 2*q*I.card) := by
    induction j with
    | zero => exact ⟨∅, by simp, by simp, Or.inr (by simp [miss])⟩
    | succ j ih =>
      obtain ⟨T, ht, hc, hm⟩ := ih
      by_cases hal : 2*(miss T).card ≤ I.card
      · exact ⟨T, ht, by omega, Or.inl hal⟩
      obtain ⟨z, hz', hhit⟩ := center (miss T) Z N q hz (fun i hi ↦ h i (Finset.mem_filter.mp hi).1)
      have hm' := hm.resolve_left hal
      have eqn : miss (insert z T) = (miss T) \ ((miss T).filter fun i ↦ z ∈ N i) := by
        ext i; simp [miss, Finset.disjoint_insert_left]; tauto
      have cnt := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i ↦ z ∈ N i) (miss T))
      refine ⟨insert z T, Finset.insert_subset hz' ht, (Finset.card_insert_le ..).trans (by omega), Or.inr ?_⟩
      rw [eqn, Nat.succ_mul]; nlinarith only [hm', Nat.lt_of_not_ge hal, hhit,
        congrArg (fun v ↦ 2*q*v) cnt]
  obtain ⟨T, ht, hc, hm⟩ := aux (2*q)
  refine ⟨T, ht, hc, hm.elim id (fun h' ↦ ?_)⟩
  have he : (miss T).card = 0 := by
    have hzero : 2*q*(miss T).card = 0 := by omega
    rcases Nat.mul_eq_zero.mp hzero with h | h <;> omega
  change 2*(miss T).card ≤ I.card; simp [he]

private lemma oneCover {ι : Type*} (Z : VS) (N : ι → VS) {q : ℕ} (hq : 0 < q) (hz : Z.Nonempty)
    (m : ℕ) (I : Finset ι) (hi : I.card < 2^m)
    (h : ∀ i ∈ I, Z.card ≤ q * (Z.filter (· ∈ N i)).card) :
    ∃ T ⊆ Z, T.card ≤ 2*q*m ∧ ∀ i ∈ I, (T ∩ N i).Nonempty := by
  classical
  induction m generalizing I with
  | zero =>
    have : I = ∅ := Finset.card_eq_zero.mp (by simpa using hi)
    subst I; exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨T, ht, hc, hm⟩ := halfCover I Z N hq hz h
    let J := I.filter fun i ↦ Disjoint T (N i)
    have hj : J.card < 2^m := by dsimp [J]; rw [pow_succ] at hi; omega
    obtain ⟨R, hr, hrc, hh⟩ := ih J hj (fun i hi ↦ h i (Finset.mem_filter.mp hi).1)
    refine ⟨T ∪ R, Finset.union_subset ht hr, (Finset.card_union_le ..).trans ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · intro i hi; rw [Finset.union_inter_distrib_right]
      by_cases hd : Disjoint T (N i)
      · exact (hh i (Finset.mem_filter.mpr ⟨hi, hd⟩)).mono Finset.subset_union_right
      · exact (Finset.not_disjoint_iff_nonempty_inter.mp hd).mono Finset.subset_union_left

set_option exponentiation.threshold 400 in
/-- A set of at most `b^78` vertices supplying `b^64` distinct representatives
to each of up to `b^300` large (not necessarily distinct) neighborhoods. -/
lemma multiCover {ι : Type*} (I : Finset ι) (S : VS) (N : ι → VS) {b : ℕ}
    (hb : 2000 ≤ b) (hs : S.card ≤ b^100) (hi : I.card ≤ b^300)
    (hn : ∀ i ∈ I, N i ⊆ S ∧ b^90 ≤ (N i).card) :
    ∃ U ⊆ S, U.card ≤ b^78 ∧ ∀ i ∈ I, b^64 ≤ (U ∩ N i).card := by
  classical
  by_cases hI : I.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨i₀, hi₀⟩ := hI
  have hb' : 1 ≤ b := by omega
  have pos : 0 < b := by omega
  have hpow (u v : ℕ) (huv : u ≤ v) := Nat.pow_le_pow_right hb' huv
  have small : 2*b^78 ≤ b^90 := calc
    _ ≤ b*b^78 := Nat.mul_le_mul_right _ (by omega)
    _ = b^79 := by ring
    _ ≤ _ := hpow _ _ (by decide)
  have hlim : I.card < 2^(300*b+1) := by
    apply hi.trans_lt
    have hh : b^300 ≤ (2^b)^300 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le _
    rw [← pow_mul, Nat.mul_comm b] at hh
    exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have aux (t : ℕ) (ht : t ≤ b^64) : ∃ U ⊆ S, U.card ≤ t*b^14 ∧ ∀ i ∈ I, t ≤ (U ∩ N i).card := by
    induction t with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨U, hu, hc, hits⟩ := ih (by omega)
      have hc' : U.card ≤ b^78 := hc.trans ((Nat.mul_le_mul_right (b^14) (by omega : t ≤ b^64)).trans_eq (by ring))
      let Z := S \ U
      have left (i) (hii : i ∈ I) : b^90 ≤ 2*(Z.filter (· ∈ N i)).card := by
        have heq : Z.filter (· ∈ N i) = N i \ U := by
          ext z; simp [Z]; constructor
          · tauto
          · intro hh; exact ⟨⟨(hn i hii).1 hh.1, hh.2⟩, hh.1⟩
        rw [heq]
        have h₁ := Finset.card_sdiff_add_card_inter (N i) U
        have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁ := N i) (s₂ := U))
        have h₃ := (hn i hii).2; omega
      have hz : Z.Nonempty := by
        have hh := left i₀ hi₀
        have hh' := Finset.card_filter_le Z (· ∈ N i₀)
        exact Finset.card_pos.mp (by have := pow_pos pos 90; omega)
      obtain ⟨T, htz, htc, hT⟩ := oneCover Z N (q := 2*b^10) (by positivity) hz _ I hlim (by
        intro i hii
        calc Z.card ≤ b^100 := (Finset.card_le_card Finset.sdiff_subset).trans hs
             _ = b^10*b^90 := by ring
             _ ≤ b^10*(2*_) := Nat.mul_le_mul_left _ (left i hii)
             _ = _ := by ring)
      have cT : T.card ≤ b^14 := by
        apply htc.trans
        have h₁ : 300*b+1 ≤ 301*b := by omega
        calc 2*(2*b^10)*(300*b+1) ≤ 2*(2*b^10)*(301*b) := Nat.mul_le_mul_left _ h₁
             _ = 1204*b^11 := by ring
             _ ≤ b*b^11 := Nat.mul_le_mul_right _ (by omega)
             _ = b^12 := by ring
             _ ≤ _ := hpow _ _ (by decide)
      have hd : Disjoint U T := Finset.disjoint_left.mpr fun x hx hx' ↦ (Finset.mem_sdiff.mp (htz hx')).2 hx
      refine ⟨U ∪ T, Finset.union_subset hu (htz.trans Finset.sdiff_subset), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, Nat.succ_mul]; omega
      · intro i hii
        rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left)]
        have := Finset.card_pos.mpr (hT i hii); have := hits i hii; omega
  obtain ⟨U, hu, hc, hh⟩ := aux (b^64) le_rfl
  exact ⟨U, hu, hc.trans_eq (by ring), hh⟩

end EG.Thin
