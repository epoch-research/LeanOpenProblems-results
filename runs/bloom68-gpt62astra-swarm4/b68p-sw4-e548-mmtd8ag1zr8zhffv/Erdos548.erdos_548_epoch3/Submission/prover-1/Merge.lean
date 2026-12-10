import Submission.Score

/-! # Subadditivity of the permutation score under a disjoint root merge -/

open Finset SimpleGraph Equiv
open scoped BigOperators
noncomputable section
namespace ESscore

variable {m : ℕ}

/- The failing lengths form an initial segment of `range (m+1)`. -/

open Classical in
private lemma wait_card (P : Pred m) (σ : Ω m) :
    wait P σ = ((range (m+1)).filter (fun i ↦ ¬ P (σ (src m)) (pref σ i))).card := by
  classical
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P (σ (src m)) (pref σ i) <;> simp [bit, h]

private lemma wait_upper (P : Pred m) (σ : Ω m) : wait P σ ≤ m+1 := by
  classical
  rw [wait_card]
  exact (card_filter_le _ _).trans_eq (card_range _)

private lemma wait_le_of_success (P : Pred m) (hP : ∀ x, Monotone (P x)) (σ : Ω m)
    {i : ℕ} (h : P (σ (src m)) (pref σ i)) : wait P σ ≤ i := by
  classical
  rw [wait_card, ← card_range i]
  apply card_le_card
  intro j hj
  apply mem_range.mpr
  by_contra! hij
  exact (mem_filter.mp hj).2 (hP _ (prefix_mono σ hij) h)

private lemma lt_wait_of_failure (P : Pred m) (hP : ∀ x, Monotone (P x)) (σ : Ω m)
    {i : ℕ} (hi : i ≤ m) (h : ¬P (σ (src m)) (pref σ i)) : i < wait P σ := by
  classical
  rw [wait_card]
  apply Nat.succ_le_iff.mp
  rw [← card_range i.succ]
  apply card_le_card
  intro j hj
  have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun h' ↦ h (hP _ (prefix_mono σ hji) h')⟩

private lemma success_of_wait_le (P : Pred m) (hP : ∀ x, Monotone (P x)) (σ : Ω m)
    {i : ℕ} (hi : i ≤ m) (hw : wait P σ ≤ i) : P (σ (src m)) (pref σ i) := by
  by_contra h
  exact (Nat.not_lt_of_ge hw) (lt_wait_of_failure P hP σ hi h)

/- Reverse just the first `k` positions, where `k ≤ m`. -/

private def flipSlot (k : Fin (m+1)) (u : V m) : V m :=
  ⟨if u.val < k.val then k.val - 1 - u.val else u.val, by
    have hk := k.isLt
    have hu := u.isLt
    split <;> omega⟩

private lemma flipSlot_twice (k : Fin (m+1)) (u : V m) : flipSlot k (flipSlot k u) = u := by
  apply Fin.ext
  by_cases hu : u.val < k.val
  · have hu' : k.val - 1 - u.val < k.val := by omega
    simp only [flipSlot, hu, if_pos, hu']
    omega
  · simp [flipSlot, hu]

private def flipPerm (k : Fin (m+1)) : Equiv.Perm (V m) where
  toFun := flipSlot k
  invFun := flipSlot k
  left_inv := flipSlot_twice k
  right_inv := flipSlot_twice k

private def revPref (σ : Ω m) (k : Fin (m+1)) : Ω m := (flipPerm k).trans σ

private lemma revPref_twice (σ : Ω m) (k : Fin (m+1)) : revPref (revPref σ k) k = σ := by
  apply Equiv.ext
  intro u
  change σ (flipSlot k (flipSlot k u)) = σ u
  rw [flipSlot_twice]

private lemma revPref_fix (σ : Ω m) (k : Fin (m+1)) (u : V m) (h : k.val ≤ u.val) :
    revPref σ k u = σ u := by
  change σ (flipSlot k u) = σ u
  apply congrArg σ
  apply Fin.ext
  simp [flipSlot, Nat.not_lt.mpr h]

private lemma revPref_src (σ : Ω m) (k : Fin (m+1)) : revPref σ k (src m) = σ (src m) :=
  revPref_fix σ k _ (Nat.le_of_lt_succ k.isLt)

private lemma revPref_dst (σ : Ω m) (k : Fin (m+1)) : revPref σ k (dst m) = σ (dst m) :=
  revPref_fix σ k _ (Nat.le_of_lt k.isLt)

private lemma pref_revPref_large (σ : Ω m) (k : Fin (m+1)) {i : ℕ} (h : k.val ≤ i) :
    pref (revPref σ k) i = pref σ i := by
  ext v
  rw [mem_prefix, mem_prefix]
  change (if (σ.symm v).val < k.val then k.val - 1 - (σ.symm v).val else (σ.symm v).val) < i ↔ _
  split <;> omega

private lemma mem_pref_revPref_small (σ : Ω m) (k : Fin (m+1)) {i : ℕ} (h : i ≤ k.val) (v : V m) :
    v ∈ pref (revPref σ k) i ↔ (σ.symm v).val < k.val ∧ k.val - i ≤ (σ.symm v).val := by
  rw [mem_prefix]
  change (if (σ.symm v).val < k.val then k.val - 1 - (σ.symm v).val else (σ.symm v).val) < i ↔ _
  split <;> omega

private lemma revPref_disjoint (σ : Ω m) (k : Fin (m+1)) {i : ℕ} (h : i ≤ k.val) :
    Disjoint (pref σ i) (pref (revPref σ k) (k.val - i)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rw [mem_prefix] at hv
  rw [mem_pref_revPref_small σ k (Nat.sub_le _ _)] at hw
  omega

private lemma revPref_union (σ : Ω m) (k : Fin (m+1)) {i : ℕ} (h : i ≤ k.val) :
    pref σ i ∪ pref (revPref σ k) (k.val - i) = pref σ k.val := by
  ext v
  rw [mem_union, mem_pref_revPref_small σ k (Nat.sub_le _ _), mem_prefix, mem_prefix]
  omega

/- Stop just before the first success, or at `m` when there is no success. -/

private def stopLen (R : Pred m) (σ : Ω m) : Fin (m+1) :=
  ⟨wait R σ - 1, by have := wait_upper R σ; omega⟩

private def partner (R : Pred m) (σ : Ω m) : Ω m := revPref σ (stopLen R σ)

private lemma wait_partner (R : Pred m) (hR : ∀ x, Monotone (R x)) (σ : Ω m) :
    wait R (partner R σ) = wait R σ := by
  classical
  let k := stopLen R σ
  change wait R (revPref σ k) = wait R σ
  unfold wait
  apply sum_congr rfl
  intro i hi
  rw [revPref_src]
  by_cases hki : k.val ≤ i
  · rw [pref_revPref_large σ k hki]
  · have hlen : k.val = wait R σ - 1 := rfl
    have hkw : k.val < wait R σ := by omega
    have hn : ¬ R (σ (src m)) (pref σ k.val) :=
      fun h ↦ (Nat.not_le_of_gt hkw) (wait_le_of_success R hR σ h)
    have hik : i ≤ k.val := by omega
    have hf : ¬ R (σ (src m)) (pref σ i) := fun h ↦ hn (hR _ (prefix_mono σ hik) h)
    have hs : pref (revPref σ k) i ⊆ pref σ k.val := by
      rw [← pref_revPref_large σ k (i := k.val) le_rfl]
      exact prefix_mono _ hik
    have hr : ¬ R (σ (src m)) (pref (revPref σ k) i) := fun h ↦ hn (hR _ hs h)
    simp [hf, hr]

private lemma partner_involutive (R : Pred m) (hR : ∀ x, Monotone (R x)) :
    Function.Involutive (partner R) := by
  intro σ
  have hk : stopLen R (partner R σ) = stopLen R σ := by
    apply Fin.ext
    change wait R (partner R σ) - 1 = wait R σ - 1
    rw [wait_partner R hR]
  change revPref (revPref σ (stopLen R σ)) (stopLen R (partner R σ)) = σ
  rw [hk, revPref_twice]

/-- If the two waiting times were too short, both predicates would succeed on
complementary pieces of the last failing prefix. -/
private lemma wait_merge (A B R : Pred m) (hA : ∀ x, Monotone (A x))
    (hB : ∀ x, Monotone (B x)) (hR : ∀ x, Monotone (R x))
    (hjoin : ∀ {x : V m} {s t : Finset (V m)}, x ∉ s → x ∉ t → Disjoint s t →
      A x s → B x t → R x (s ∪ t)) (σ : Ω m) :
    wait R σ ≤ wait A σ + wait B (partner R σ) := by
  let k := stopLen R σ
  let τ := revPref σ k
  let i := wait A σ
  change wait R σ ≤ i + wait B τ
  by_contra! hlt
  have hlen : k.val = wait R σ - 1 := rfl
  have hk : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  have hi : i ≤ k.val := by omega
  have hlast : ¬R (σ (src m)) (pref σ k.val) := by
    intro h
    have := wait_le_of_success R hR σ h
    omega
  have ha := success_of_wait_le A hA σ (hi.trans hk) (le_refl i)
  have hb := success_of_wait_le B hB τ (i := k.val - i) (by omega) (by omega)
  have hx : τ (src m) = σ (src m) := revPref_src σ k
  rw [hx] at hb
  have hxs : σ (src m) ∉ pref σ i := notMem_prefix (hi.trans hk)
  have hxt : σ (src m) ∉ pref τ (k.val - i) := by
    rw [← hx]
    apply notMem_prefix
    change k.val - i ≤ m
    omega
  apply hlast
  rw [← revPref_union σ k hi]
  exact hjoin hxs hxt (revPref_disjoint σ k hi) ha hb

/-- Merging disjoint witnesses at a common root is subadditive for `cost`. -/
theorem cost_merge {m : ℕ} (G : SimpleGraph (V m)) (A B R : Pred m)
    (hA : ∀ x, Monotone (A x)) (hB : ∀ x, Monotone (B x))
    (hR : ∀ x, Monotone (R x))
    (hjoin : ∀ {x : V m} {s t : Finset (V m)}, x ∉ s → x ∉ t → Disjoint s t →
      A x s → B x t → R x (s ∪ t)) : cost G R ≤ cost G A + cost G B := by
  classical
  let e : Equiv.Perm (Ω m) :=
    ⟨partner R, partner R, partner_involutive R hR, partner_involutive R hR⟩
  let w (σ : Ω m) := bit (G.Adj (σ (src m)) (σ (dst m)))
  have hw (σ : Ω m) : w (e σ) = w σ := by
    change bit (G.Adj (revPref σ (stopLen R σ) (src m)) (revPref σ (stopLen R σ) (dst m))) = _
    rw [revPref_src, revPref_dst]
  have hs : (∑ σ : Ω m, w (e σ) * wait B (e σ)) = cost G B :=
    Equiv.sum_comp e (fun τ ↦ w τ * wait B τ)
  calc
    cost G R ≤ ∑ σ : Ω m, (w σ * wait A σ + w (e σ) * wait B (e σ)) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [hw σ, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (wait_merge A B R hA hB hR hjoin σ)
    _ = cost G A + ∑ σ : Ω m, w (e σ) * wait B (e σ) := sum_add_distrib
    _ = cost G A + cost G B := congrArg (cost G A + ·) hs

end ESscore
