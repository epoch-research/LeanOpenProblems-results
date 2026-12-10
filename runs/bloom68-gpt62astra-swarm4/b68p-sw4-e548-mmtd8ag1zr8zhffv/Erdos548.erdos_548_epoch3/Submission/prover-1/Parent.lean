import Submission.Score

/-!
# Adding a new parent

For each ordering, keep the root candidate in the last position and expose the other
labels one at a time. If the new-parent condition previously failed but the arriving
label supports the child and is a neighbor, the new-parent condition now holds. This
transition from failure to success costs at most once over the ordering.
-/
open Finset SimpleGraph Equiv
open scoped BigOperators
noncomputable section
namespace ESscore
variable {m : ℕ}

private def slot (m j : ℕ) : V m := ⟨j % (m+2),Nat.mod_lt _ (by omega)⟩

private lemma slot_val {j : ℕ} (hj : j ≤ m) : (slot m j).val = j := by
  exact Nat.mod_eq_of_lt (by omega)

private lemma slot_nd {j : ℕ} (hj : j ≤ m) : slot m j ≠ dst m := by
  intro h; have he := congrArg Fin.val h; rw [slot_val hj] at he
  change j = m+1 at he; omega

private lemma edit_pair {j : ℕ} (hj : j ≤ m) (flip : Bool) :
    ∃ e : Ω m, (∀ i : V m, i.val < j → e i = i) ∧
      e (src m) = (if flip then dst m else slot m j) ∧
      e (dst m) = (if flip then slot m j else dst m) := by
  let u := slot m j
  have huv : u.val = j := slot_val hj
  let p := Equiv.swap u (src m)
  have hpd : p (dst m) = dst m := Equiv.swap_apply_of_ne_of_ne (slot_nd hj).symm
    (fun h ↦ by have := congrArg Fin.val h; simp [src,dst] at this)
  have hpu : p (src m) = u := Equiv.swap_apply_right ..
  have phold : ∀ i : V m, i.val < j → p i = i := by
    intro i hi
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst i; omega)
      (fun h ↦ by subst i; change m < j at hi; omega)
  cases flip
  · exact ⟨p, phold, hpu, hpd⟩
  · refine ⟨p.trans (Equiv.swap u (dst m)), ?_, ?_, ?_⟩
    · intro i hi; rw [Equiv.trans_apply, phold i hi]; apply Equiv.swap_apply_of_ne_of_ne
      · exact fun h ↦ by subst i; omega
      · exact fun h ↦ by subst i; change m+1 < j at hi; omega
    · simp [hpu]
    · simp [hpd]; rfl

/-- Move one endpoint of every comparison to the current scan position. -/
private lemma cost_scan (G : SimpleGraph (V m)) (P : Pred m) (flip : Bool) :
    cost G P = ∑ σ : Ω m, ∑ j ∈ range (m+1),
      bit (G.Adj (σ (dst m)) (σ (slot m j))) *
        bit (¬P (σ (if flip then dst m else slot m j)) (pref σ j)) := by
  classical
  unfold cost wait
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := range (m+1)) (f := fun σ j ↦
    bit (G.Adj (σ (dst m)) (σ (slot m j))) * bit (¬P (σ (if flip then dst m else slot m j)) (pref σ j)))]
  apply sum_congr rfl
  intro j hj
  obtain ⟨e, hf, hx, hy⟩ := edit_pair (Nat.le_of_lt_succ (mem_range.mp hj)) flip
  let W (τ : Ω m) := bit (G.Adj (τ (src m)) (τ (dst m))) * bit (¬P (τ (src m)) (pref τ j))
  calc
    _ = ∑ σ : Ω m, W (e.trans σ) := (sum_edit e W).symm
    _ = _ := by
      apply sum_congr rfl; intro σ _
      simp only [W, Equiv.trans_apply, hx, hy, prefix_perm σ e j hf]
      cases flip <;> simp [G.adj_comm (σ (slot m j)) (σ (dst m))]

private def ready (G : SimpleGraph (V m)) (A : Pred m) (x : V m) (s : Finset (V m)) : Prop :=
  ∃ z ∈ s, G.Adj x z ∧ A z (s.erase z)

private lemma ready_mono (G : SimpleGraph (V m)) {A : Pred m} (hA : ∀ x, Monotone (A x)) (x : V m) :
    Monotone (ready G A x) := by
  intro s t hst ⟨z,hz,ha,hv⟩
  exact ⟨z,hst hz,ha,hA z (erase_subset_erase _ hst) hv⟩

private lemma pivot_step (G : SimpleGraph (V m)) (A : Pred m) (hA : ∀ x, Monotone (A x))
    (x z : V m) (s : Finset (V m)) (hz : z ∉ s) :
    bit (G.Adj x z) * bit (¬ready G A x s) + bit (¬ready G A x (insert z s)) ≤
    bit (G.Adj x z) * bit (¬A z s) + bit (¬ready G A x s) := by
  classical
  have hm : ready G A x s → ready G A x (insert z s) := ready_mono G hA x (subset_insert ..)
  have hn : G.Adj x z → A z s → ready G A x (insert z s) := fun he ha ↦
    ⟨z, mem_insert_self .., he, by simpa [hz] using ha⟩
  by_cases h : ready G A x s <;> by_cases h' : ready G A x (insert z s) <;>
    by_cases he : G.Adj x z <;> by_cases ha : A z s <;> simp_all [bit]

/-- Cost of adjoining a new root with a single child; all labels in the child's branch must
be different from the new root. -/
theorem cost_parent (G : SimpleGraph (V m)) (A B : Pred m) (hA : ∀ x, Monotone (A x))
    (hparent : ∀ {x : V m} {s : Finset (V m)}, x ∉ s → ∀ {z}, z ∈ s → G.Adj x z →
        A z (s.erase z) → B x s) : cost G B ≤ cost G A + Fintype.card (Ω m) := by
  classical
  rw [cost_scan G B true, cost_scan G A false]
  simp only [Bool.false_eq_true, if_false, if_true]
  have h (σ : Ω m) : (∑ j ∈ range (m+1), bit (G.Adj (σ (dst m)) (σ (slot m j))) *
      bit (¬ B (σ (dst m)) (pref σ j))) ≤
        (∑ j ∈ range (m+1), bit (G.Adj (σ (dst m)) (σ (slot m j))) *
          bit (¬A (σ (slot m j)) (pref σ j))) + 1 := by
    let x := σ (dst m)
    let z (j : ℕ) := σ (slot m j)
    let t (j : ℕ) := bit (¬ready G A x (pref σ j))
    let L (j : ℕ) := bit (G.Adj x (z j)) * bit (¬B x (pref σ j))
    let R (j : ℕ) := bit (G.Adj x (z j)) * bit (¬A (z j) (pref σ j))
    have step (j : ℕ) (hj : j ≤ m) : L j + t (j+1) ≤ R j + t j := by
      have hz : z j ∉ pref σ j := notMem_prefix (show j ≤ (slot m j).val by rw [slot_val hj])
      have hx : x ∉ pref σ j := notMem_prefix (by change j ≤ m+1; omega)
      have hsub : ¬ B x (pref σ j) → ¬ ready G A x (pref σ j) := by
        intro hn ⟨v,hv,hxv,ha⟩; exact hn (hparent hx hv hxv ha)
      have hp := pivot_step G A hA x (z j) (pref σ j) hz
      have ins : pref σ (j+1) = insert (z j) (pref σ j) := by
        simpa only [slot_val hj] using prefix_succ σ (slot m j)
      dsimp only [L,R,t]; rw [ins]
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bit_mono hsub)) _) hp
    have telescope (i : ℕ) (hi : i ≤ m+1) :
        (∑ j ∈ range i, L j) + t i ≤ (∑ j ∈ range i, R j) + t 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h₀ := ih (by omega)
        have h₁ := step i (by omega)
        simp only [sum_range_succ]; omega
    have hh := telescope (m+1) le_rfl
    have ht : t 0 ≤ 1 := bit_le_one _
    change (∑ j ∈ range (m+1), L j) ≤ (∑ j ∈ range (m+1), R j) + 1
    omega
  simpa only [sum_add_distrib, sum_const, card_univ, Nat.smul_one_eq_cast, Nat.cast_id] using sum_le_sum (f := _) (g := _) (fun σ (_ : σ ∈ (univ : Finset (Ω m))) ↦ h σ)

end ESscore
