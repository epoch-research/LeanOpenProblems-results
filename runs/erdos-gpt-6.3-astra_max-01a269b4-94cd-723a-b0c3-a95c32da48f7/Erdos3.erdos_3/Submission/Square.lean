import Submission.Condensed
import Mathlib.Tactic.Linarith

namespace Erdos3
open Set.IsAPOfLengthFree

/-- A counterexample yields large squares populated to within a factor
four of the upper bound obtained by counting each row separately. -/
theorem rich_square {k : ℕ} (hk : 1 < k) (h : ¬ Summable (extremal k)) (b : ℕ) :
    ∃ m > b, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (m*m) ∧ ¬ Run S k ∧
      m * maxCard k m < 4 * S.card := by
  obtain ⟨j,hj,_,ht⟩ := square_obstruction hk h 0 (b+3)
  let m := 4^(2^j)
  have hm : b < m := lt_trans (by omega : b < j) ((Nat.lt_two_pow_self (n := j)).trans
    ((Nat.lt_two_pow_self (n := 2^j)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)))
  obtain ⟨S,hs,hf,hc⟩ := exists_maxCard hk (m*m)
  refine ⟨m,hm,S,hs,(free_iff hk).mp hf,?_⟩
  have hw : ((j+2 : ℕ) : ℝ)^2 ≤ 2 * ((j+1 : ℕ) : ℝ)^2 := by
    have h2 : (2:ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    push_cast
    nlinarith
  have hd : extremal k (2^j) < 4 * extremal k (2^(j+1)) := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < ((j+1 : ℕ) : ℝ)^2)).mp
    have hu := mul_le_mul_of_nonneg_right hw (extremal_nonneg k (2^(j+1)))
    exact ht.trans_le (by nlinarith only [hu])
  unfold extremal at hd
  rw [pow_succ (2:ℕ) j, mul_two, pow_add (4:ℕ), pow_add (4:ℝ)] at hd
  rw [hc]
  have ha : (m:ℝ) * (maxCard k m : ℝ) < 4 * (maxCard k (m*m) : ℝ) := by
    unfold m
    push_cast
    field_simp at hd
    simpa [mul_comm] using hd
  exact_mod_cast ha

theorem rich_core {S : Finset ℕ} {m R : ℕ} (f g : ℕ → ℕ)
    (hf : (S.image f).card ≤ m) (hg : (S.image g).card ≤ m) (hs : m*R < 4*S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, ∀ p ∈ ({f,g} : Set (ℕ → ℕ)),
      R ≤ 8*(T.filter fun y ↦ p y = p x).card := by
  let cost (U : Finset ℕ) := ((U.image f).card + (U.image g).card)*R
  let val (U : Finset ℕ) := 8*U.card - cost U
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image S.powerset val
    ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hTS := Finset.mem_powerset.mp hT
  have hp : 0 < val T := by
    refine lt_of_lt_of_le ?_ (hmax S (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    have he := Nat.mul_le_mul_right R (show (S.image f).card + (S.image g).card ≤ m+m by omega)
    simp only [add_mul] at he
    unfold val cost
    rw [add_mul]
    omega
  unfold val at hp
  refine ⟨T,hTS,Finset.card_pos.mp (by omega),?_⟩
  intro x hx p hpq
  obtain ⟨q,eqc⟩ : ∃ q : ℕ → ℕ, ∀ U, cost U = ((U.image p).card+(U.image q).card)*R := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpq
    rcases hpq with rfl|rfl
    · exact ⟨g,fun _ ↦ rfl⟩
    · exact ⟨f,fun _ ↦ by unfold cost; rw [add_comm]⟩
  let U := T.filter fun y ↦ ¬ p y = p x
  have hu : U ⊆ T := Finset.filter_subset _ _
  have hlt : (U.image p).card < (T.image p).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.image_mono p hu, fun hh ↦ ?_⟩
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (hh (Finset.mem_image_of_mem p hx))
    exact (Finset.mem_filter.mp hy).2 he
  have hle := Finset.card_le_card (Finset.image_mono q hu)
  have hc : cost U + R ≤ cost T := by
    rw [eqc, eqc, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm := hmax U (Finset.mem_powerset.mpr (hu.trans hTS))
  unfold val at hm
  have he : (T.filter fun y ↦ p y = p x).card + U.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  omega
end Erdos3
