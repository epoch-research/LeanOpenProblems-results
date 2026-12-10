import Submission.InvBase

/-!
# Finite screening and the coarse wedge count

All counts are directed, as in `InvBase`. A mate-list bound is a bound on
incidences, i.e. it is only required when the two labels form a flag. Nothing
in the wedge bound treats the low/low square count as monotone.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G B : SimpleGraph V}

theorem trim_nb_mono (hle : B ≤ G) (x : V) : nb B x ⊆ nb G x :=
  fun _ hy ↦ (mem_nb ..).mpr (hle ((mem_nb ..).mp hy))

theorem trim_mass_mono (hle : B ≤ G) : mass B ≤ mass G :=
  sum_le_sum fun x _ ↦ card_le_card (trim_nb_mono hle x)

theorem trim_cd_mono (hle : B ≤ G) (x z : V) : cd B x z ≤ cd G x z := by
  apply card_le_card
  intro v hv
  obtain ⟨hx, hz⟩ := (mem_co ..).mp hv
  exact (mem_co ..).mpr ⟨hle hx, hle hz⟩

theorem trim_h_mono (hle : B ≤ G) (L : ℕ) (x v : V) : h B L x v ≤ h G L x v := by
  apply card_le_card
  intro z hz
  obtain ⟨hz, hzx, hc⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨trim_nb_mono hle v hz, hzx, hc.trans (trim_cd_mono hle x z)⟩

private theorem sum_swap_inc {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) (f : V → V → A) :
    (∑ x, ∑ y ∈ nb G x, f x y) = ∑ x, ∑ y ∈ nb G x, f y x := by
  have eqn (x : V) (g : V → A) : (∑ y ∈ nb G x, g y) = ∑ y, if G.Adj x y then g y else 0 := by
    simpa only [mem_nb] using (sum_ite_mem_eq (nb G x) g).symm
  simp_rw [eqn]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [G.adj_comm]

/-- Screen directed incidences by `p` and discard the underlying edge if
*either* orientation fails. -/
def trimMask (G : SimpleGraph V) (p : V → V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ p x y ∧ p y x
  symm := ⟨fun _ _ hh ↦ ⟨hh.1.symm, hh.2.2, hh.2.1⟩⟩
  loopless := ⟨fun x hh ↦ G.loopless.irrefl x hh.1⟩

omit [Fintype V] in
theorem trimMask_le (G : SimpleGraph V) (p : V → V → Prop) : trimMask G p ≤ G := fun _ _ hh ↦ hh.1

/-- Counting both orientations costs at most twice the number of failing flags. -/
theorem trimMask_loss_le (G : SimpleGraph V) (p : V → V → Prop) :
    mass G - mass (trimMask G p) ≤ 2 * ∑ x, ∑ y ∈ nb G x, if p x y then 0 else 1 := by
  have hs (x : V) : nb (trimMask G p) x = (nb G x).filter (fun y ↦ p x y ∧ p y x) := by
    ext y; simp [trimMask]
  let f (x y : V) : ℕ := if p x y then 0 else 1
  have hsum : mass G ≤ ∑ x, ∑ y ∈ nb G x, ((if p x y ∧ p y x then 1 else 0) + f x y + f y x) := by
    apply sum_le_sum
    intro x _
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro y _
    by_cases h₁ : p x y <;> by_cases h₂ : p y x <;> simp [f, *]
  have hm : (∑ x, ∑ y ∈ nb G x, if p x y ∧ p y x then 1 else 0) = mass (trimMask G p) := by
    simp only [mass, hs, card_filter]
  simp only [sum_add_distrib, hm, ← sum_swap_inc G f] at hsum
  change _ ≤ 2 * ∑ x, ∑ y ∈ nb G x, f x y
  omega

/-- The directed sum over high pairs counts all mate-list entries exactly. -/
theorem trim_heavySum_eq (G : SimpleGraph V) (L : ℕ) :
    heavySum G L = ∑ x, ∑ v ∈ nb G x, h G L x v := by
  have hp (x z : V) : (if hi G L x z then cd G x z else 0) =
      ∑ v ∈ nb G x, if z ∈ nb G v ∧ hi G L x z then 1 else 0 := by
    by_cases hh : hi G L x z
    · rw [if_pos hh, cd, co, ← filter_mem_eq_inter, card_filter]
      refine sum_congr rfl fun v _ ↦ ?_
      simp [hh, G.adj_comm z v]
    · simp [hh]
  unfold heavySum
  simp_rw [hp]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_boole]
  apply congrArg Finset.card
  ext z; simp [mates]

/-- Heavy screening, with the test evaluated in the input graph. -/
def trimScreen (G : SimpleGraph V) (L K : ℕ) := trimMask G (fun x v ↦ h G L x v ≤ K)

theorem trimScreen_le (G : SimpleGraph V) (L K : ℕ) : trimScreen G L K ≤ G := trimMask_le ..

theorem trimScreen_lists (G : SimpleGraph V) (L K : ℕ) {x v : V}
    (hf : (trimScreen G L K).Adj x v) : h (trimScreen G L K) L x v ≤ K :=
  (trim_h_mono (trimScreen_le ..) ..).trans hf.2.1

/-- The loss in directed mass times the first rejected list size is at most
`2Λ`. No positivity or nonemptiness hypotheses. -/
theorem trimScreen_loss (G : SimpleGraph V) (L K : ℕ) :
    (mass G - mass (trimScreen G L K)) * (K+1) ≤ 2 * heavySum G L := by
  unfold trimScreen
  apply (Nat.mul_le_mul_right (K+1) (trimMask_loss_le G (fun x v ↦ h G L x v ≤ K))).trans
  rw [mul_assoc, trim_heavySum_eq]
  apply Nat.mul_le_mul_left
  simp only [sum_mul]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun v _ ↦ ?_
  split_ifs with hp
  · simp
  · simpa using Nat.succ_le_of_lt (Nat.lt_of_not_ge hp)

/-- Includes the backtracking wedges, so this is an exact degree-square identity. -/
theorem trim_sum_degree_sq_eq (G : SimpleGraph V) :
    (∑ x, (nb G x).card ^ 2) = ∑ v, ∑ w, cd G v w := by
  have pair (v w : V) : cd G v w = ∑ x ∈ nb G v, if G.Adj x w then 1 else 0 := by
    rw [cd, co, ← filter_mem_eq_inter, card_filter]
    exact sum_congr rfl fun x _ ↦ by simp [G.adj_comm w x]
  have row (v : V) : (∑ w, cd G v w) = ∑ x ∈ nb G v, (nb G x).card := by
    simp_rw [pair]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_boole]
    apply congrArg Finset.card
    ext w; simp
  rw [show (∑ v, ∑ w, cd G v w) = _ from sum_congr rfl fun v _ ↦ row v]
  rw [sum_swap_inc G (fun _ x ↦ (nb G x).card)]
  simp [sq]

/-- If a low pair has more than `1+K` common neighbors, *each* of its
centers must have a low opposite diagonal. So the whole pair is charged to
ordered low/low squares. Backtracking wedges contribute exactly `mass G`. -/
theorem trim_sum_degree_sq_le (G : SimpleGraph V) (L K : ℕ)
    (lists : ∀ x v, G.Adj x v → h G L x v ≤ K) :
    (∑ x, (nb G x).card ^ 2) ≤
      (K+1) * Fintype.card V ^ 2 + mass G + heavySum G L + lowSquares G L := by
  let q (v w : V) := if v ≠ w ∧ cd G v w < L then
    ∑ x ∈ co G v w, ((co G v w).filter (fun z ↦ z ≠ x ∧ cd G x z < L)).card else 0
  have hpair (v w : V) : cd G v w ≤ (K+1) + (if w = v then (nb G v).card else 0) +
      (if hi G L v w then cd G v w else 0) + q v w := by
    by_cases he : w = v
    · subst w; simp only [cd, co, inter_self, if_true]; omega
    by_cases hh : hi G L v w
    · simp only [if_pos hh]; omega
    have hlow : v ≠ w ∧ cd G v w < L := ⟨Ne.symm he, lt_of_not_ge (fun hc ↦ hh ⟨Ne.symm he, hc⟩)⟩
    by_cases hsmall : cd G v w ≤ K+1
    · omega
    have hq : cd G v w ≤ q v w := by
      simp only [q, if_pos hlow]
      rw [cd, card_eq_sum_ones]
      refine sum_le_sum fun x hx ↦ card_pos.mpr ?_
      by_contra hem
      have hsub : (co G v w).erase x ⊆ mates G L x v := by
        intro z hz
        obtain ⟨hne, hzc⟩ := mem_erase.mp hz
        refine mem_filter.mpr ⟨inter_subset_left hzc, Ne.symm hne, ?_⟩
        by_contra! hlt
        have hz' : z ∈ (co G v w).filter (fun z ↦ z ≠ x ∧ cd G x z < L) := mem_filter.mpr ⟨hzc,hne,hlt⟩
        exact hem ⟨z, hz'⟩
      have hcard : ((co G v w).erase x).card ≤ K :=
        (card_le_card hsub).trans (lists x v ((mem_co ..).mp hx).1.symm)
      have := card_erase_add_one hx
      exact hsmall (show (co G v w).card ≤ K+1 by omega)
    omega
  rw [trim_sum_degree_sq_eq]
  refine (sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ hpair v w).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
    if_true, heavySum, mass, lowSquares, q, Nat.cast_id]
  ring

/-- Discrete Cauchy in the exact mass convention of `InvBase`. -/
theorem trim_cauchy (G : SimpleGraph V) : mass G ^ 2 ≤ Fintype.card V * ∑ x, (nb G x).card ^ 2 := by
  simpa [mass] using sum_mul_sq_le_sq_mul_sq (R := ℕ) univ (fun _ : V ↦ 1) (fun x ↦ (nb G x).card)

end
end Inv713
