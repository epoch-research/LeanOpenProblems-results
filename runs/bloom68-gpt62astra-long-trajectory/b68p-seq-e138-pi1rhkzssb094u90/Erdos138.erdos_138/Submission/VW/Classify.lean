import Submission.VW.Layout
import Submission.VW.Slope
import Submission.VW.Slow

/-!
# Classifying guarded packets

Without a short scaled-chart return, each chart visits at most one time in
any block of length `r`. This both activates the guard and bounds the cost
of removing the charts that kill the common slope. A short return, on the
other hand, lets the slow dichotomy straighten both payload coordinates.
-/

namespace VW

open Finset

/-- In a fibre with no short return, division by `r` separates the visits. -/
private theorem occ_le_of_no_short_return {α : Type*} {k r : ℕ} {g : Fin k → α}
    (hr : 0 < r) (hn : ¬ ∃ t u : Fin k, t < u ∧ u.val - t.val ≤ r ∧ g t = g u)
    (x : α) : occ g x ≤ k / r + 1 := by
  classical
  have close {i j : Fin k} (he : i.val / r = j.val / r) : j.val - i.val ≤ r := by
    have hj := Nat.lt_mul_div_succ j.val hr
    rw [← he, Nat.mul_add, Nat.mul_one] at hj
    have hi := Nat.mul_div_le i.val r
    omega
  calc
    occ g x ≤ (range (k / r + 1)).card := by
      apply card_le_card_of_injOn (fun t : Fin k ↦ t.val / r)
      · intro t _
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right t.isLt.le))
      · intro t ht u hu he
        have eq := (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
        rcases lt_trichotomy t u with h | h | h
        · exact (hn ⟨t, u, h, close he, eq⟩).elim
        · exact h
        · exact (hn ⟨u, t, h, close he.symm, eq.symm⟩).elim
    _ = _ := card_range _

private theorem occ_le_one_of_inj {α : Type*} {k : ℕ} {w : Fin k → α}
    (hi : Function.Injective w) (x : α) : occ w x ≤ 1 := by
  classical
  exact card_le_one.mpr fun t ht u hu ↦ hi ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)

/-- A key fibre lies inside the corresponding fibre of any projection. -/
private theorem occ_le_project {α δ : Type*} {k : ℕ} (w : Fin k → α) (f : α → δ) (x : α) :
    occ w x ≤ occ (f ∘ w) (f x) := by
  classical
  exact card_le_card fun t ht ↦ mem_filter.mpr ⟨mem_univ _, congrArg f (mem_filter.mp ht).2⟩

private theorem block_mass {k r : ℕ} (hrk : r ≤ k) : r * (k / r + 1) ≤ 2 * k := by
  rw [Nat.mul_add, Nat.mul_one, two_mul]
  exact Nat.add_le_add (Nat.mul_div_le k r) hrk

private theorem rare_mass {k r h : ℕ} (hrk : r ≤ k) (hrare : 32 * (h + 1) ≤ r) :
    h * (k / r + 1) ≤ k / 8 := by
  have hs : 16 * h ≤ r := by omega
  have hm := (Nat.mul_le_mul_right (k / r + 1) hs).trans (block_mass hrk)
  rw [Nat.mul_assoc] at hm
  omega

/-- Bound visits to an exceptional set by summing the fibre bound there. -/
private theorem card_visits_le {α : Type*} [DecidableEq α] {k n : ℕ} (g : Fin k → α)
    (bad : Finset α) (hn : ∀ x, occ g x ≤ n) :
    (univ.filter fun t ↦ g t ∈ bad).card ≤ bad.card * n := by
  classical
  calc
    _ = ∑ x ∈ bad, occ g x := by
      unfold occ
      convert! (sum_card_fiberwise_eq_card_filter univ bad g).symm
    _ ≤ ∑ _x ∈ bad, n := sum_le_sum fun x _ ↦ hn x
    _ = _ := by simp

/-- On deleting at most `k/8` times there are still at least `k/8` opposing
addresses, provided the retained times have distinct addresses. -/
private theorem support_of_balanced {α δ : Type*} [DecidableEq δ] {k : ℕ} {β : α → Bool}
    {w : Fin k → α} (A : Fin k → δ) (hb : Balanced β w) (bad : Finset (Fin k))
    (hbad : bad.card ≤ k / 8) (hi : Set.InjOn A {t | t ∉ bad}) (z : Bool) :
    k / 8 ≤ ((univ.filter fun t ↦ β (w t) ≠ z).image A).card := by
  classical
  let S := univ.filter fun t ↦ β (w t) ≠ z
  have hS : k ≤ 3 * S.card := by simpa only [S, Bool.eq_not] using hb (!z)
  have hleft : S.card ≤ (S \ bad).card + bad.card := card_le_card_sdiff_add_card
  calc
    k / 8 ≤ (S \ bad).card := by omega
    _ ≤ (S.image A).card := card_le_card_of_injOn A
      (fun t ht ↦ mem_image_of_mem A (mem_sdiff.mp ht).1)
      (hi.mono fun _ ht ↦ (mem_sdiff.mp ht).2)

open Polynomial in
/-- On a single straight chart, the second readout is linear (possibly
constant), while the first readout has positive degree. -/
private theorem polyWord_of_straight {m k p L a d : ℕ} [Fact p.Prime] (hm : 0 < m)
    {γ : Vec (m ^ 2)} (hγ : ∀ t, packet (chart (m ^ 2) p L (k ^ 3)) k a d t = γ)
    {v : Fin (m ^ 2) → ZMod p} (hv : v ≠ 0)
    (ha : AffineOn (packet (digit (m ^ 2) p L) k a d) Set.univ v) :
    PolyPrice.IsPolyWord (2 * m) (packet (payload m p L k) k a d) := by
  obtain ⟨P, hpos, hdeg, hP⟩ := Field.exists_polynomial_of_affineOn ha hv
  obtain ⟨c, hc⟩ := Field.tags_of_affineOn (k ^ 3) ha
  let row := Field.tag p (k ^ 3) γ
  let Q := C (row v) * X + C (row c)
  refine ⟨P, Q, hpos, hdeg, natDegree_linear_le.trans (by omega), ?_⟩
  funext t
  apply Prod.ext
  · exact hP t (Set.mem_univ _)
  · change Field.tag p (k ^ 3) (packet (chart (m ^ 2) p L (k ^ 3)) k a d t)
        (packet (digit (m ^ 2) p L) k a d t) = Q.eval (t.val : ZMod p)
    rw [hγ t, hc t (Set.mem_univ _) γ]
    simp only [Q, row, eval_add, eval_mul, eval_C, eval_X]
    ac_rfl

/-- Within a good chart fibre the tag is an affine function of the original
time with nonzero slope. Since `k < p`, it separates the packet indices. -/
private theorem eq_of_good_tag {h k p R : ℕ} [Fact p.Prime] {Γ : Fin k → Vec h}
    {x : Fin k → Fin h → ZMod p} {v : Fin h → ZMod p} (hkp : k < p)
    (ha : ∀ γ, AffineOn x {t | Γ t = γ} v) {t u : Fin k} (hΓ : Γ t = Γ u)
    (hn : Field.tag p R (Γ t) v ≠ 0)
    (he : Field.tag p R (Γ t) (x t) = Field.tag p R (Γ u) (x u)) : t = u := by
  obtain ⟨c, hc⟩ := Field.tags_of_affineOn R (ha (Γ t))
  rw [← hΓ, hc t rfl (Γ t), hc u hΓ.symm (Γ t)] at he
  have he' := mul_right_cancel₀ hn (add_left_cancel he)
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (t.isLt.trans hkp), ZMod.val_natCast_of_lt (u.isLt.trans hkp)]
    using congrArg ZMod.val he'

/-- A guarded packet either has many distinct opposing addresses for each
bit, or its payload is a polynomial word in the original time coordinate.
The guard hypothesis is needed only for this packet's own key word. -/
theorem classify_packet {m k r p L J a d : ℕ} [Fact p.Prime] (s : Setting m k r p L J)
    {B : Finset ℝ} (hb : Graded B k (p ^ (m ^ 2)) (k ^ 3)) (β : Key (m ^ 2) → Bool)
    (hd : 0 < d) (hdh : d < p ^ (m ^ 2))
    (guard : let w := packet (cellKey m p L k B) k a d
             (∀ x, r * occ w x ≤ 2 * k) → Balanced β w) :
    HardSupport (m := m) (k := k) (p := p) (L := L) B β a d ∨
      PolyPrice.IsPolyWord (2 * m) (packet (payload m p L k) k a d) := by
  classical
  let w := packet (cellKey m p L k B) k a d
  let A := packet (addr m p L k B) k a d
  let U := packet (chart (m ^ 2) p 1 (L * (k ^ 3))) k a d
  let Γ := packet (chart (m ^ 2) p L (k ^ 3)) k a d
  by_cases hw : Function.Injective w
  · have bal : Balanced β w := guard fun x ↦ calc
      r * occ w x ≤ r * 1 := Nat.mul_le_mul_left r (occ_le_one_of_inj hw x)
      _ ≤ 2 * k := by have := s.hrk; omega
    have hA : Function.Injective A := fun _ _ he ↦ hw (congrArg Prod.fst he)
    exact Or.inl (support_of_balanced A bal ∅ (by simp) hA.injOn)
  -- A repeated full key repeats both its chart projections.
  have hU : ¬ Function.Injective U := fun hi ↦ hw fun _ _ he ↦ hi (congrArg Prod.fst he)
  have hΓ : ¬ Function.Injective Γ := fun hi ↦ hw fun _ _ he ↦
    hi (congrArg (fun y : Key (m ^ 2) ↦ y.2.1) he)
  by_cases hs : ∃ t u : Fin k, t < u ∧ u.val - t.val ≤ r ∧ Γ t = Γ u
  · rcases slow_dichotomy_cube s.hk s.hrk s.hp s.hL s.hLp hd hdh hb s.hsat hU hs with
        hi | ⟨⟨γ, hγ⟩, v, hv, ha⟩
    · exact (hw hi).elim
    · exact Or.inr (polyWord_of_straight s.hm hγ hv ha)
  have visits := occ_le_of_no_short_return s.hr hs
  have bal : Balanced β w := guard fun x ↦ calc
    r * occ w x ≤ r * occ Γ x.2.1 :=
      Nat.mul_le_mul_left r (occ_le_project w (fun y ↦ y.2.1) x)
    _ ≤ r * (k / r + 1) := Nat.mul_le_mul_left r (visits _)
    _ ≤ 2 * k := block_mass s.hrk
  obtain ⟨v, hv, ha⟩ := common_slope_cube s.hk s.hp s.hkp s.hL s.hLp hd hdh hΓ
  let bad := (univ.image Γ).filter fun γ ↦ Field.tag p (k ^ 3) γ v = 0
  let E := univ.filter fun t ↦ Γ t ∈ bad
  have hlabels : bad.card ≤ m ^ 2 := by
    refine Field.card_bad_tags (univ.image Γ) ?_ s.hcode v hv
    intro γ hmem i
    obtain ⟨t, _, rfl⟩ := mem_image.mp hmem
    exact Field.chart_entry_lt (pow_pos (show 0 < k by have := s.hk; omega) _) i
  have hE : E.card ≤ k / 8 := calc
    _ ≤ bad.card * (k / r + 1) := card_visits_le Γ bad visits
    _ ≤ m ^ 2 * (k / r + 1) := Nat.mul_le_mul_right _ hlabels
    _ ≤ _ := rare_mass s.hrk s.hrare
  refine Or.inl (support_of_balanced A bal E hE ?_)
  intro t ht u _ he
  have good : Field.tag p (k ^ 3) (Γ t) v ≠ 0 := by
    intro hz
    exact ht (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_image_of_mem Γ (mem_univ t), hz⟩⟩)
  have htu : Γ t = Γ u := congrArg (fun e : Key (m ^ 2) × ZMod p × ZMod p ↦ e.1.2.1) he
  exact eq_of_good_tag s.hkp ha htu good (congrArg (fun e ↦ e.2.2) he)

end VW
