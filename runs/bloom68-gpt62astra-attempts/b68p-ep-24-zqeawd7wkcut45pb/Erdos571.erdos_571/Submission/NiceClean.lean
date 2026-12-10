import Submission.NiceExtension

/-! One cleaning stage: forbid every occurrence of a heavy slice, at every position. -/

namespace E571.Nice
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type}

/-- The paths left after banning `H` at every position. -/
def avoid (Q : (n : ℕ) → Finset (Seq W n)) {j : ℕ} (H : Finset (Seq W j))
    (n : ℕ) : Finset (Seq W n) :=
  (Q n).filter fun p => ∀ a (h : a+j ≤ n), cut p a j h ∉ H

theorem hereditary_avoid {G : SimpleGraph W} {Q : (n : ℕ) → Finset (Seq W n)}
    (hq : Hereditary G Q) {j : ℕ} (H : Finset (Seq W j)) : Hereditary G (avoid Q H) where
  path hp := hq.path (mem_filter.mp hp).1
  slice hp a l ha := by
    obtain ⟨hpQ,havoid⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hq.slice hpQ a l ha, ?_⟩
    intro b hb
    rw [cut_cut]; exact havoid (a+b) (by omega)

def heavySet {j : ℕ} (S : Finset (Seq W j)) (T : ℕ) : Finset (Seq W j) :=
  S.filter fun p => T < (fiber₂ S (p 0) (p (Fin.last j))).card

theorem fiber_mono {j : ℕ} {S U : Finset (Seq W j)} (hs : S ⊆ U) (x y : W) :
    (fiber₂ S x y).card ≤ (fiber₂ U x y).card :=
  card_le_card (filter_subset_filter _ hs)

/-- At the newly cleaned length, a nonempty surviving fiber was not over threshold. -/
theorem new_fiber (Q : (n : ℕ) → Finset (Seq W n)) (j T : ℕ) (x y : W) :
    (fiber₂ (avoid Q (heavySet (Q j) T) j) x y).card ≤ T := by
  classical
  let H := heavySet (Q j) T
  change (fiber₂ (avoid Q H j) x y).card ≤ T
  by_cases he : (fiber₂ (avoid Q H j) x y).Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨hp',hx,hy⟩ := mem_filter.mp hp
    obtain ⟨hpQ,havoid⟩ := mem_filter.mp hp'
    have hn : p ∉ H := by simpa only [cut_all] using havoid 0 (by omega)
    refine (fiber_mono (show avoid Q H j ⊆ Q j from filter_subset ..) x y).trans ?_
    by_contra! hm
    exact hn (mem_filter.mpr ⟨hpQ, by rw [hx,hy]; exact hm⟩)
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- Union bound over the positions of a banned slice in a length-`L` path. -/
theorem avoid_cost [Fintype W] {G : SimpleGraph W} {Q : (n : ℕ) → Finset (Seq W n)}
    (hq : Hereditary G Q) {Δ j L : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ) (hj : j ≤ L)
    (H : Finset (Seq W j)) :
    (Q L).card ≤ (avoid Q H L).card + (L+1) * (H.card * Δ^(L-j)) := by
  classical
  have pos (i : Fin (L-j+1)) : i.val+j ≤ L := by omega
  let A (i : Fin (L-j+1)) := (Q L).filter fun p => cut p i.val j (pos i) ∈ H
  have hcover : Q L ⊆ avoid Q H L ∪ univ.biUnion A := by
    intro p hp
    by_cases hall : ∀ a (ha : a+j ≤ L), cut p a j ha ∉ H
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hall⟩)
    · push Not at hall
      obtain ⟨a,ha,hin⟩ := hall
      let i : Fin (L-j+1) := ⟨a,by omega⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hp,hin⟩⟩)
  have hc : (univ.biUnion A).card ≤ (L+1) * (H.card * Δ^(L-j)) := calc
    _ ≤ ∑ i, (A i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin (L-j+1), H.card * Δ^(L-j) := by
      apply sum_le_sum; intro i _
      exact extensions hΔ H L i.val (pos i) (A i) (fun _ h => hq.path (mem_filter.mp h).1)
        (fun _ h => (mem_filter.mp h).2)
    _ = (L-j+1) * (H.card * Δ^(L-j)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact (card_le_card hcover).trans ((card_union_le ..).trans (Nat.add_le_add_left hc _))

/-- Upper bound for the cost per length, after scaling by the HeavyStep denominator. -/
def charge (K L : ℕ) := (L+1) * (K+1)^L

theorem scaled_cost [Fintype W] {G : SimpleGraph W} {Q : (n : ℕ) → Finset (Seq W n)}
    (hq : Hereditary G Q) {B K d j L : ℕ} (hΔ : ∀ x, G.degree x ≤ K*d) (hj : j ≤ L)
    (H : Finset (Seq W j)) (hh : B * H.card ≤ Fintype.card W * d^j) :
    B * (Q L).card ≤ B * (avoid Q H L).card + charge K L * (Fintype.card W * d^L) := by
  have hk : K^(L-j) ≤ (K+1)^L := (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hd : d^j * d^(L-j) = d^L := by rw [← pow_add, Nat.add_sub_of_le hj]
  calc
    _ ≤ B * ((avoid Q H L).card + (L+1) * (H.card * (K*d)^(L-j))) :=
      Nat.mul_le_mul_left B (avoid_cost hq hΔ hj H)
    _ = B * (avoid Q H L).card + (L+1) * (K^(L-j) * ((B*H.card) * d^(L-j))) := by
      rw [mul_pow]; ring
    _ ≤ B * (avoid Q H L).card + (L+1) * ((K+1)^L * ((Fintype.card W * d^j) * d^(L-j))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hh))) _
    _ = _ := by rw [Nat.mul_assoc (Fintype.card W), hd]; unfold charge; ring

end
end E571.Nice
