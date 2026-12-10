import FormalConjecturesUtil
import Submission.Parabola
import Submission.ParabolaGate

/-! # Representation counts for punctured parabola graphs -/

namespace Erdos66.Pencil

open Finset

/-- The graph of `x ↦ x²/u` with abscissa zero deleted. -/
noncomputable def old {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : F) : Finset (F × F) :=
  univ.filter fun q => q.1 ≠ 0 ∧ q.2 = q.1^2/u

/-- Count a representation of `n` by its first summand. -/
def cnt {G : Type*} [Sub G] [DecidableEq G] (A B : Finset G) (n : G) : ℕ :=
  (A.filter fun x => n-x ∈ B).card

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

@[simp] theorem mem_old {u : F} {q : F × F} :
    q ∈ old u ↔ q.1 ≠ 0 ∧ q.2 = q.1^2/u := mem_filter_univ q

private theorem old_ext {u : F} {p q : F × F} (hp : p ∈ old u) (hq : q ∈ old u)
    (h : p.1 = q.1) : p = q :=
  Prod.ext h (by rw [(mem_old.mp hp).2, (mem_old.mp hq).2, h])

theorem old_disjoint {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Disjoint (old u) (old v) := by
  apply disjoint_left.mpr
  intro q hqu hqv
  obtain ⟨hx, hy⟩ := mem_old.mp hqu
  have he := (div_eq_div_iff hu hv).mp (hy.symm.trans (mem_old.mp hqv).2)
  exact huv (mul_left_cancel₀ (pow_ne_zero 2 hx) he).symm

@[simp] theorem card_old (u : F) : (old u).card = Fintype.card F - 1 := by
  calc
    _ = ((univ : Finset F).erase 0).card := by
      apply card_bij (fun q _ => q.1)
      · exact fun q hq => mem_erase.mpr ⟨(mem_old.mp hq).1, mem_univ _⟩
      · exact fun _ hp _ hq h => old_ext hp hq h
      · intro x hx
        exact ⟨(x, x^2/u), mem_old.mpr ⟨(mem_erase.mp hx).1, rfl⟩, rfl⟩
    _ = _ := by rw [card_erase_of_mem (mem_univ _), card_univ]

/-- The abscissa encodes a representation, even if a coefficient vanishes. -/
theorem cnt_old_eq_properCount (u v : F) (n : F × F) :
    cnt (old u) (old v) n = CR.properCount u v n.1 n.2 := by
  unfold cnt CR.properCount
  apply card_bij (fun q _ => q.1)
  · intro q hq
    obtain ⟨hu, hv⟩ := mem_filter.mp hq
    obtain ⟨hx, hy⟩ := mem_old.mp hu
    obtain ⟨hz, hw⟩ := mem_old.mp hv
    change n.1 - q.1 ≠ 0 at hz
    change n.2 - q.2 = (n.1 - q.1)^2/v at hw
    apply (mem_filter_univ _).mpr
    refine ⟨⟨hx, (sub_ne_zero.mp hz).symm⟩, ?_⟩
    rw [← hy, ← hw]
    abel
  · exact fun _ hp _ hq h => old_ext (mem_filter.mp hp).1 (mem_filter.mp hq).1 h
  · intro x hx
    obtain ⟨⟨h0, hs⟩, ht⟩ := (mem_filter_univ _).mp hx
    refine ⟨(x, x^2/u), mem_filter.mpr ⟨mem_old.mpr ⟨h0, rfl⟩, mem_old.mpr ?_⟩, rfl⟩
    change n.1 - x ≠ 0 ∧ n.2 - x^2/u = (n.1 - x)^2/v
    refine ⟨sub_ne_zero.mpr hs.symm, ?_⟩
    rw [← ht]
    abel

theorem cnt_old_le_two (hF : ringChar F ≠ 2) (u v : F) (n : F × F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hsum : u + v ≠ 0) : cnt (old u) (old v) n ≤ 2 := by
  rw [cnt_old_eq_properCount]
  exact (CR.properCount_le u v n.1 n.2).trans (CR.graphCount_le_two hF u v n.1 n.2 hu hv hsum)

/-- Project a horizontal section injectively into the square roots of `y*u`. -/
theorem old_section_le_two (u y : F) (hu : u ≠ 0) :
    ((old u).filter fun q => q.2 = y).card ≤ 2 := by
  calc
    _ ≤ (Polynomial.nthRoots 2 (y*u)).toFinset.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro q hq
        obtain ⟨h, hy⟩ := mem_filter.mp hq
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_nthRoots (by decide : 0 < 2)).mpr
        exact (div_eq_iff hu).mp ((mem_old.mp h).2.symm.trans hy)
      · intro p hp q hq e
        exact old_ext (mem_filter.mp hp).1 (mem_filter.mp hq).1 e
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _)

private theorem on_of_mem_old {u v : F} {n q : F × F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hq : q ∈ old u) (hr : n - q ∈ old v) :
    ParabolaGate.On u v n.1 n.2 (q.1/u) ((n-q).1/v) := by
  have scaled (k x : F) (hk : k ≠ 0) : k * (x/k)^2 = x^2/k := by
    field_simp [hk]
  constructor
  · rw [mul_div_cancel₀ _ hu, mul_div_cancel₀ _ hv]
    change q.1 + (n.1 - q.1) = n.1
    abel
  · rw [scaled _ _ hu, scaled _ _ hv, ← (mem_old.mp hq).2, ← (mem_old.mp hr).2]
    change q.2 + (n.2 - q.2) = n.2
    abel

/-- The chord condition on the colours prevents a second representation with the same
ordered pair of tags. No inequality between the tags themselves is needed. -/
theorem cnt_old_refined_le_one {H : ℕ} (c : F → Fin H) {u v : F}
    (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcolor : ∀ m d : F, d ≠ 0 → c (m+d) = c (m-d) → c (m+(u/v)*d) ≠ c (m-(u/v)*d))
    (n : F × F) (a b : Fin H) :
    cnt ((old u).filter fun x => c (x.1/u) = a) ((old v).filter fun x => c (x.1/v) = b) n ≤ 1 := by
  unfold cnt
  apply card_le_one.mpr
  intro p hp q hq
  simp only [mem_filter] at hp hq
  obtain ⟨⟨hpu, hpa⟩, hpv, hpb⟩ := hp
  obtain ⟨⟨hqu, hqa⟩, hqv, hqb⟩ := hq
  have e := (ParabolaGate.injective_on_tags c c h2 hu hv hcolor
    (on_of_mem_old hu hv hpu hpv) (on_of_mem_old hu hv hqu hqv)
    (hpa.trans hqa.symm) (hpb.trans hqb.symm)).1
  exact old_ext hpu hqu ((div_left_inj' hu).mp e)

end Erdos66.Pencil
