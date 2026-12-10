import Submission.Upper.Anchored.Heavy

/-! # Recursive admissibility, good fibres, and packing

Only good/admissible fibres are bounded. No claim is made about the number of
raw paths with given endpoints.
-/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths

/-- Increasing, deliberately generous integer thresholds. -/
def threshold (L R : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => threshold L R k + 1 + (threshold L R k) ^ R * (k + 1) ^ 2 * (threshold L R k) ^ 2

theorem threshold_mono (L R : ℕ) : Monotone (threshold L R) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [threshold]
  omega

theorem threshold_ge (L R k : ℕ) : L ≤ threshold L R k := threshold_mono L R (Nat.zero_le k)

theorem threshold_pos {L R k : ℕ} (hL : 0 < L) : 0 < threshold L R k :=
  hL.trans_le (threshold_ge L R k)

theorem threshold_step (L R : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    threshold L R k = threshold L R (k - 1) + 1 +
      (threshold L R (k - 1)) ^ R * k ^ 2 * (threshold L R (k - 1)) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

variable {W : Type*} [Fintype W] {G : SimpleGraph W}

/-- Goodness is defined recursively through all positive-length proper segments.
One-edge (and zero-edge) paths are automatically good. -/
noncomputable def Good (f : ℕ → ℕ) (k : ℕ) (p : Path G k) : Prop :=
  if hk : k ≤ 1 then True else
    let admissible : Path G k → Prop := fun q =>
      ∀ (a b : ℕ) (hab : a + b ≤ k), 1 ≤ b → ∀ hb : b < k, Good f b (q.segment a b hab)
    admissible p ∧ (Finset.univ.filter fun q : Path G k =>
      admissible q ∧ q.endpoints = p.endpoints).card ≤ f k
termination_by k

def Admissible (f : ℕ → ℕ) {k : ℕ} (p : Path G k) : Prop :=
  ∀ (a b : ℕ) (hab : a + b ≤ k), 1 ≤ b → b < k → Good f b (p.segment a b hab)

noncomputable def admissibleFiber (f : ℕ → ℕ) (k : ℕ) (u v : W) : Finset (Path G k) :=
  Finset.univ.filter fun p => Admissible f p ∧ p.start = u ∧ p.finish = v

noncomputable def goodFiber (f : ℕ → ℕ) (k : ℕ) (u v : W) : Finset (Path G k) :=
  Finset.univ.filter fun p => Good f k p ∧ p.start = u ∧ p.finish = v

theorem good_short (f : ℕ → ℕ) {k : ℕ} (hk : k ≤ 1) (p : Path G k) : Good f k p := by
  rw [Good]
  exact dif_pos hk ▸ trivial

theorem good_iff (f : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k) (p : Path G k) :
    Good f k p ↔ Admissible f p ∧ (admissibleFiber (G := G) f k p.start p.finish).card ≤ f k := by
  rw [Good]
  simp only [show ¬k ≤ 1 by omega, dite_false]
  simp only [Admissible, admissibleFiber, Path.endpoints, Prod.mk.injEq]

theorem good_admissible {f : ℕ → ℕ} {k : ℕ} {p : Path G k} (hp : Good f k p) :
    Admissible f p := by
  by_cases hk : k ≤ 1
  · intro a b hab hb hbk
    omega
  · exact ((good_iff f (by omega) p).mp hp).1

theorem card_short_fiber {k : ℕ} (hk : k ≤ 1) (u v : W) :
    (Finset.univ.filter fun p : Path G k => p.start = u ∧ p.finish = v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hpu, hpv⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hqu, hqv⟩ := Finset.mem_filter.mp hq
  ext i
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    simpa only [hi', Path.start] using hpu.trans hqu.symm
  · have hi' : i = Fin.last k := Fin.ext (by dsimp; omega)
    simpa only [hi', Path.finish] using hpv.trans hqv.symm

/-- Uniform bound for a good endpoint fibre, not a raw endpoint fibre. -/
theorem card_goodFiber_le (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) (k : ℕ) (u v : W) :
    (goodFiber (G := G) f k u v).card ≤ f k := by
  by_cases hk : k ≤ 1
  · apply (le_trans ?_ (card_short_fiber (G := G) hk u v)).trans (hf k)
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
  by_cases hn : (goodFiber (G := G) f k u v).Nonempty
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨_, hpg, hpu, hpv⟩ := Finset.mem_filter.mp hp
    have hbound := ((good_iff f (by omega) p).mp hpg).2
    rw [hpu, hpv] at hbound
    apply le_trans (Finset.card_le_card ?_) hbound
    intro q hq
    obtain ⟨_, hqg, hqu, hqv⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good_admissible hqg, hqu, hqv⟩
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.zero_le]

theorem card_good_family_le (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) {k : ℕ}
    (P : Finset (Path G k)) (u v : W)
    (hp : ∀ p ∈ P, Good f k p ∧ p.start = u ∧ p.finish = v) : P.card ≤ f k := by
  apply le_trans (Finset.card_le_card ?_) (card_goodFiber_le f hf k u v)
  intro p hp'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp p hp'⟩

/-- Bounded good prefixes and suffixes multiply. This applies to arbitrary
subfamilies and is used both in packing and in the final anchor fibre. -/
theorem card_split_good_le (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) {k : ℕ}
    (P : Finset (Path G k)) (u v w : W) (a : ℕ) (ha : a ≤ k)
    (hend : ∀ p ∈ P, p.start = u ∧ p.finish = v ∧ p ⟨a, by omega⟩ = w)
    (hprefix : ∀ p ∈ P, Good f a (p.prefix a ha))
    (hsuffix : ∀ p ∈ P, Good f (k - a) (p.segment a (k - a) (by omega))) :
    P.card ≤ f a * f (k - a) := by
  apply (card_le_mul_split_images P a ha).trans
  apply Nat.mul_le_mul
  · apply card_good_family_le f hf _ u w
    intro p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    refine ⟨hprefix p' hp', by simpa using (hend p' hp').1, ?_⟩
    simpa [Path.prefix] using (hend p' hp').2.2
  · apply card_good_family_le f hf _ w v
    intro p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    refine ⟨hsuffix p' hp', by simpa using (hend p' hp').2.2, ?_⟩
    have hnum : a + (k - a) = k := Nat.add_sub_of_le ha
    change p' ⟨a + (k - a), by omega⟩ = v
    simpa only [hnum, Path.finish, Fin.last] using (hend p' hp').2.1

/-- An admissible path with an internal vertex prescribed has bounded
multiplicity by the product of its proper good segments. -/
theorem card_admissible_at_le (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) {k : ℕ}
    (u v w : W) (a : ℕ) (ha0 : 0 < a) (hak : a < k) :
    ((admissibleFiber (G := G) f k u v).filter fun p => p ⟨a, by omega⟩ = w).card ≤
      f a * f (k - a) := by
  apply card_split_good_le f hf _ u v w a (by omega)
  · intro p hp
    obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hu, hv⟩ := Finset.mem_filter.mp hp
    exact ⟨hu, hv, hw⟩
  · intro p hp
    have hadm := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    exact hadm 0 a (by omega) ha0 hak
  · intro p hp
    have hadm := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    exact hadm a (k - a) (by omega) (by omega) (by omega)

theorem card_admissible_internal_le (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) (hmono : Monotone f)
    {k : ℕ} (u v w : W) :
    ((admissibleFiber (G := G) f k u v).filter fun p => w ∈ p.internal).card ≤
      (k - 1) * (f (k - 1)) ^ 2 := by
  have h := card_filter_internal_le_sum (admissibleFiber (G := G) f k u v) w
    (fun _ => (f (k - 1)) ^ 2) (fun j => ?_)
  · simpa using h
  · apply (card_admissible_at_le f hf u v w (j.val + 1) (by omega) (by omega)).trans
    simpa only [pow_two] using Nat.mul_le_mul (hmono (by omega : j.val + 1 ≤ k - 1))
      (hmono (by omega : k - (j.val + 1) ≤ k - 1))

/-- Manuscript Lemma 4, with the larger recursive thresholds. -/
theorem admissible_nongood_rich {L R k : ℕ} (hL : 0 < L) (hk : 2 ≤ k)
    (p : Path G k) (hadm : Admissible (threshold L R) p) (hbad : ¬Good (threshold L R) k p) :
    Rich G k ((threshold L R (k - 1)) ^ R) p.start p.finish := by
  let F := threshold L R (k - 1)
  have hf (k : ℕ) : 1 ≤ threshold L R k := threshold_pos hL
  have hcount : threshold L R k < (admissibleFiber (G := G) (threshold L R) k p.start p.finish).card := by
    by_contra hn
    exact hbad ((good_iff _ hk p).mpr ⟨hadm, by omega⟩)
  have hth := threshold_step L R (show 1 ≤ k by omega)
  have hlarge : (F ^ R - 1) * (k - 1) * ((k - 1) * F ^ 2) <
      (admissibleFiber (G := G) (threshold L R) k p.start p.finish).card := by
    have hfactor : (F ^ R - 1) * (k - 1) * ((k - 1) * F ^ 2) ≤ F ^ R * k ^ 2 * F ^ 2 := by
      calc
        _ = (F ^ R - 1) * ((k - 1) * (k - 1)) * F ^ 2 := by ring
        _ ≤ F ^ R * (k * k) * F ^ 2 := by gcongr <;> omega
        _ = _ := by ring
    dsimp only [F] at hfactor ⊢
    omega
  obtain ⟨S, hS, hs, hpair⟩ := exists_many_internal_disjoint
    (admissibleFiber (G := G) (threshold L R) k p.start p.finish) hk ((k - 1) * F ^ 2) (F ^ R)
    (fun w => card_admissible_internal_le _ hf (threshold_mono L R) _ _ w) hlarge
  refine ⟨S, hs, ?_, hpair⟩
  intro q hq
  exact (Finset.mem_filter.mp (hS hq)).2.2

/-- A nongood path contains an admissible nongood segment of positive minimal
length. This avoids any assertion about arbitrary heavy raw paths. -/
theorem nongood_has_admissible_segment (f : ℕ → ℕ) {k : ℕ} (p : Path G k) (hp : ¬Good f k p) :
    ∃ (a b : ℕ) (hab : a + b ≤ k), 2 ≤ b ∧
      Admissible f (p.segment a b hab) ∧ ¬Good f b (p.segment a b hab) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk : 2 ≤ k := by
      by_contra hn
      exact hp (good_short f (by omega) p)
    by_cases hadm : Admissible f p
    · have heq : p.segment 0 k (by omega) = p := by ext i; simp
      exact ⟨0, k, by omega, hk, heq.symm ▸ hadm, heq.symm ▸ hp⟩
    · simp only [Admissible, not_forall] at hadm
      obtain ⟨a, b, hab, hb, hbk, hbad⟩ := hadm
      obtain ⟨a', b', hab', hb', hadm', hbad'⟩ := ih b hbk (p.segment a b hab) hbad
      refine ⟨a + a', b', by omega, hb', ?_, ?_⟩
      · simpa only [Path.segment_segment] using hadm'
      · simpa only [Path.segment_segment] using hbad'

/-- All segments through length `m` are good, including the harmless lengths
zero and one. -/
def Clean (f : ℕ → ℕ) (m : ℕ) {k : ℕ} (p : Path G k) : Prop :=
  ∀ (a b : ℕ) (hab : a + b ≤ k), b ≤ m → Good f b (p.segment a b hab)

theorem not_clean_has_bad_segment (f : ℕ → ℕ) (m : ℕ) {k : ℕ} (p : Path G k)
    (hp : ¬Clean f m p) :
    ∃ (a b : ℕ) (hab : a + b ≤ k), 2 ≤ b ∧ b ≤ m ∧
      Admissible f (p.segment a b hab) ∧ ¬Good f b (p.segment a b hab) := by
  simp only [Clean, not_forall] at hp
  obtain ⟨a, b, hab, hbm, hbad⟩ := hp
  obtain ⟨a', b', hab', hb', hadm', hbad'⟩ := nongood_has_admissible_segment f _ hbad
  refine ⟨a + a', b', by omega, hb', by omega, ?_, ?_⟩
  · simpa only [Path.segment_segment] using hadm'
  · simpa only [Path.segment_segment] using hbad'

end Erdos571Proof.Anchored
