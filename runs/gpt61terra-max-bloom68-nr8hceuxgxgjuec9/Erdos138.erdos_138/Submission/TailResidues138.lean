import Submission.NearPower138

/-!
# Residues and extendable subset-sum windows

Tools for converting equal-gap pairs and residue generators into contiguous
prime subset-sum windows.
-/

open Finset
open scoped BigOperators

namespace TailResidues

/-- Subset sums of natural numbers, reduced modulo m. -/
def residues (m : ℕ) (S : Finset ℕ) : Finset (ZMod m) :=
  S.powerset.image (fun (T : Finset ℕ) => ∑ t ∈ T, (t : ZMod m))

lemma mem_residues_iff (m : ℕ) (S : Finset ℕ) (x : ZMod m) :
    x ∈ residues m S ↔ ∃ T ⊆ S, (∑ t ∈ T, (t : ZMod m)) = x := by
  simp [residues]

lemma residues_mono (m : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    residues m S ⊆ residues m T := by
  intro x hx
  obtain ⟨U, hUS, hsum⟩ := (mem_residues_iff m S x).mp hx
  exact (mem_residues_iff m T x).mpr ⟨U, hUS.trans h, hsum⟩

lemma zero_mem_residues (m : ℕ) (S : Finset ℕ) : 0 ∈ residues m S := by
  apply (mem_residues_iff m S 0).mpr
  exact ⟨∅, by simp, by simp⟩

lemma add_mem_residues_insert {m q : ℕ} {S : Finset ℕ} (hq : q ∉ S)
    {x : ZMod m} (hx : x ∈ residues m S) : (q : ZMod m) + x ∈ residues m (insert q S) := by
  obtain ⟨U, hUS, hsum⟩ := (mem_residues_iff m S x).mp hx
  have hqU : q ∉ U := fun h => hq (hUS h)
  apply (mem_residues_iff m (insert q S) _).mpr
  refine ⟨insert q U, insert_subset_insert _ hUS, ?_⟩
  rw [Finset.sum_insert hqU, hsum]

lemma generator_escape (m : ℕ) [NeZero m] (S : Finset (ZMod m))
    (hzero : 0 ∈ S) (hproper : S ≠ univ) (a : ZMod m) (ha : IsUnit a) :
    ∃ x ∈ S, a + x ∉ S := by
  classical
  by_contra h
  have hclosed : ∀ x ∈ S, a + x ∈ S := by
    intro x hx
    by_contra hax
    exact h ⟨x, hx, hax⟩
  have hmultiples : ∀ n : ℕ, (n : ZMod m) * a ∈ S := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      have := hclosed _ ih
      simpa [Nat.cast_succ, add_mul, add_comm] using this
  obtain ⟨u, hu⟩ := ha
  have hall : ∀ x : ZMod m, x ∈ S := by
    intro x
    let y : ZMod m := x * (↑(u⁻¹) : ZMod m)
    have hy := hmultiples y.val
    have hymul : (y.val : ZMod m) * a = x := by
      rw [ZMod.natCast_zmod_val, ← hu]
      dsimp [y]
      simp [mul_assoc]
    rwa [hymul] at hy
  apply hproper
  apply Finset.eq_univ_iff_forall.mpr
  exact hall

lemma residues_grow (m : ℕ) [NeZero m] {S : Finset ℕ} {a : ℕ}
    (ha : a ∉ S) (hunit : IsUnit (a : ZMod m))
    (hproper : residues m S ≠ univ) :
    (residues m S).card < (residues m (insert a S)).card := by
  obtain ⟨x, hx, hnot⟩ := generator_escape m (residues m S)
    (zero_mem_residues m S) hproper (a : ZMod m) hunit
  apply Finset.card_lt_card
  refine ⟨residues_mono m (Finset.subset_insert a S), ?_⟩
  intro hback
  exact hnot (hback (add_mem_residues_insert ha hx))

lemma card_or_full (m : ℕ) [NeZero m] (S : Finset ℕ)
    (hunit : ∀ a ∈ S, IsUnit (a : ZMod m)) :
    S.card + 1 ≤ (residues m S).card ∨ residues m S = univ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      left
      simp only [Finset.card_empty, Nat.zero_add]
      exact Finset.card_pos.mpr ⟨0, zero_mem_residues m ∅⟩
  | @insert a S ha ih =>
      have hu : IsUnit (a : ZMod m) := hunit a (mem_insert_self _ _)
      have hS : ∀ b ∈ S, IsUnit (b : ZMod m) := fun b hb => hunit b (mem_insert_of_mem hb)
      rcases ih hS with hsmall | hfull
      · by_cases hproper : residues m S = univ
        · right
          have hsub := residues_mono m (Finset.subset_insert a S)
          rw [hproper] at hsub
          exact Finset.eq_univ_of_forall (fun x => hsub (mem_univ x))
        · left
          have hlt := residues_grow m ha hu hproper
          rw [Finset.card_insert_of_notMem ha]
          omega
      · right
        have hsub := residues_mono m (Finset.subset_insert a S)
        rw [hfull] at hsub
        exact Finset.eq_univ_of_forall (fun x => hsub (mem_univ x))

/-- Any m-1 residue generators have subset sums in all classes modulo m. -/
theorem cover_residues (m : ℕ) [NeZero m] (S : Finset ℕ)
    (hunit : ∀ a ∈ S, IsUnit (a : ZMod m)) (hcard : m ≤ S.card + 1) :
    residues m S = univ := by
  rcases card_or_full m S hunit with h | h
  · apply Finset.eq_univ_of_card
    have hh : (residues m S).card ≤ m := by
      simpa using (Finset.card_le_univ (residues m S))
    simpa using (le_antisymm hh (hcard.trans h))
  · exact h

/-- Choosing one endpoint from each of a family of disjoint equal-gap pairs
    yields a progression of subset sums. -/
theorem pair_choice_sums (I : Finset ℕ) (l r : ℕ → ℕ) (d : ℕ)
    (hl : Set.InjOn l I) (hr : Set.InjOn r I)
    (hcross : Disjoint (I.image l) (I.image r))
    (hgap : ∀ i ∈ I, r i = l i + d)
    (j : ℕ) (hj : j ≤ I.card) :
    ∃ Q ⊆ I.image l ∪ I.image r,
      Q.sum id = I.sum l + j * d := by
  classical
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hj
  let U := (I \ J).image l
  let V := J.image r
  have hdis : Disjoint U V := by
    apply hcross.mono
    · exact Finset.image_subset_image (Finset.sdiff_subset)
    · exact Finset.image_subset_image hJI
  refine ⟨U ∪ V, Finset.union_subset ?_ ?_, ?_⟩
  · exact (Finset.image_subset_image (Finset.sdiff_subset)).trans Finset.subset_union_left
  · exact (Finset.image_subset_image hJI).trans Finset.subset_union_right
  rw [Finset.sum_union hdis]
  have hu : U.sum id = (I \ J).sum l := by
    dsimp [U]
    rw [Finset.sum_image]
    · rfl
    · exact hl.mono Finset.sdiff_subset
  have hv : V.sum id = J.sum r := by
    dsimp [V]
    rw [Finset.sum_image]
    · rfl
    · exact hr.mono hJI
  rw [hu, hv]
  have hR : J.sum r = J.sum l + j * d := by
    calc
      J.sum r = J.sum (fun i => l i + d) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hgap i (hJI hi)
      _ = J.sum l + j * d := by simp [Finset.sum_add_distrib, hJ]
  rw [hR]
  have hsplit : (I \ J).sum l + J.sum l = I.sum l := by
    simpa [add_comm] using (Finset.sum_sdiff hJI : (I \ J).sum l + J.sum l = I.sum l)
  omega

/-- A finite set covers all integers in the indicated interval by subset sums. -/
def Covers (A : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n ≤ hi → ∃ T ⊆ A, T.sum id = n

/-- A family of equal-gap pairs plus residue representatives creates a full
    interval of subset sums. -/
theorem pair_residue_window (I S : Finset ℕ) (l r : ℕ → ℕ)
    (d B : ℕ) (hd : 0 < d)
    (hl : Set.InjOn l I) (hr : Set.InjOn r I)
    (hcross : Disjoint (I.image l) (I.image r))
    (hgap : ∀ i ∈ I, r i = l i + d)
    (hdis : Disjoint S (I.image l ∪ I.image r))
    (hunit : ∀ a ∈ S, IsUnit (a : ZMod d))
    (hcard : d ≤ S.card + 1) (hsum : S.sum id ≤ d * B) :
    Covers (S ∪ (I.image l ∪ I.image r))
      (I.sum l + d * B) (I.sum l + d * I.card) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  intro n hnlo hnhi
  let t := n - I.sum l
  have htlo : d * B ≤ t := by dsimp [t]; omega
  have hthi : t ≤ d * I.card := by dsimp [t]; omega
  have hrep : (t : ZMod d) ∈ residues d S := by
    rw [cover_residues d S hunit hcard]
    exact mem_univ _
  obtain ⟨T, hTS, hT⟩ := (mem_residues_iff d S (t : ZMod d)).mp hrep
  let z := T.sum id
  have hz : z ≤ d * B := by
    exact (Finset.sum_le_sum_of_subset hTS).trans hsum
  have hzt : z ≤ t := hz.trans htlo
  have hmod : z ≡ t [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff z t d).mp
    simpa only [z, Nat.cast_sum, id_eq] using hT
  have hdvd : d ∣ t - z := (Nat.modEq_iff_dvd' hzt).mp hmod
  obtain ⟨j, hj⟩ := hdvd
  have hjb : j ≤ I.card := by
    have hjd : d * j ≤ d * I.card := by
      have : d * j = t - z := by simpa [Nat.mul_comm] using hj.symm
      omega
    exact (Nat.mul_le_mul_left_iff hd).mp hjd
  obtain ⟨Q, hQ, hQsum⟩ := pair_choice_sums I l r d hl hr hcross hgap j hjb
  have hQT : Disjoint T Q := (hdis.mono hTS hQ)
  refine ⟨T ∪ Q, Finset.union_subset (hTS.trans Finset.subset_union_left)
    (hQ.trans Finset.subset_union_right), ?_⟩
  rw [Finset.sum_union hQT, hQsum]
  have hjd : t - z = j * d := by simpa [Nat.mul_comm] using hj
  have hEq : t = z + j * d := by omega
  have hnEq : n = I.sum l + t := by dsimp [t]; omega
  change T.sum id + (I.sum l + j * d) = n
  dsimp [z] at hEq
  omega

/-- Adding one previously unused element no larger than the window's width
    extends the right endpoint by that element. -/
theorem covers_add_one (A : Finset ℕ) (a b p : ℕ)
    (hp : p ∉ A) (hab : a ≤ b + 1) (hwidth : a + p ≤ b + 1)
    (hcover : Covers A a b) : Covers (insert p A) a (b + p) := by
  intro n hnlo hnhi
  by_cases hnb : n ≤ b
  · obtain ⟨T, hTA, hT⟩ := hcover n hnlo hnb
    exact ⟨T, hTA.trans (Finset.subset_insert p A), hT⟩
  · have hsmall : a ≤ n - p := by omega
    have hbig : n - p ≤ b := by omega
    obtain ⟨T, hTA, hT⟩ := hcover (n - p) hsmall hbig
    have hnot : p ∉ T := fun h => hp (hTA h)
    refine ⟨insert p T, Finset.insert_subset_insert _ hTA, ?_⟩
    rw [Finset.sum_insert hnot, hT]
    simp only [id_eq]
    omega

/-- Adding a disjoint set of elements, each at most the original width,
    extends the right endpoint by their total sum. -/
theorem covers_add_finset (A C : Finset ℕ) (a b : ℕ)
    (hdis : Disjoint A C) (hab : a ≤ b + 1)
    (hwidth : ∀ p ∈ C, a + p ≤ b + 1)
    (hcover : Covers A a b) : Covers (A ∪ C) a (b + C.sum id) := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa using hcover
  | @insert p C hp ih =>
    have hdisC : Disjoint A C := hdis.mono_right (Finset.subset_insert p C)
    have hwidthC : ∀ q ∈ C, a + q ≤ b + 1 := fun q hq => hwidth q (mem_insert_of_mem hq)
    have hc := ih hdisC hwidthC
    have hpA : p ∉ A := by
      intro hh
      have := (Finset.disjoint_left.mp hdis) hh (mem_insert_self p C)
      contradiction
    have hpAC : p ∉ A ∪ C := by simp [hpA, hp]
    have hwidthp : a + p ≤ b + 1 + C.sum id := by
      have h := hwidth p (mem_insert_self p C)
      omega
    have hab' : a ≤ b + C.sum id + 1 := by omega
    have hx := covers_add_one (A ∪ C) a (b + C.sum id) p hpAC hab' (by omega) hc
    simpa [Finset.union_insert, Finset.sum_insert hp, add_assoc, add_comm, add_left_comm] using hx

/-- A sufficiently wide finite prime window extends to the whole tail by
    Bertrand's postulate. -/
theorem prime_tail_from_window (lo cap a b : ℕ) (A : Finset ℕ)
    (hcap : cap ≠ 0) (hlo : lo ≤ cap) (hab : a ≤ b)
    (hlen : a + 2 * cap ≤ b + 1)
    (hA : ∀ p ∈ A, p.Prime ∧ lo ≤ p ∧ p ≤ cap)
    (hcover : Covers A a b) :
    ∀ n, a ≤ n → ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ lo ≤ p) ∧ n = s + ∑ p ∈ P, p := by
  have hwindow : ∀ n, a ≤ n → n ≤ b → Product138Checked.BoundedPrimeSum lo cap n := by
    intro n hna hnb
    obtain ⟨T, hTA, hT⟩ := hcover n hna hnb
    refine ⟨0, by omega, T, ?_, ?_⟩
    · exact fun p hp => hA p (hTA hp)
    · simpa only [zero_add, id_eq] using hT.symm
  intro n hn
  obtain ⟨newcap, hrep⟩ := Product138Checked.prime_sum_window_extend lo a b cap
    hcap hlo hab hlen hwindow n hn
  obtain ⟨s, hs, P, hP, heq⟩ := hrep
  exact ⟨s, hs, P, fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩, heq⟩

#print axioms cover_residues
#print axioms pair_choice_sums
#print axioms pair_residue_window
#print axioms covers_add_finset
#print axioms prime_tail_from_window
end TailResidues
