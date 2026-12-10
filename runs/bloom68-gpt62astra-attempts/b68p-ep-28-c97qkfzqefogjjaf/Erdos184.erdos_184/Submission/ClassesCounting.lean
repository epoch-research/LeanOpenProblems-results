import Submission.Basic

/-! # A dependent-random-choice step, by finite double counting

The sample space is the finset of all ordered 12-tuples, with replacement.
`tuple_membership_lower` and `tuple_bad_pairs_upper` bound the two *totals*
(i.e. means multiplied by `n^12`). Bad pairs are counted as ordered pairs;
deleting all their first projections costs at most the number of pairs.
There is no `Fintype` assumption on the ambient vertex type.
-/

namespace EG.Classes

variable {V I : Type*}

/-- All ordered `k`-tuples drawn from `U`, with replacement. -/
def tuples (k : ℕ) (U : Finset V) : Finset (Fin k → V) :=
  Fintype.piFinset (fun _ => U)

@[simp] theorem card_tuples (k : ℕ) (U : Finset V) : (tuples k U).card = U.card ^ k :=
  Fintype.card_piFinset_const _ _

variable [DecidableEq V]

/-- Indices whose region contains every coordinate of `t`. -/
def sample {k : ℕ} (S : Finset I) (N : I → Finset V) (t : Fin k → V) : Finset I :=
  S.filter fun x => t ∈ tuples k (N x)

/-- Exact tuple-incidence count, also applicable with pairs as indices. -/
theorem sum_card_sample (k : ℕ) (U : Finset V) (S : Finset I) (N : I → Finset V)
    (hN : ∀ x ∈ S, N x ⊆ U) :
    ∑ t ∈ tuples k U, (sample S N t).card = ∑ x ∈ S, (N x).card ^ k := by
  let r := fun (t : Fin k → V) (x : I) => t ∈ tuples k (N x)
  have eqn := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := tuples k U) (t := S)
  change (∑ t ∈ tuples k U, (Finset.bipartiteAbove r S t).card) = _
  rw [eqn]
  apply Finset.sum_congr rfl
  intro x hx
  have hsub : tuples k (N x) ⊆ tuples k U :=
    fun _ ht => Fintype.mem_piFinset.mpr fun j => hN x hx (Fintype.mem_piFinset.mp ht j)
  have eqs : Finset.bipartiteBelow r (tuples k U) x = tuples k (N x) := by
    ext t
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun ht => hsub ht))
  rw [eqs, card_tuples]

/-- In a supported simple graph, the incident edges and the neighbors are in bijection. -/
private theorem card_nb {U : Finset V} {E : ES V} (hG : Good U E) (v : V) :
    (nb U E v).card = deg E v := by
  refine Finset.card_bij (fun x _ => s(v,x)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, Sym2.mem_mk_left _ _⟩
  · intro x _ y _ heq
    rcases Sym2.eq_iff.mp heq with h | h <;> grind
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨x, Finset.mem_filter.mpr ⟨(hG _ _ he).2.2, he⟩, rfl⟩

/-- The set on which codegrees are measured. -/
abbrev commonNb (U : Finset V) (E : ES V) (x y : V) : Finset V := nb U E x ∩ nb U E y

/-- Distinct members of `C` have at least `d` common neighbors in `U`. -/
def CodegreeClass (U : Finset V) (E : ES V) (d : ℝ) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ ((commonNb U E x y).card : ℝ)

/-- Ordered bad pairs in a remainder; diagonal pairs are never bad. -/
noncomputable def badPairs (U : Finset V) (E : ES V) (S : Finset V) (d : ℝ) : Finset (V × V) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ((commonNb U E p.1 p.2).card : ℝ) < d

variable {n : ℕ} {U S : Finset V} {E : ES V}

/-- The mean size of the sample is at least `|S| n^(-.012)`, in unnormalized form. -/
theorem tuple_membership_lower (hn : 0 < n) (hG : Good U E)
    (hd : ∀ x ∈ S, (n : ℝ) ^ (0.999 : ℝ) ≤ deg E x) :
    (n : ℝ) ^ (12 : ℕ) * (S.card * (n : ℝ) ^ (-0.012 : ℝ)) ≤
      ∑ t ∈ tuples 12 U, ((sample S (nb U E) t).card : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) ^ (12 : ℕ) * (n : ℝ) ^ (-0.012 : ℝ) = ((n : ℝ) ^ (0.999 : ℝ)) ^ (12 : ℕ) := by
    rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_natCast (n : ℝ) 12, ← Real.rpow_add hn']
    norm_num
  have eqn : ∑ t ∈ tuples 12 U, ((sample S (nb U E) t).card : ℝ) =
      ∑ x ∈ S, ((nb U E x).card : ℝ) ^ (12 : ℕ) := by
    exact_mod_cast sum_card_sample 12 U S (nb U E) (fun _ _ => Finset.filter_subset ..)
  rw [eqn, mul_left_comm, he]
  apply (show (S.card : ℝ) * _ = S.card • (((n : ℝ) ^ (0.999 : ℝ)) ^ (12 : ℕ)) by rw [nsmul_eq_mul]).le.trans
  apply Finset.card_nsmul_le_sum
  intro x hx
  rw [card_nb hG]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (hd x hx) _

/-- The mean number of surviving ordered bad pairs is at most `|S| n^(-.2)`. -/
theorem tuple_bad_pairs_upper (hn : 0 < n) (hc : U.card = n) (hs : S ⊆ U) :
    (∑ t ∈ tuples 12 U, ((sample (badPairs U E S ((n : ℝ) ^ (0.90 : ℝ)))
      (fun p => commonNb U E p.1 p.2) t).card : ℝ)) ≤
      (n : ℝ) ^ (12 : ℕ) * (S.card * (n : ℝ) ^ (-0.2 : ℝ)) := by
  let B := badPairs U E S ((n : ℝ) ^ (0.90 : ℝ))
  let N := fun (p : V × V) => commonNb U E p.1 p.2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have eqn : ∑ t ∈ tuples 12 U, ((sample B N t).card : ℝ) = ∑ p ∈ B, ((N p).card : ℝ) ^ (12 : ℕ) := by
    exact_mod_cast sum_card_sample 12 U B N (fun _ _ => Finset.inter_subset_left.trans (Finset.filter_subset ..))
  have hb : B.card ≤ S.card * n := calc
    _ ≤ (S ×ˢ S).card := Finset.card_filter_le ..
    _ = S.card * S.card := Finset.card_product ..
    _ ≤ _ := Nat.mul_le_mul_left _ (hc ▸ Finset.card_le_card hs)
  have he : (n : ℝ) * ((n : ℝ) ^ (0.90 : ℝ)) ^ (12 : ℕ) = (n : ℝ) ^ (12 : ℕ) * (n : ℝ) ^ (-0.2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_natCast (n : ℝ) 12, ← Real.rpow_add hn']
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    norm_num
  calc
    _ = _ := eqn
    _ ≤ B.card • (((n : ℝ) ^ (0.90 : ℝ)) ^ (12 : ℕ)) := by
      apply Finset.sum_le_card_nsmul
      intro p hp
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Finset.mem_filter.mp hp).2.2.le _
    _ ≤ (S.card * (n : ℝ)) * (((n : ℝ) ^ (0.90 : ℝ)) ^ (12 : ℕ)) := by
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast hb
    _ = _ := by rw [mul_assoc, he]; ring

/-- One DRC class in a nonempty remainder, with only a scalar largeness condition on `n`. -/
theorem exists_codegree_class_of_bound (hn : 0 < n) (hc : U.card = n) (hs : S ⊆ U)
    (hne : S.Nonempty) (hG : Good U E) (hd : ∀ x ∈ S, (n : ℝ) ^ (0.999 : ℝ) ≤ deg E x)
    (hgap : 2 * (n : ℝ) ^ (-0.2 : ℝ) ≤ (n : ℝ) ^ (-0.012 : ℝ)) :
    ∃ C ⊆ S, C.Nonempty ∧ CodegreeClass U E ((n : ℝ) ^ (0.90 : ℝ)) C ∧
      S.card * ((n : ℝ) ^ (-0.012 : ℝ) / 2) ≤ C.card := by
  classical
  let T := tuples 12 U
  let A := sample S (nb U E) (k := 12)
  let B := badPairs U E S ((n : ℝ) ^ (0.90 : ℝ))
  let D := sample B (fun p => commonNb U E p.1 p.2) (k := 12)
  let m := S.card * ((n : ℝ) ^ (-0.012 : ℝ) / 2)
  have hT : T.card = n^12 := by simp [T, hc]
  have hTne : T.Nonempty := Finset.card_pos.mp (hT ▸ pow_pos hn _)
  have hmean : ∑ _t ∈ T, m ≤ ∑ t ∈ T, (((A t).card : ℝ) - (D t).card) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT, Nat.cast_pow]
    have ha := tuple_membership_lower hn hG hd
    have hb := tuple_bad_pairs_upper (E := E) hn hc hs
    change _ ≤ ∑ t ∈ T, ((A t).card : ℝ) at ha
    change (∑ t ∈ T, ((D t).card : ℝ)) ≤ _ at hb
    dsimp only [m]
    have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg S.card))
      (pow_nonneg (Nat.cast_nonneg n (α := ℝ)) 12)
    linarith only [ha, hb, hg]
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le hTne hmean
  let C := A t \ (D t).image Prod.fst
  have hcost : (A t).card ≤ C.card + (D t).card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hm : m ≤ (C.card : ℝ) := by
    have hh : ((A t).card : ℝ) ≤ C.card + (D t).card := by exact_mod_cast hcost
    linarith only [ht, hh]
  have hmpos : 0 < m := by
    have hpos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp only [m]; positivity
  refine ⟨C, Finset.sdiff_subset.trans (Finset.filter_subset ..),
    Finset.card_pos.mp (by exact_mod_cast hmpos.trans_le hm), ?_, hm⟩
  intro x hx y hy hxy
  by_contra! hbad
  obtain ⟨hxA, hnot⟩ := Finset.mem_sdiff.mp hx
  have hyA := (Finset.mem_sdiff.mp hy).1
  obtain ⟨hxs, hxt⟩ := Finset.mem_filter.mp hxA
  obtain ⟨hys, hyt⟩ := Finset.mem_filter.mp hyA
  apply hnot
  apply Finset.mem_image.mpr
  refine ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hxs,hys⟩, hxy, hbad⟩, ?_⟩, rfl⟩
  exact Fintype.mem_piFinset.mpr fun j => Finset.mem_inter.mpr
    ⟨Fintype.mem_piFinset.mp hxt j, Fintype.mem_piFinset.mp hyt j⟩

end EG.Classes
