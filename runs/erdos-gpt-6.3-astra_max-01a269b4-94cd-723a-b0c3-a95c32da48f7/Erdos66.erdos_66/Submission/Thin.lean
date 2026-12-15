import Submission.MomentBase
import Submission.PairCounts

/-! # Multiplicity of keyed pairs after splitting the common digits -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {q : Params} {a b k : ℕ} {τ u : Table} {n x y : ℤ}

/-- The right low coordinate and common digits fill out the left period. -/
private lemma same_to_top (h : B.Window q a b) (hl : B.low b x = B.low b y)
    (hs : B.Same (B.common a b) x y) : B.Same (range (B.hi a)) x y := by
  rw [range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le _) h.overlap,
    Nat.Ico_zero_eq_range, Same, forall_mem_union]
  exact ⟨(B.low_eq b x y).mp hl, hs⟩

/-- When the sections agree, a change in the left high coordinate corresponds
exactly to a change by `P a` times as much in the summand. -/
private lemma high_mod_iff (b : ℕ) (n : ℤ) (hd : B.Same (range (B.hi a)) x y) :
    B.high a (n-x) ≡ B.high a (n-y) [ZMOD B.P b] ↔
      x ≡ y [ZMOD (B.P a : ℤ) * B.P b] := by
  have he := congrArg₂ (· - ·) (B.coord a (n-x)) (B.coord a (n-y))
  rw [sub_sub_sub_cancel_left, B.sect_same a (hd.sub_right n), add_sub_add_left_eq_sub,
    ← mul_sub] at he
  rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.modEq_iff_dvd, he,
    mul_dvd_mul_iff_left (Int.natCast_pos.mpr (B.P_pos a)).ne']

/-- With both boundary coordinates specified, the common digits distinguish
all candidate representatives. -/
theorem candidate_inj {B : Book} {q : Params} {a b : ℕ} (h : B.Window q a b)
    {τ : Table} {n r : ℤ} {l : ℕ} {x y : ℤ} (hx : x ∈ B.candidates τ a b n r l)
    (hy : y ∈ B.candidates τ a b n r l) (hs : B.Same (B.common a b) x y) : x = y := by
  classical
  obtain ⟨ix, lx, hx, _⟩ := mem_filter.mp hx
  obtain ⟨iy, ly, hy, _⟩ := mem_filter.mp hy
  have hd := same_to_top h (lx.trans ly.symm) hs
  have hm := ((high_mod_iff b n hd).mp (hx.trans hy.symm)).eq
  obtain ⟨hx₀, hx₁⟩ := mem_Ico.mp ix
  obtain ⟨hy₀, hy₁⟩ := mem_Ico.mp iy
  rwa [Int.emod_eq_of_lt hx₀ hx₁, Int.emod_eq_of_lt hy₀ hy₁] at hm

private lemma eligible_of_same (hs : B.Same (range (B.hi a)) x y)
    (hy : B.eligible τ a y) : B.eligible τ a x := by
  have hd : B.Same (B.active a) x y :=
    hs.mono fun _ hi ↦ mem_range.mpr (mem_Ico.mp hi).2
  intro i hi
  rw [passes, (hd.mono (B.inputs_sub a i)).digit τ (hd i hi)]
  exact hy i hi

/-- Reduce the right summand to one period without changing either eligibility
condition or any of the common right hashes. -/
private lemma reduced_pair (h : B.Window q a b) {i j : Key} (hp : B.pair τ a b n x)
    (hi : B.key τ u a x = i) (hj : B.key τ u b (n-x) = j) :
    let y := (n-x) % ((B.P a : ℤ) * B.P b)
    y ∈ B.survivors τ b (B.candidates τ a b n (i.high % B.P b) j.low) ∧
      ∀ d ∈ B.common a b, u (B.urn b d y) % B.hashes b = (j.tags d).2 := by
  classical
  subst i j
  intro y
  have hm : y ≡ n-x [ZMOD (B.P a : ℤ) * B.P b] := Int.mod_modEq _ _
  have ha : B.Same (range (B.hi a)) y (n-x) := (B.same_iff _ _ _).mpr (hm.of_mul_right _)
  have hb : B.Same (range (B.hi b)) y (n-x) := (B.same_iff _ _ _).mpr (hm.of_mul_left _)
  have hx : B.Same (range (B.hi a)) (n-y) x := by
    simpa only [sub_sub_cancel] using ha.sub_right n
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_, ?_, eligible_of_same hx hp.1⟩,
    eligible_of_same hb hp.2⟩, ?_⟩
  · have hP := mul_pos (Int.natCast_pos.mpr (B.P_pos a)) (Int.natCast_pos.mpr (B.P_pos b))
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  · exact (B.low_eq _ _ _).mpr (hb.mono (range_mono (h.overlap.trans h.upper)))
  · simpa only [key, sub_sub_cancel] using ((high_mod_iff b n ha).mpr hm).eq
  · intro d hd
    have hd' : d ∈ B.active b := Ico_subset_Ico_right h.upper hd
    simp only [key, tags, if_pos hd', tag, urn, hb d (mem_range.mpr (mem_Ico.mp hd').2)]

/-- For fixed right hashes, `Split` bounds the whole set of choices at each
common digit, independently of the preceding digits. -/
private lemma split_card (h : B.Window q a b) (hs : B.Split τ u q b k)
    (hc : q.Close a b) (hab : a < b) (hn : n ∈ targets b)
    {r : ℤ} (hr : r ∈ Ico (0:ℤ) (B.P b : ℤ)) {j : Key} (hl : j.low ∈ range (B.C b))
    (t : Finset ℤ) (ht : ∀ y ∈ t, y ∈ B.survivors τ b (B.candidates τ a b n r j.low) ∧
      ∀ d ∈ B.common a b, u (B.urn b d y) % B.hashes b = (j.tags d).2) :
    t.card ≤ k ^ #(B.common a b) := by
  classical
  have hsub : t ⊆ B.survivors τ b (B.candidates τ a b n r j.low) := fun y hy ↦ (ht y hy).1
  have hbr : B.Branch (B.common a b) (· ∈ t) (fun _ ↦ k) := by
    intro d hd _
    have hcard := hs a (mem_neighborhood.mpr hc) hab n hn r hr j.low hl d hd t hsub
      fun x hx y hy ↦ ((ht x hx).2 d hd).trans ((ht y hy).2 d hd).symm
    refine ⟨_, hcard, ?_⟩
    intro y hy _
    simp
    exact ⟨y, hy, rfl⟩
  rw [← prod_const]
  exact branch_card hbr t (fun _ hy ↦ hy) fun _ hx _ hy ↦
    candidate_inj h (mem_filter.mp (hsub hx)).1 (mem_filter.mp (hsub hy)).1

/-- The diagonal uses deterministic multiplicity. For distinct blocks, reduce
into the candidates for the given keys and count the common digit tuples. -/
theorem thin_of_split {B : Book} {q : Params} {b k : ℕ} {τ u : Table}
    (hv : B.Valid q b) (hs : B.Split τ u q b k) : B.Thin τ u q b ((k+2)^q.L) := by
  intro a ha n hn s i j ht
  have h := hv a ha
  rcases ha.1.eq_or_lt with he | hab
  · subst a
    have hal : B.Aligned b b := ⟨h.lower, h.upper, h.overlap, Nat.le_succ _, Nat.le_succ _⟩
    exact ((pair_counts h).mult hal τ u n s i j ht).trans
      (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hP := Int.natCast_pos.mpr (B.P_pos b)
  have hr : i.high % B.P b ∈ Ico (0:ℤ) (B.P b : ℤ) :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have hl : j.low ∈ range (B.C b) := by
    rw [← (ht x₀ hx₀).2.2]
    have hC := Int.natCast_pos.mpr (B.C_pos b)
    exact mem_range.mpr ((Int.toNat_lt (Int.emod_nonneg _ hC.ne')).mpr (Int.emod_lt_of_pos _ hC))
  let f := fun x : ℤ ↦ (n-x) % ((B.P a : ℤ) * B.P b)
  -- The actual (not just reduced) left high coordinate is fixed by the key.
  have hinj : Set.InjOn f s := by
    intro x hx y hy he
    have hm : n-x ≡ n-y [ZMOD (B.P a : ℤ) * B.P b] := he
    have hd : B.Same (range (B.hi a)) (n-x) (n-y) := (B.same_iff _ _ _).mpr (hm.of_mul_right _)
    refine B.high_inj a ?_ (congrArg Key.high ((ht x hx).2.1.trans (ht y hy).2.1.symm))
    simpa only [sub_sub_cancel] using hd.sub_right n
  calc
    s.card = #(s.image f) := (card_image_of_injOn hinj).symm
    _ ≤ k ^ #(B.common a b) := by
      refine split_card h hs ha hab hn hr hl _ ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hp, hi, hj⟩ := ht x hx
      exact reduced_pair h hp hi hj
    _ ≤ (k+2) ^ #(B.common a b) := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    _ ≤ (k+2) ^ q.L := Nat.pow_le_pow_right (Nat.succ_pos _) (h.len h.common_sub)

end
end Erdos66.Book
