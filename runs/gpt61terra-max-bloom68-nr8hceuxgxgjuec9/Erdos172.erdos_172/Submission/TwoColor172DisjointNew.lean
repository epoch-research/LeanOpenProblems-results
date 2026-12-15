import Submission.TwoColor172OrderedNew

/-!
# Almost-closed IP sets contain arbitrary disjoint products of sums

This module strengthens the positive branch of the finite-family ordered
products-of-sums dichotomy.  If a row-almost multiplicatively closed set
contains an infinite additive finite-sums set, a fast thinning makes *all*
products of sums over pairwise disjoint nonempty blocks lie in the set; the
blocks may interleave.  The avoidance branch remains ordered.

This is conditional and does not solve the unrestricted Erdős 172 problem.
No specification theorem is imported or assumed.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace TwoColor172DisjointNew

open Filter TwoColor172New TwoColor172OrderedNew
open scoped BigOperators
attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- A finite nonempty family of nonempty pairwise disjoint index blocks. -/
def DisjointBlocks (H : Finset (Finset ℕ)) : Prop :=
  H.Nonempty ∧ (∀ F ∈ H, F.Nonempty) ∧
    ∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G

/-- The product of the block sums, with no order restriction on the blocks. -/
def DisjointValue (a : ℕ → ℕ) (H : Finset (Finset ℕ)) : ℕ :=
  ∏ F ∈ H, ∑ i ∈ F, a i

/-- For positive members of an almost-closed set, choose a valid row bound. -/
private noncomputable def rowBound (C : Set ℕ) (hC : AlmostMulClosed C) (x : ℕ) : ℕ := by
  classical
  exact if h : x ∈ C ∧ 0 < x then (hC x h.1 h.2).choose else 0

private theorem rowBound_spec (C : Set ℕ) (hC : AlmostMulClosed C)
    (x : ℕ) (hx : x ∈ C) (hxpos : 0 < x) :
    ∀ y ∈ C, rowBound C hC x < y → x*y ∈ C := by
  classical
  have h : x ∈ C ∧ 0 < x := ⟨hx, hxpos⟩
  simp only [rowBound, dif_pos h]
  exact (hC x hx hxpos).choose_spec

/-- A finite overestimate of all products of block sums from a finite set. -/
private def oldValues (A : Finset ℕ) : Finset ℕ :=
  (A.powerset.powerset).image (fun H => ∏ F ∈ H, ∑ x ∈ F, x)

private noncomputable def rowMax (C : Set ℕ) (hC : AlmostMulClosed C)
    (A : Finset ℕ) : ℕ := (oldValues A).sup (rowBound C hC)

/-- Every disjoint product of nonempty sums from the finite set lies in `C`. -/
private def Good (C : Set ℕ) (A : Finset ℕ) : Prop :=
  ∀ H : Finset (Finset ℕ), H.Nonempty →
    (∀ F ∈ H, F.Nonempty ∧ F ⊆ A) →
    (∀ F ∈ H, ∀ G ∈ H, F ≠ G → Disjoint F G) →
    (∏ F ∈ H, ∑ x ∈ F, x) ∈ C

/-- A fast new term preserves all disjoint products of sums.  The new term
occurs in at most one block.  The product of all other blocks is old; if it
is nonempty, row-almost closure applies to that old product. -/
private theorem good_extend (C X : Set ℕ) (hC : AlmostMulClosed C)
    (hpos : ∀ x ∈ X, 0 < x)
    (hsums : ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ X) → F.Nonempty →
      (∑ x ∈ F, x) ∈ C)
    (A : Finset ℕ) (hAX : ∀ x ∈ A, x ∈ X) (hA : Good C A)
    (t : ℕ) (htX : t ∈ X) (ht : rowMax C hC A < t) : Good C (insert t A) := by
  classical
  intro H hH hblocks hdis
  have hsum (F : Finset ℕ) (hF : F ∈ H) : (∑ x ∈ F, x) ∈ C := by
    apply hsums F ?_ (hblocks F hF).1
    intro x hx
    have hx' := (hblocks F hF).2 hx
    rcases Finset.mem_insert.mp hx' with rfl | hxA
    · exact htX
    · exact hAX x hxA
  by_cases hex : ∃ F ∈ H, t ∈ F
  · obtain ⟨F, hF, htF⟩ := hex
    let U := H.erase F
    have hUblocks : ∀ G ∈ U, G.Nonempty ∧ G ⊆ A := by
      intro G hG
      have hGH : G ∈ H := (Finset.mem_erase.mp hG).2
      have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
      have htG : t ∉ G := by
        intro htG
        exact (Finset.disjoint_left.mp (hdis F hF G hGH hGF.symm) htF) htG
      exact ⟨(hblocks G hGH).1,
        (Finset.subset_insert_iff_of_notMem htG).mp (hblocks G hGH).2⟩
    have hUdis : ∀ G ∈ U, ∀ K ∈ U, G ≠ K → Disjoint G K := by
      intro G hG K hK hne
      exact hdis G (Finset.erase_subset _ _ hG) K (Finset.erase_subset _ _ hK) hne
    let P : ℕ := ∏ G ∈ U, ∑ x ∈ G, x
    have hfactor : (∏ G ∈ H, ∑ x ∈ G, x) = P * (∑ x ∈ F, x) := by
      simpa [P, U] using (Finset.prod_erase_mul H (fun G : Finset ℕ => ∑ x ∈ G, x) hF).symm
    rw [hfactor]
    by_cases hU : U.Nonempty
    · have hPC : P ∈ C := hA U hU hUblocks hUdis
      have hPpos : 0 < P := by
        dsimp [P]
        apply Finset.prod_pos
        intro G hG
        apply Finset.sum_pos ?_ (hUblocks G hG).1
        intro x hx
        exact hpos x (hAX x ((hUblocks G hG).2 hx))
      have hUsub : U ⊆ A.powerset := by
        intro G hG
        exact Finset.mem_powerset.mpr (hUblocks G hG).2
      have hPmem : P ∈ oldValues A := by
        apply Finset.mem_image.mpr
        exact ⟨U, Finset.mem_powerset.mpr hUsub, rfl⟩
      have hle : rowBound C hC P ≤ rowMax C hC A := Finset.le_sup hPmem
      have htSum : t ≤ ∑ x ∈ F, x :=
        Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) htF
      have hlarge : rowBound C hC P < ∑ x ∈ F, x := by omega
      exact rowBound_spec C hC P hPC hPpos _ (hsum F hF) hlarge
    · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      have hPone : P = 1 := by simp [P, hUempty]
      simpa [hPone] using hsum F hF
  · apply hA H hH ?_ hdis
    intro F hF
    have htF : t ∉ F := by
      intro htF
      exact hex ⟨F, hF, htF⟩
    exact ⟨(hblocks F hF).1,
      (Finset.subset_insert_iff_of_notMem htF).mp (hblocks F hF).2⟩

private structure Context where
  C : Set ℕ
  X : Set ℕ
  almost : AlmostMulClosed C
  infinite : X.Infinite
  positive : ∀ x ∈ X, 0 < x
  sums : ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ X) → F.Nonempty → (∑ x ∈ F, x) ∈ C
  bound : ℕ

private structure State (K : Context) where
  elems : Finset ℕ
  inX : ∀ x ∈ elems, x ∈ K.X
  good : Good K.C elems

private noncomputable def next (K : Context) (s : State K) : ℕ :=
  (K.infinite.exists_gt (max K.bound (max (s.elems.sup id) (rowMax K.C K.almost s.elems)))).choose

private theorem next_spec (K : Context) (s : State K) :
    next K s ∈ K.X ∧
      max K.bound (max (s.elems.sup id) (rowMax K.C K.almost s.elems)) < next K s :=
  (K.infinite.exists_gt (max K.bound (max (s.elems.sup id) (rowMax K.C K.almost s.elems)))).choose_spec

private noncomputable def initial (K : Context) : State K where
  elems := ∅
  inX := by simp
  good := by
    intro H hH hblocks _
    obtain ⟨F, hF⟩ := hH
    have hFempty : F = ∅ := Finset.subset_empty.mp (hblocks F hF).2
    exact ((hblocks F hF).1.ne_empty hFempty).elim

private noncomputable def step (K : Context) (s : State K) : State K where
  elems := insert (next K s) s.elems
  inX := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (next_spec K s).1
    · exact s.inX x hx
  good := good_extend K.C K.X K.almost K.positive K.sums s.elems s.inX s.good
    (next K s) (next_spec K s).1 (by have h := (next_spec K s).2; omega)

private noncomputable def states (K : Context) : ℕ → State K
  | 0 => initial K
  | n+1 => step K (states K n)

private noncomputable def chosen (K : Context) (n : ℕ) : ℕ :=
  next K (states K n)

private theorem states_mono (K : Context) : Monotone (fun n => (states K n).elems) := by
  apply monotone_nat_of_le_succ
  intro n
  change (states K n).elems ⊆ insert (chosen K n) (states K n).elems
  exact Finset.subset_insert _ _

private theorem chosen_mem_state (K : Context) {i j : ℕ} (hij : i < j) :
    chosen K i ∈ (states K j).elems := by
  have hnext : chosen K i ∈ (states K (i+1)).elems := by
    change chosen K i ∈ insert (chosen K i) (states K i).elems
    exact Finset.mem_insert_self _ _
  exact (states_mono K (by omega : i+1 ≤ j)) hnext

private theorem chosen_strictMono (K : Context) : StrictMono (chosen K) := by
  intro i j hij
  have hi := chosen_mem_state K hij
  have hle : chosen K i ≤ (states K j).elems.sup id := Finset.le_sup (f := id) hi
  have hgt := (next_spec K (states K j)).2
  change max K.bound (max ((states K j).elems.sup id)
    (rowMax K.C K.almost (states K j).elems)) < chosen K j at hgt
  omega

/-- Fast thinning of any infinite positive finite-sums reservoir.  The new
sequence stays in the reservoir and can be chosen above any fixed bound. -/
theorem reservoir_thinning (C X : Set ℕ) (hC : AlmostMulClosed C)
    (hX : X.Infinite) (hpos : ∀ x ∈ X, 0 < x)
    (hsums : ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ X) → F.Nonempty →
      (∑ x ∈ F, x) ∈ C) (B : ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ a i ∈ X) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue a H ∈ C := by
  classical
  let K : Context := ⟨C, X, hC, hX, hpos, hsums, B⟩
  let a := chosen K
  have ha : StrictMono a := chosen_strictMono K
  refine ⟨a, ha, ?_, ?_⟩
  · intro i
    have h := next_spec K (states K i)
    change a i ∈ X ∧ max B (max ((states K i).elems.sup id)
      (rowMax C hC (states K i).elems)) < a i at h
    exact ⟨by omega, h.1⟩
  · intro H hH
    let U : Finset ℕ := H.biUnion id
    let N : ℕ := U.sup id + 1
    let T : Finset (Finset ℕ) := H.image (fun F => F.image a)
    have hmapinj : Function.Injective (fun F : Finset ℕ => F.image a) :=
      Finset.image_injective ha.injective
    have hTne : T.Nonempty := Finset.image_nonempty.mpr hH.1
    have hTblocks : ∀ G ∈ T, G.Nonempty ∧ G ⊆ (states K N).elems := by
      intro G hG
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
      refine ⟨Finset.image_nonempty.mpr (hH.2.1 F hF), ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiU : i ∈ U := Finset.mem_biUnion.mpr ⟨F, hF, hi⟩
      have hile : i ≤ U.sup id := Finset.le_sup (f := id) hiU
      exact chosen_mem_state K (by dsimp [N]; omega)
    have hTdis : ∀ G ∈ T, ∀ J ∈ T, G ≠ J → Disjoint G J := by
      intro G hG J hJ hne
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
      apply (Finset.disjoint_image ha.injective).2
      apply hH.2.2 F hF I hI
      intro hFI
      exact hne (congrArg (fun V : Finset ℕ => V.image a) hFI)
    have hgood := (states K N).good T hTne hTblocks hTdis
    have hval : DisjointValue a H = ∏ G ∈ T, ∑ x ∈ G, x := by
      dsimp [DisjointValue, T]
      rw [Finset.prod_image hmapinj.injOn]
      apply Finset.prod_congr rfl
      intro F hF
      exact (Finset.sum_image (f := fun x : ℕ => x) (s := F) ha.injective.injOn).symm
    rw [hval]
    exact hgood

/-- If an almost-closed set contains all finite sums of a positive increasing
sequence, a subsequence has all disjoint products of sums in the set. -/
theorem almost_closed_disjoint_subsequence (C : Set ℕ) (hC : AlmostMulClosed C)
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hsums : ∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, a i) ∈ C) (B : ℕ) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ i, B < b i ∧ b i ∈ Set.range a) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue b H ∈ C := by
  classical
  apply reservoir_thinning C (Set.range a) hC (Set.infinite_range_of_injective ha.injective)
  · intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact hpos i
  · intro F hFR hFne
    let inv : ℕ → ℕ := Function.invFun a
    let I : Finset ℕ := F.image inv
    have hinv (x : ℕ) (hx : x ∈ F) : a (inv x) = x :=
      Function.invFun_eq (hFR x hx)
    have hinj : Set.InjOn inv F := by
      intro x hx y hy heq
      calc
        x = a (inv x) := (hinv x hx).symm
        _ = a (inv y) := congrArg a heq
        _ = y := hinv y hy
    have hIne : I.Nonempty := Finset.image_nonempty.mpr hFne
    have hsum := hsums I hIne
    have heq : (∑ i ∈ I, a i) = ∑ x ∈ F, x := by
      dsimp [I]
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun x hx => hinv x hx)
    rwa [heq] at hsum

/-- The thinning can be expressed by an explicit strictly increasing map of
source indices, not merely as an increasing sequence in the source range. -/
theorem almost_closed_disjoint_subsequence_map (C : Set ℕ) (hC : AlmostMulClosed C)
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hsums : ∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, a i) ∈ C) (B : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, B < a (φ i)) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H →
        DisjointValue (fun i => a (φ i)) H ∈ C := by
  classical
  obtain ⟨b, hb, hlarge, hdis⟩ :=
    almost_closed_disjoint_subsequence C hC a ha hpos hsums B
  let φ : ℕ → ℕ := fun i => Function.invFun a (b i)
  have heq (i : ℕ) : a (φ i) = b i := Function.invFun_eq (hlarge i).2
  have hφ : StrictMono φ := by
    intro i j hij
    apply ha.lt_iff_lt.1
    simpa only [heq] using hb hij
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro i
    rw [heq]
    exact (hlarge i).1
  · intro H hH
    have hfun : (fun i => a (φ i)) = b := funext heq
    rw [hfun]
    exact hdis H hH

/-- An element of Mathlib's inductive finite-sums set has the conventional
nonempty finite-index representation. -/
theorem fs_to_finset (a : Stream' ℕ) (n : ℕ) (h : n ∈ Hindman.FS a) :
    ∃ F : Finset ℕ, F.Nonempty ∧ n = ∑ i ∈ F, a.get i := by
  induction h with
  | head' a =>
      refine ⟨{0}, by simp, ?_⟩
      change a.get 0 = ({0} : Finset ℕ).sum a.get
      exact (Finset.sum_singleton a.get 0).symm
  | tail' a n hn ih =>
      obtain ⟨F, hF, hsum⟩ := ih
      refine ⟨F.image Nat.succ, Finset.image_nonempty.mpr hF, ?_⟩
      rw [hsum, Finset.sum_image Nat.succ_injective.injOn]
      simp [Stream'.get, Stream'.tail]
  | cons' a n hn ih =>
      obtain ⟨F, hF, hsum⟩ := ih
      let G := F.image Nat.succ
      have hzero : 0 ∉ G := by simp [G]
      refine ⟨insert 0 G, by simp, ?_⟩
      rw [Finset.sum_insert hzero, hsum]
      dsimp [G]
      rw [Finset.sum_image Nat.succ_injective.injOn]

/-- Every positive additive IP set belongs to a free additive idempotent. -/
theorem additiveIP_exists_free_idempotent (C : Set ℕ) (a : ℕ → ℕ)
    (hpos : ∀ i, 0 < a i)
    (hsums : ∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, a i) ∈ C) :
    ∃ p : Ultrafilter ℕ, FreeAddIdem p ∧ C ∈ p := by
  have hsub : Hindman.FS (a : Stream' ℕ) ⊆ C := by
    intro n hn
    obtain ⟨F, hF, heq⟩ := fs_to_finset (a : Stream' ℕ) n hn
    rw [heq]
    exact hsums F hF
  obtain ⟨p, hp, hFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (a : Stream' ℕ)
  have hmem : C ∈ p := mem_of_superset hFS hsub
  have hposmem : {n : ℕ | 0 < n} ∈ p := by
    filter_upwards [hFS] with n hn
    obtain ⟨F, hF, heq⟩ := fs_to_finset (a : Stream' ℕ) n hn
    rw [heq]
    exact Finset.sum_pos (fun i _ => hpos i) hF
  exact ⟨p, ⟨hp, add_idem_free_of_pos p hp hposmem⟩, hmem⟩

/-- A row-almost-closed member of a free additive idempotent contains an
arbitrary-disjoint-block witness, with prescribed divisibility and lower
bound.  The witness is in this designated set, not merely in its complement. -/
theorem almost_closed_idempotent_disjoint (C : Set ℕ) (hC : AlmostMulClosed C)
    (p : Ultrafilter ℕ) (hp : FreeAddIdem p) (hmem : C ∈ p)
    (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue a H ∈ C := by
  let D : Set ℕ := {n | n ∈ C ∧ 0 < n ∧ M ∣ n}
  have hpos : ∀ᶠ n in (p : Filter ℕ), 0 < n :=
    (eventually_gt_atTop 0).filter_mono hp.2
  have hMmem : {n : ℕ | M ∣ n} ∈ p := add_idem_dvd p hp.1 M hM
  have hD : D ∈ p := by
    filter_upwards [hmem, hpos, hMmem] with n hn hnp hnM
    exact ⟨hn, hnp, hnM⟩
  have hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p := by
    intro x hx
    obtain ⟨N, hN⟩ := hC x hx.1 hx.2.1
    have hlarge : ∀ᶠ y in (p : Filter ℕ), max N 0 < y :=
      (eventually_gt_atTop _).filter_mono hp.2
    filter_upwards [hmem, hlarge] with y hy hyl
    exact ⟨hN y hy (by omega), Nat.mul_pos hx.2.1 (by omega),
      dvd_mul_of_dvd_left hx.2.2 y⟩
  obtain ⟨a, ha, hab, hfsfp⟩ := idempotent_joint_sequence p hp D hD hdiv B
  have haPos : ∀ i, 0 < a i := by intro i; have := hab i; omega
  have haM (i : ℕ) : M ∣ a i := by
    have h := (hfsfp {i} (by simp)).1
    have hi : a i ∈ D := by simpa using h
    exact hi.2.2
  have haSum (F : Finset ℕ) (hF : F.Nonempty) : (∑ i ∈ F, a i) ∈ C :=
    (hfsfp F hF).1.1
  obtain ⟨b, hb, hbmem, hdis⟩ :=
    almost_closed_disjoint_subsequence C hC a ha haPos haSum B
  refine ⟨b, hb, ?_, hdis⟩
  intro i
  obtain ⟨k, hk⟩ := (hbmem i).2
  exact ⟨(hbmem i).1, by rw [← hk]; exact haM k⟩

/-- Any positive additive IP witness in an almost-closed set can be upgraded
to arbitrary disjoint products of sums, with prescribed divisibility.  The
input sequence need not be increasing or injective. -/
theorem almost_closed_additiveIP_disjoint_divisible (C : Set ℕ) (hC : AlmostMulClosed C)
    (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i)
    (hsums : ∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, a i) ∈ C)
    (M B : ℕ) (hM : 0 < M) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ i, B < b i ∧ M ∣ b i) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue b H ∈ C := by
  obtain ⟨p, hp, hmem⟩ := additiveIP_exists_free_idempotent C a hpos hsums
  exact almost_closed_idempotent_disjoint C hC p hp hmem M B hM

/-- For an almost-closed set, additive IP already implies the stronger
arbitrary-disjoint-block pattern, in the *same* set. -/
theorem almost_closed_FS_iff_disjoint (C : Set ℕ) (hC : AlmostMulClosed C) :
    (∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      ∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, a i) ∈ C) ↔
    (∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue a H ∈ C) := by
  constructor
  · rintro ⟨a, ha, hpos, hsums⟩
    obtain ⟨b, hb, hlarge, hdis⟩ :=
      almost_closed_disjoint_subsequence C hC a ha hpos hsums 0
    exact ⟨b, hb, fun i => (hlarge i).1, hdis⟩
  · rintro ⟨a, ha, hpos, hdis⟩
    refine ⟨a, ha, hpos, ?_⟩
    intro F hF
    have hblocks : DisjointBlocks ({F} : Finset (Finset ℕ)) := by
      simp [DisjointBlocks, hF]
    have h := hdis {F} hblocks
    simpa [DisjointValue] using h

/-- Every ordered-block product is a disjoint-block product. -/
theorem disjoint_implies_ordered (a : ℕ → ℕ) (D : Set ℕ)
    (hD : ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue a H ∈ D) :
    ∀ L : List (Finset ℕ), OrderedBlocks L → BlockValue a L ∈ D := by
  classical
  intro L hL
  have hpair : L.Pairwise (fun F G : Finset ℕ => Disjoint F G) := by
    apply List.Pairwise.imp ?_ hL.2.2
    intro F G hFG
    apply Finset.disjoint_left.mpr
    intro i hiF hiG
    exact (Nat.lt_irrefl i) (hFG i hiF i hiG)
  have hnodup : L.Nodup := by
    have hp : L.Pairwise (fun F G : Finset ℕ => F ≠ G) := by
      apply List.Pairwise.imp_of_mem ?_ hL.2.2
      intro F G hFL _ hFG hEq
      subst G
      obtain ⟨i, hi⟩ := hL.2.1 F hFL
      exact (Nat.lt_irrefl i) (hFG i hi i hi)
    exact hp
  have hblocks : DisjointBlocks L.toFinset := by
    refine ⟨(List.toFinset_nonempty_iff L).2 hL.1, ?_, ?_⟩
    · intro F hF
      exact hL.2.1 F (List.mem_toFinset.mp hF)
    · intro F hF G hG hne
      exact hpair.forall (List.mem_toFinset.mp hF) (List.mem_toFinset.mp hG) hne
  have h := hD L.toFinset hblocks
  have hval : DisjointValue a L.toFinset = BlockValue a L := by
    exact List.prod_toFinset (fun F : Finset ℕ => ∑ i ∈ F, a i) hnodup
  rwa [hval] at h

/-- Every disjoint block value is larger than a common lower bound on its
positive generators. -/
theorem disjointValue_large (a : ℕ → ℕ) (B : ℕ) (ha : ∀ i, B < a i)
    (H : Finset (Finset ℕ)) (hH : DisjointBlocks H) : B < DisjointValue a H := by
  obtain ⟨F, hF⟩ := hH.1
  obtain ⟨i, hi⟩ := hH.2.1 F hF
  have hsum : a i ≤ ∑ j ∈ F, a j :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
  have hprodpos : 0 < ∏ G ∈ H.erase F, ∑ j ∈ G, a j := by
    apply Finset.prod_pos
    intro G hG
    apply Finset.sum_pos ?_ (hH.2.1 G (Finset.erase_subset _ _ hG))
    intro j _
    have := ha j
    omega
  have hle : (∑ j ∈ F, a j) ≤ (∏ G ∈ H.erase F, ∑ j ∈ G, a j) *
      (∑ j ∈ F, a j) := Nat.le_mul_of_pos_left _ hprodpos
  have heq := Finset.prod_erase_mul H (fun G : Finset ℕ => ∑ j ∈ G, a j) hF
  have ha' := ha i
  dsimp [DisjointValue]
  omega

/-- A designated color containing an almost-closed additive IP set on a
tail has an infinite disjoint-block witness and exact finite witnesses of
every size.  The color type need not be finite. -/
theorem almost_closed_IP_tail_color_exact {κ : Type*} (color : ℕ → κ) (c : κ)
    (C : Set ℕ) (hC : AlmostMulClosed C)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (hsums : ∀ F : Finset ℕ, F.Nonempty → (∑ i ∈ F, u i) ∈ C)
    (M B : ℕ) (hM : 0 < M)
    (hcolor : ∀ n, B < n → n ∈ C → color n = c) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      (∀ H : Finset (Finset ℕ), DisjointBlocks H → color (DisjointValue a H) = c) ∧
      ∀ m, ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
        ∀ S : Finset A, S.Nonempty →
          color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c := by
  obtain ⟨a, ha, hlarge, hdis⟩ :=
    almost_closed_additiveIP_disjoint_divisible C hC u hu hsums M B hM
  have hcolored : ∀ H : Finset (Finset ℕ), DisjointBlocks H →
      color (DisjointValue a H) = c := by
    intro H hH
    exact hcolor _ (disjointValue_large a B (fun i => (hlarge i).1) H hH) (hdis H hH)
  have hord : ∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = c :=
    disjoint_implies_ordered a {n | color n = c} hcolored
  refine ⟨a, ha, hlarge, hcolored, ?_⟩
  intro m
  have hjoint (F : Finset ℕ) (hF : F.Nonempty) :
      color (∑ i ∈ F, a i) = c ∧ color (∏ i ∈ F, a i) = c := by
    apply ordered_blocks_imply_joint a {n | color n = c} ?_ F hF
    intro L hL
    exact hord L hL
  exact sequence_to_exact_spec color a ha.injective B M hlarge c hjoint m

/-- If the covered color is additive IP, one covering piece belongs to a
free additive idempotent.  Consequently that prescribed color, not merely
some color, contains the disjoint-block witness.  No finiteness assumption on
the color type is needed. -/
theorem finite_tail_union_IP_disjoint_exact {ι κ : Type*} [Finite ι]
    (color : ℕ → κ) (c : κ) (C : ι → Set ℕ) (hC : ∀ i, AlmostMulClosed (C i))
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (hsums : ∀ F : Finset ℕ, F.Nonempty → color (∑ i ∈ F, u i) = c)
    (M B : ℕ) (hM : 0 < M)
    (hcover : ∀ n, B < n → (color n = c ↔ ∃ i, n ∈ C i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      (∀ H : Finset (Finset ℕ), DisjointBlocks H → color (DisjointValue a H) = c) ∧
      ∀ m, ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
        ∀ S : Finset A, S.Nonempty →
          color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c := by
  obtain ⟨p, hp, hmem⟩ :=
    additiveIP_exists_free_idempotent {n | color n = c} u hu hsums
  have hcov : ∀ᶠ n in (p : Filter ℕ), ∃ i, n ∈ C i := by
    have hbig : ∀ᶠ n in (p : Filter ℕ), B < n :=
      (eventually_gt_atTop B).filter_mono hp.2
    filter_upwards [hmem, hbig] with n hn hnB
    exact (hcover n hnB).1 hn
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := p)).1 hcov
  obtain ⟨a, ha, hlarge, hdis⟩ :=
    almost_closed_idempotent_disjoint (C j) (hC j) p hp hj M B hM
  have hcolored : ∀ H : Finset (Finset ℕ), DisjointBlocks H →
      color (DisjointValue a H) = c := by
    intro H hH
    apply (hcover _ (disjointValue_large a B (fun i => (hlarge i).1) H hH)).2
    exact ⟨j, hdis H hH⟩
  have hord : ∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = c :=
    disjoint_implies_ordered a {n | color n = c} hcolored
  refine ⟨a, ha, hlarge, hcolored, ?_⟩
  intro m
  have hjoint (F : Finset ℕ) (hF : F.Nonempty) :
      color (∑ i ∈ F, a i) = c ∧ color (∏ i ∈ F, a i) = c := by
    apply ordered_blocks_imply_joint a {n | color n = c} ?_ F hF
    intro L hL
    exact hord L hL
  exact sequence_to_exact_spec color a ha.injective B M hlarge c hjoint m

/-- Stronger inside branch: a member of the finite almost-closed family
contains products of sums over arbitrary pairwise-disjoint blocks.  The
avoidance branch retains the ordered-block conclusion. -/
theorem finite_almost_closed_disjoint_ordered_dichotomy {ι : Type*} [Finite ι]
    (C : ι → Set ℕ) (hC : ∀ i, AlmostMulClosed (C i))
    (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ((∃ j, ∀ H : Finset (Finset ℕ), DisjointBlocks H → DisjointValue a H ∈ C j) ∨
        (∀ L : List (Finset ℕ), OrderedBlocks L → ∀ j, BlockValue a L ∉ C j)) := by
  obtain ⟨a, ha, hlarge, hcases⟩ :=
    finite_almost_closed_ordered_dichotomy C hC M B hM
  rcases hcases with ⟨j, hj⟩ | hout
  · have hpos : ∀ i, 0 < a i := by intro i; have := (hlarge i).1; omega
    have hsum (F : Finset ℕ) (hF : F.Nonempty) : (∑ i ∈ F, a i) ∈ C j :=
      (ordered_blocks_imply_joint a (C j) hj F hF).1
    obtain ⟨b, hb, hbmem, hdis⟩ :=
      almost_closed_disjoint_subsequence (C j) (hC j) a ha hpos hsum B
    refine ⟨b, hb, ?_, Or.inl ⟨j, hdis⟩⟩
    intro i
    obtain ⟨k, hk⟩ := (hbmem i).2
    exact ⟨(hbmem i).1, by rw [← hk]; exact (hlarge k).2⟩
  · exact ⟨a, ha, hlarge, Or.inr hout⟩

private theorem fin2_other (a b : Fin 2) (h : a ≠ b) : a = b+1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin2_add_one_ne (c : Fin 2) : c+1 ≠ c := by
  fin_cases c <;> decide

/-- Under the two-color finite-tail-cover criterion there is one ordered
block witness in one color, and if its color is the covered color, it even
has all products over arbitrary disjoint blocks.  In the same color there
are exact subtype-indexed witnesses of every finite size. -/
theorem two_color_tail_union_disjoint_or_ordered_exact {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (c : Fin 2) (C : ι → Set ℕ)
    (M B : ℕ) (hM : 0 < M) (hC : ∀ i, AlmostMulClosed (C i))
    (hcover : ∀ n, B < n → (color n = c ↔ ∃ i, n ∈ C i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ d : Fin 2,
        (∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = d) ∧
        (d = c → ∀ H : Finset (Finset ℕ), DisjointBlocks H →
          color (DisjointValue a H) = d) ∧
        ∀ m, ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
          ∀ S : Finset A, S.Nonempty →
            color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d := by
  obtain ⟨a, ha, hlarge, hcases⟩ :=
    finite_almost_closed_disjoint_ordered_dichotomy C hC M B hM
  have hcol : ∃ d : Fin 2,
      (∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = d) ∧
      (d = c → ∀ H : Finset (Finset ℕ), DisjointBlocks H → color (DisjointValue a H) = d) := by
    rcases hcases with ⟨j, hj⟩ | hout
    · have hdis : ∀ H : Finset (Finset ℕ), DisjointBlocks H → color (DisjointValue a H) = c := by
        intro H hH
        apply (hcover _ (disjointValue_large a B (fun i => (hlarge i).1) H hH)).2
        exact ⟨j, hj H hH⟩
      have hord : ∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = c :=
        disjoint_implies_ordered a {n | color n = c} hdis
      exact ⟨c, hord, fun _ => hdis⟩
    · have hord : ∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = c+1 := by
        intro L hL
        apply fin2_other
        intro hc
        have hbig := blockValue_large a B (fun i => (hlarge i).1) L hL
        obtain ⟨j, hj⟩ := (hcover _ hbig).1 hc
        exact hout L hL j hj
      refine ⟨c+1, hord, ?_⟩
      intro heq
      exact (fin2_add_one_ne c heq).elim
  obtain ⟨d, hord, hdis⟩ := hcol
  refine ⟨a, ha, hlarge, d, hord, hdis, ?_⟩
  intro m
  have hjoint (F : Finset ℕ) (hF : F.Nonempty) :
      color (∑ i ∈ F, a i) = d ∧ color (∏ i ∈ F, a i) = d := by
    apply ordered_blocks_imply_joint a {n | color n = d} ?_ F hF
    intro L hL
    exact hord L hL
  exact sequence_to_exact_spec color a ha.injective B M hlarge d hjoint m

#print axioms reservoir_thinning
#print axioms almost_closed_disjoint_subsequence
#print axioms almost_closed_disjoint_subsequence_map
#print axioms fs_to_finset
#print axioms additiveIP_exists_free_idempotent
#print axioms almost_closed_idempotent_disjoint
#print axioms almost_closed_additiveIP_disjoint_divisible
#print axioms almost_closed_FS_iff_disjoint
#print axioms disjoint_implies_ordered
#print axioms disjointValue_large
#print axioms almost_closed_IP_tail_color_exact
#print axioms finite_tail_union_IP_disjoint_exact
#print axioms finite_almost_closed_disjoint_ordered_dichotomy
#print axioms two_color_tail_union_disjoint_or_ordered_exact

end TwoColor172DisjointNew
