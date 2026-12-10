import Submission.Proof.Work.PolarSection

/-! # Homogeneous ranks of full polar tests

The opponent is a **whole subspace** `A`: before taking any quadric trace, the
linear support of its test on a section is `reducedPolar B A g = Aᗮ ⊓ ker g`.
All dimensions here are vector dimensions. `formRank` always means the rank of
the bilinear form with **both** arguments restricted, as in `PolarSection.RegularFor`.

In ambient dimension `2*d+2`, the dimension of `A` is `f+1+δb` and the
section has `e+δr` rows. The type offsets are zero for a null carrier and one
for a nonnull carrier. The underlying identities need neither a choice of
signature nor a generic point of a moving family.
-/

namespace Erdos1083.PolarRanks28

open Module Submodule
open PolarSection (Maps RegularFor formRank)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {B : LinearMap.BilinForm K V} {A : Submodule K V} {c : ℕ}

/-- Linear support of the test by the *original* opponent on this section. -/
abbrev reducedPolar (B : LinearMap.BilinForm K V) (A : Submodule K V) (g : Maps K V c) :
    Submodule K V := B.orthogonal A ⊓ g.ker

theorem mem_reducedPolar {g : Maps K V c} {x : V} :
    x ∈ reducedPolar B A g ↔ (∀ y ∈ A, B y x = 0) ∧ g x = 0 := Iff.rfl

/-- One and the same section is used on the two original opponents. -/
theorem reducedPolar_sup (B : LinearMap.BilinForm K V) (A A' : Submodule K V)
    (g : Maps K V c) :
    reducedPolar B (A ⊔ A') g = reducedPolar B A g ⊓ reducedPolar B A' g := by
  refine le_antisymm (le_inf (inf_le_inf_right _ (LinearMap.BilinForm.orthogonal_le le_sup_left))
    (inf_le_inf_right _ (LinearMap.BilinForm.orthogonal_le le_sup_right))) ?_
  rintro x ⟨⟨hA, hx⟩, hA', -⟩
  refine ⟨?_, hx⟩
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  simp only [map_add, LinearMap.add_apply, hA a ha, hA' b hb, zero_add]

/-- The radical of a restriction, viewed back in the ambient space. Reflexivity
suffices to identify the left radical with the right orthogonal used by mathlib. -/
theorem map_ker_restrict (hB : B.IsRefl) (A : Submodule K V) :
    (B.restrict A).ker.map A.subtype = A ⊓ B.orthogonal A := by
  refine le_antisymm ?_ (LinearMap.BilinForm.inf_orthogonal_self_le_ker_restrict hB)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.property, fun y hy ↦ hB x y ?_⟩
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (⟨y, hy⟩ : A)

/-- Full ambient rank, with no symmetry assumption. -/
theorem formRank_top (hn : B.Nondegenerate) : formRank B ⊤ = finrank K V := by
  have h : (B.restrict ⊤).Nondegenerate :=
    LinearMap.BilinForm.Nondegenerate.congr Submodule.topEquiv.symm hn
  exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h.ker_eq_bot)).trans
    (finrank_top K V)

/-- Regularity on `⊤` gives the exact (not just twice-codimension) bound:
`G = ⊤ ⊓ ker g` is `ker g` and its restricted rank equals its dimension. -/
theorem regular_ambient_ranks (hn : B.Nondegenerate) {g : Maps K V c}
    (hg : RegularFor B ⊤ g) :
    finrank K g.ker = finrank K V - c ∧ formRank B g.ker = finrank K V - c := by
  obtain ⟨hd, hr⟩ := hg
  rw [inf_of_le_right le_top, finrank_top] at hd
  rw [inf_of_le_right le_top, finrank_top, formRank_top hn, min_eq_left (Nat.sub_le _ _)] at hr
  exact ⟨hd, hr⟩

variable [FiniteDimensional K V]

/-- Rank-nullity for the actual restricted form, with its radical in ambient notation. -/
theorem formRank_add_finrank_radical (hB : B.IsRefl) (A : Submodule K V) :
    formRank B A + finrank K (A ⊓ B.orthogonal A : Submodule K V) = finrank K A := by
  rw [← map_ker_restrict hB A, finrank_map_subtype_eq]
  exact (B.restrict A).finrank_range_add_finrank_ker

/-- Intrinsic nullity can be supplied as total orthogonality rather than a rank hypothesis. -/
theorem formRank_eq_zero_iff : formRank B A = 0 ↔ A ≤ B.orthogonal A := by
  constructor
  · intro hr
    have hz : B.restrict A = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
    intro x hx y hy
    exact LinearMap.congr_fun (LinearMap.congr_fun hz (⟨y, hy⟩ : A)) (⟨x, hx⟩ : A)
  · intro h
    have hz : B.restrict A = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h y.property x x.property
    rw [formRank, hz, LinearMap.range_zero, finrank_bot]

/-- Codimension of the full polar. This identity does not require symmetry. -/
theorem finrank_orthogonal_add (hn : B.Nondegenerate) (A : Submodule K V) :
    finrank K (B.orthogonal A) + finrank K A = finrank K V := by
  rw [LinearMap.BilinForm.finrank_orthogonal hn, Nat.sub_add_cancel A.finrank_le]

/-- The restrictions to `A` and `Aᗮ` have the **same radical dimension**, not in
general the same rank or a trivial radical. An additive formula avoids `Nat.sub`. -/
theorem formRank_orthogonal_add (hB : B.IsRefl) (hn : B.Nondegenerate) (A : Submodule K V) :
    formRank B (B.orthogonal A) + 2 * finrank K A = finrank K V + formRank B A := by
  have hA := formRank_add_finrank_radical hB A
  have hP := formRank_add_finrank_radical hB (B.orthogonal A)
  rw [LinearMap.BilinForm.orthogonal_orthogonal hn hB, inf_comm] at hP
  have hd := finrank_orthogonal_add hn A
  omega

/-- The unrestricted-codimension version: if the cut is regular for this full
polar, its rank is the smaller of its dimension and the uncut polar's rank. -/
theorem regular_reducedPolar (hB : B.IsRefl) (hn : B.Nondegenerate) {g : Maps K V c}
    (hg : RegularFor B (B.orthogonal A) g) :
    finrank K (reducedPolar B A g) = finrank K V - finrank K A - c ∧
    formRank B (reducedPolar B A g) = min (finrank K (reducedPolar B A g))
      (finrank K V + formRank B A - 2 * finrank K A) := by
  have hd := hg.1
  have hr := hg.2
  rw [← hd] at hr
  rw [LinearMap.BilinForm.finrank_orthogonal hn] at hd
  have h := formRank_orthogonal_add hB hn A
  exact ⟨hd, hr.trans (congrArg (min _) (by omega))⟩

/-- Any `c` linear equations remove at most `c` dimensions, even on a test
for which no regularity or surjectivity has been requested. -/
theorem finrank_cut_ge (g : Maps K V c) (T : Submodule K V) :
    finrank K T - c ≤ finrank K (T ⊓ g.ker : Submodule K V) := by
  have hd := (g.domRestrict T).finrank_range_add_finrank_ker
  rw [(PolarSection.kerEquiv g T).finrank_eq] at hd
  have hr := (g.domRestrict T).range.finrank_le
  rw [finrank_fin_fun] at hr
  omega

/-- Unconditional lower bounds on the full ambient section. Restricting both
arguments to a subspace cut out by `c` rows loses at most `2*c` from the ambient rank. -/
theorem ambient_cut_lower (hB : B.IsRefl) (hn : B.Nondegenerate) (g : Maps K V c) :
    finrank K V - c ≤ finrank K g.ker ∧ finrank K V - 2 * c ≤ formRank B g.ker := by
  have hd := finrank_cut_ge g ⊤
  rw [inf_of_le_right le_top, finrank_top] at hd
  have hrad := formRank_add_finrank_radical hB g.ker
  have hle := finrank_mono (show g.ker ⊓ B.orthogonal g.ker ≤ B.orthogonal g.ker from inf_le_right)
  have hP := finrank_orthogonal_add hn g.ker
  omega

section Homogeneous

variable {d e f δb δr : ℕ}

/-- Even *without* regularity, the ambient quadratic restriction in the homogeneous
range has rank at least four (`2*a+2-2*δr`, where `a=d-e`). -/
theorem homogeneous_ambient_lower (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) (ha : 2 ≤ d - e) (hbit : δr ≤ 1)
    (g : Maps K V (e + δr)) :
    4 ≤ 2 * (d - e) + 2 - 2 * δr ∧ 2 * (d - e) + 2 - 2 * δr ≤ formRank B g.ker := by
  have hr := (ambient_cut_lower hs.isRefl hn g).2
  omega

/-- Unsectioned full polar in the homogeneous parameters. The bit need not be
assumed Boolean: `f + δb ≤ d` is all that is needed to simplify the rank. -/
theorem homogeneous_polar_ranks (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) (hA : finrank K A = f + 1 + δb) (hf : f + δb ≤ d) :
    finrank K (B.orthogonal A) = 2 * d + 1 - f - δb ∧
    formRank B (B.orthogonal A) = 2 * (d - f - δb) + formRank B A := by
  have hd := finrank_orthogonal_add hn A
  have hr := formRank_orthogonal_add hs.isRefl hn A
  omega

/-- Full test in §3: `s = (d-e) + (d-f)`. No form-rank assumption on `A` is
needed for either equality. The right hand side uses the **section's** dimension. -/
theorem homogeneous_test_ranks (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) (hA : finrank K A = f + 1 + δb)
    (he : e ≤ d) (hf : f + δb ≤ d) {g : Maps K V (e + δr)}
    (hg : RegularFor B (B.orthogonal A) g) :
    finrank K (reducedPolar B A g) = (d - e) + (d - f) + 1 - δb - δr ∧
    formRank B (reducedPolar B A g) = min (finrank K (reducedPolar B A g))
      (2 * (d - f - δb) + formRank B A) := by
  obtain ⟨hP, hr⟩ := homogeneous_polar_ranks hs hn hV hA hf
  refine ⟨hg.1.trans (by rw [hP]; omega), ?_⟩
  exact hg.2.trans (congrArg₂ min hg.1.symm hr)

/-- A null opponent has uncut polar rank exactly `2*b`, independent of the tested
type. After the cut one must still take the minimum with its vector dimension. -/
theorem null_opponent_test_ranks (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) (hA : finrank K A = f + 1) (hnull : formRank B A = 0)
    (he : e ≤ d) (hf : f ≤ d) {g : Maps K V (e + δr)} (hg : RegularFor B (B.orthogonal A) g) :
    finrank K (reducedPolar B A g) = (d - e) + (d - f) + 1 - δr ∧
    formRank B (reducedPolar B A g) = min (finrank K (reducedPolar B A g)) (2 * (d - f)) := by
  simpa only [Nat.sub_zero, hnull, Nat.add_zero] using
    homogeneous_test_ranks (δb := 0) hs hn hV hA he hf hg

/-- Uniform estimate for **either** tested type. Two units of opponent form rank
per extra vector dimension already suffice here (the nonnull carrier has three). -/
theorem test_rank_ge_min (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) (hA : finrank K A = f + 1 + δb)
    (he : e ≤ d) (hf : f + δb ≤ d) (hBA : 2 * δb ≤ formRank B A)
    {g : Maps K V (e + δr)} (hg : RegularFor B (B.orthogonal A) g) :
    min (2 * (d - f)) (finrank K (reducedPolar B A g)) ≤ formRank B (reducedPolar B A g) := by
  rw [(homogeneous_test_ranks hs hn hV hA he hf hg).2, min_comm (2 * (d - f))]
  exact min_le_min_left _ (by omega)

/-- When the tested color is null, the section has exactly `e` rows. In
particular this quadric test has restricted form rank at least four. We do
**not** assert this for the two-nonnull case, whose linear support can have rank three. -/
theorem null_test_rank_lower (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) (hA : finrank K A = f + 1 + δb)
    (ha : 2 ≤ d - e) (hb : 2 ≤ d - f) (hbit : δb ≤ 1) (hnn : δb = 1 → 3 ≤ formRank B A)
    {g : Maps K V e} (hg : RegularFor B (B.orthogonal A) g) :
    4 ≤ min (2 * (d - f)) (finrank K (reducedPolar B A g)) ∧
    min (2 * (d - f)) (finrank K (reducedPolar B A g)) ≤ formRank B (reducedPolar B A g) := by
  have he : e ≤ d := by omega
  have hf : f + δb ≤ d := by omega
  have hd := (homogeneous_test_ranks (δr := 0) hs hn hV hA he hf hg).1
  exact ⟨by omega, test_rank_ge_min (δr := 0) hs hn hV hA he hf (by omega) hg⟩

/-- One-sided §3, null `U`: the other endpoint is unsectioned. Its full test
has vector dimension `s+1` and restricted rank exactly `2*a ≥ 4`, `a=d-e`. -/
theorem oneSided_null_ranks (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) {U : Submodule K V} (hU : finrank K U = e + 1)
    (hnull : formRank B U = 0) (ha : 2 ≤ d - e) :
    finrank K (B.orthogonal U) = d + (d - e) + 1 ∧
    formRank B (B.orthogonal U) = 2 * (d - e) ∧ 4 ≤ 2 * (d - e) := by
  obtain ⟨hd, hr⟩ := homogeneous_polar_ranks (δb := 0) hs hn hV hU (by omega)
  omega

/-- One-sided §3, nonnull `U`: its restricted rank of at least three pays for
its extra vector dimension. The full polar has dimension `s` and rank at least `2*a+1`. -/
theorem oneSided_nonnull_ranks (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hV : finrank K V = 2 * d + 2) {U : Submodule K V} (hU : finrank K U = e + 2)
    (hnn : 3 ≤ formRank B U) (ha : 2 ≤ d - e) :
    finrank K (B.orthogonal U) = d + (d - e) ∧
    2 * (d - e) + 1 ≤ formRank B (B.orthogonal U) ∧ 5 ≤ 2 * (d - e) + 1 := by
  obtain ⟨hd, hr⟩ := homogeneous_polar_ranks (δb := 1) (f := e) hs hn hV hU (by omega)
  omega

end Homogeneous

section Pairs

/-- Inclusion of the cut full tests detects **reverse** inclusion of the originals.
Only the dimension clause of regularity on the polar of their sum is needed;
no rank/regularity test on either individual opponent is necessary. It suffices that the **actual** first cut is nonzero. -/
theorem reducedPolar_le_iff (hn : B.Nondegenerate) {A' : Submodule K V} {g : Maps K V c}
    (hpos : 0 < finrank K (reducedPolar B A g))
    (hjoin : finrank K (reducedPolar B (A ⊔ A') g) = finrank K (B.orthogonal (A ⊔ A')) - c) :
    reducedPolar B A g ≤ reducedPolar B A' g ↔ A' ≤ A := by
  refine ⟨fun hle ↦ ?_, fun h ↦ inf_le_inf_right _ (LinearMap.BilinForm.orthogonal_le h)⟩
  by_contra hnot
  have hlt : A < A ⊔ A' := lt_of_le_of_ne le_sup_left fun h ↦
    hnot ((le_sup_right : A' ≤ A ⊔ A').trans h.ge)
  have hj := finrank_lt_finrank_of_lt hlt
  have hdim := finrank_cut_ge g (B.orthogonal A)
  change _ ≤ finrank K (reducedPolar B A g) at hdim
  rw [reducedPolar_sup, inf_eq_left.mpr hle] at hjoin
  have hA := finrank_orthogonal_add hn A
  have hAA := finrank_orthogonal_add hn (A ⊔ A')
  omega

/-- Two distinct same-dimensional opponents give distinct linear test supports.
This is about actual spaces, not a polynomial test on formal Grassmannian pairs. -/
theorem reducedPolar_ne (hn : B.Nondegenerate) {A' : Submodule K V} {g : Maps K V c}
    (hne : A ≠ A') (hd : finrank K A = finrank K A') (hroom : finrank K A + c < finrank K V)
    (hg : RegularFor B (B.orthogonal (A ⊔ A')) g) :
    reducedPolar B A g ≠ reducedPolar B A' g := by
  intro h
  have hdcut := finrank_cut_ge g (B.orthogonal A)
  have hpolar := finrank_orthogonal_add hn A
  have hpos : 0 < finrank K (reducedPolar B A g) := lt_of_lt_of_le (by omega) hdcut
  have hle := (reducedPolar_le_iff hn hpos hg.1).mp h.le
  exact hne (eq_of_le_of_finrank_le hle hd.le).symm

/-- For a finite list of actual opponents, f372 selects a **single surjective**
section regular for the ambient space, every polar and every pair-sum polar.
It separates all distinct equal-dimensional opponents for which there is room. -/
theorem exists_regular_distinct_full_tests [Infinite K] [Invertible (2 : K)]
    {ι : Type*} [Finite ι] (hs : B.IsSymm) (hn : B.Nondegenerate) (A : ι → Submodule K V)
    (hc : c ≤ finrank K V) :
    ∃ g : Maps K V c, Function.Surjective g ∧ RegularFor B ⊤ g ∧
      (∀ i, RegularFor B (B.orthogonal (A i)) g) ∧
      (∀ i j, RegularFor B (B.orthogonal (A i ⊔ A j)) g) ∧
      ∀ i j, A i ≠ A j → finrank K (A i) = finrank K (A j) → finrank K (A i) + c < finrank K V →
        reducedPolar B (A i) g ≠ reducedPolar B (A j) g := by
  let tests : Unit ⊕ (ι ⊕ (ι × ι)) → Submodule K V := Sum.elim (fun _ ↦ ⊤)
    (Sum.elim (fun i ↦ B.orthogonal (A i)) (fun ij ↦ B.orthogonal (A ij.1 ⊔ A ij.2)))
  obtain ⟨g, hg, H⟩ := PolarSection.exists_section (fun _ ↦ B) (fun _ ↦ hs) tests hc
  exact ⟨g, hg, H (.inl ()), fun i ↦ H (.inr (.inl i)), fun i j ↦ H (.inr (.inr (i, j))),
    fun i j hne hd hr ↦ reducedPolar_ne hn hne hd hr (H (.inr (.inr (i, j))))⟩

end Pairs

end Erdos1083.PolarRanks28
