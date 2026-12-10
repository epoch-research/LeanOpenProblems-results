import Submission.R970.DirtyFamily6
import Submission.R970.DirtyCount6

/-! # Optional rational-dictionary adapters for the dirty-box mass estimate

These consume the existing `DirtyCount6` definitions and uniqueness theorem;
no determinant, divisor estimate, or scale inequality is reproduced here.
-/

namespace Erdos970.DirtyFamily6

open F185 DirtyCount6 Finset

variable {ι : Type*} {P G : ι → Type*} (b : (i : ι) → Box (P i) (G i))
    (I : Finset ι) (dict : Finset ℚ) (r : ℕ → ℤ) (E : ℝ)

/-- The external arithmetic can count the bad elements of any ambient prefix set.
In particular take `M := I.image (fun i => (b i).m)`; duplicate `m`'s disappear. -/
theorem prefixCover_badPrefixes {M : Finset ℕ}
    (occ : ∀ i ∈ I, Bad dict r E (b i).m → (b i).parents.Nonempty → (b i).m ∈ M) :
    PrefixCover b I (Bad dict r E) (badPrefixes M dict r E) :=
  fun i hi hb hne => mem_badPrefixes.mpr ⟨occ i hi hb hne, hb⟩

theorem prefixCover_image : PrefixCover b I (Bad dict r E)
    (badPrefixes (I.image (fun i => (b i).m)) dict r E) :=
  prefixCover_badPrefixes b I dict r E fun _ hi _ _ => mem_image_of_mem _ hi

/-- At most one cheap dictionary rational on the row of a retained tag. -/
theorem clean_on_tag {i : ι} (hi : i ∈ cleanTags b I (Bad dict r E)) :
    DirtyCount6.Clean dict r E (b i).m :=
  clean_iff_not_bad.mpr ((mem_cleanTags ..).mp hi).2

/-- For the *actual* qualifying predicate (e.g. location-weighted economy), either
no witness exists, or a qualifying witness agrees with every cheap candidate. -/
theorem source_cases_on_tag {i : ι} (hi : i ∈ cleanTags b I (Bad dict r E))
    {Qualifies : ℚ → Prop} (cheap_of : ∀ B ∈ dict, Qualifies B → cheap r E (b i).m B) :
    (∀ B ∈ dict, ¬ Qualifies B) ∨
      ∃ A ∈ dict, Qualifies A ∧ ∀ B ∈ dict, cheap r E (b i).m B → B = A :=
  clean_cases (clean_on_tag b I dict r E hi) cheap_of

end Erdos970.DirtyFamily6
