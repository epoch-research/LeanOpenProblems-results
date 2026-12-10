import Submission.R970.DirtyDictionary6
import Submission.R970.DirtyFamily6Sources

/-! Focused f478 consumption test. Empty tags and collisions are allowed. -/
namespace Erdos970.DirtyDictionary6Client
open Filter Real F185 DirtyCount6 DirtyFamily6 DirtyDictionary6 Finset

variable {ι : Type*} [DecidableEq ι] {P G : ι → Type*}

theorem mass_client (b : (i : ι) → Box (P i) (G i)) (I : Finset ι)
    {H : ℕ} {D : Finset ℚ} (r : ℕ → ℤ) {A c δ Q X : ℝ} (p : Paid H D A c δ)
    (loQ : (log H)^A ≤ Q) (hiQ : Q ≤ (log H)^(2*A)) (axis : X = (H : ℝ)/(2*Q))
    (hδ : 0 ≤ δ) (hX : 0 < X) (total : c*log Q/(log H)^2 ≤ mass (Family.parents b I))
    (lo : ∀ i ∈ I, ∀ v ∈ (b i).ps, ∀ g ∈ (b i).gs, X ≤ ((b i).parent v g : ℝ))
    (cofactor : ∀ i ∈ I, ∀ v ∈ (b i).ps, ∀ g ∈ (b i).gs,
      ((b i).pval v : ℝ)*((b i).gval g : ℝ) ≤ (H : ℝ)^(0.44 : ℝ)) :
    let bad := Bad D r ((H : ℝ)^(1/1000 : ℝ))
    mass (Family.parents b (I \ cleanTags b I bad)) ≤ δ * mass (Family.parents b I) := by
  let E := (H : ℝ)^(1/1000 : ℝ)
  let M := I.image fun i => (b i).m
  let bad := Bad D r E
  have cov : PrefixCover b I bad (badPrefixes (M.erase 0) D r E) := by
    apply prefixCover_badPrefixes
    intro i hi _ hne
    obtain ⟨d, hd⟩ := hne
    obtain ⟨v, hv, g, hg, _⟩ := (b i).mem_parents.mp hd
    have hpos : 0 < (b i).parent v g := Nat.cast_pos.mp (hX.trans_le (lo i hi v hv g hg))
    exact mem_erase.mpr ⟨(Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)).ne',
      mem_image_of_mem _ hi⟩
  exact dirty_fraction_of_budget b I bad cov
    (factorBound_of_leaves b I bad fun i hi _ => cofactor i hi) hX
    (lower_of_leaves b I bad fun i hi _ => lo i hi) (rpow_nonneg (Nat.cast_nonneg H) _)
    (p.count_erase M r) (p.margin loQ hiQ axis le_rfl le_rfl) hδ total

end Erdos970.DirtyDictionary6Client
