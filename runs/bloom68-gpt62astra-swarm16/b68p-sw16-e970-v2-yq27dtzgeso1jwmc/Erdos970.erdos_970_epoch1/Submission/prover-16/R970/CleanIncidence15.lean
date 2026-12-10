import Submission.R970.CleanSource15
import Submission.R970.DirtyDictionary6Client

/-! # Pay once for real parents; keep only usable whole boxes

The f612 denominator purge is a bound on *distinct products*. Discard also
those tags without a leaf: this leaves its discarded parent set exactly
unchanged, and supplies a terminal, a word and a positive original prefix to
the physical-column inverse. `Dirty14.source?` remains a global function of
`m`; different surviving tags with the same `m` cannot choose different graphs.
-/
namespace Erdos970.CleanIncidence15
open Filter Real F185 Finset DirtyFamily6 DirtyDictionary6 DirtyCount6

/-- Finite form at the output of f595. Only inputs describing the actual box
family remain; on f326 these are fields of `Certified`, `Dims` and f567. -/
theorem select {ι : Type*} [DecidableEq ι] {P G : ι → Type*}
    (b : (i : ι) → Box (P i) (G i)) (I : Finset ι) {H : ℕ} {D : Finset ℚ}
    (r : ℕ → ℤ) {A c δ Q X : ℝ} (paid : Paid H D A c δ)
    (loQ : (log H)^A ≤ Q) (hiQ : Q ≤ (log H)^(2*A)) (axis : X = (H : ℝ)/(2*Q))
    (hδ : 0 ≤ δ) (hX : 0 < X) (total : c*log Q/(log H)^2 ≤ mass (Family.parents b I))
    (lo : ∀ i ∈ I, ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs, X ≤ ((b i).parent p g : ℝ))
    (cofactor : ∀ i ∈ I, ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs,
      ((b i).pval p : ℝ) * ((b i).gval g : ℝ) ≤ (H : ℝ)^(0.44 : ℝ)) :
    ∃ J ⊆ I, mass (Family.parents b (I \ J)) ≤ δ * mass (Family.parents b I) ∧
      ∀ i ∈ J, let m := (b i).m
        0 < m ∧ (b i).ps.Nonempty ∧ (b i).gs.Nonempty ∧
        (∀ x ∈ Dirty14.source? H D r m, Dirty14.Economical H m (r m) x) ∧
        (∀ x ∈ D, Dirty14.Economical H m (r m) x → Dirty14.source? H D r m = some x) := by
  classical
  let clean := cleanTags b I (Bad D r ((H : ℝ)^(1/1000 : ℝ)))
  let J := clean.filter (fun i => (b i).parents.Nonempty)
  have cost := DirtyDictionary6Client.mass_client b I r paid loQ hiQ axis hδ hX total lo cofactor
  have unchanged : Family.parents b (I \ J) = Family.parents b (I \ clean) := by
    ext d
    constructor <;> intro hd
    · obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hd
      obtain ⟨hiI,hin⟩ := mem_sdiff.mp hi
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hiI,fun hc => hin (mem_filter.mpr ⟨hc,d,hd⟩)⟩,hd⟩
    · obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hd
      obtain ⟨hiI,hin⟩ := mem_sdiff.mp hi
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hiI,fun hj => hin (mem_filter.mp hj).1⟩,hd⟩
  have sub : clean ⊆ I := cleanTags_subset ..
  refine ⟨J, fun _ h => sub (mem_filter.mp h).1, unchanged ▸ cost, ?_⟩
  intro i hi
  obtain ⟨hic, d, hd⟩ := mem_filter.mp hi
  obtain ⟨p,hp,g,hg,_⟩ := (b i).mem_parents.mp hd
  have hpos := Nat.cast_pos.mp (hX.trans_le (lo i (sub hic) p hp g hg))
  exact ⟨Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos), ⟨p,hp⟩, ⟨g,hg⟩,
    CleanSource15.columns (clean_on_tag b I D r _ hic)⟩

end Erdos970.CleanIncidence15
