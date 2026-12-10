import Submission.Proof.ChordDivisorChart

/-! # Simultaneous extension of prescribed partial residue sheets

The prescribed data may be on any intermediate subfield containing the
parameter, not necessarily normal or finite. Coincidence of the parameters is
preserved on residues only; the mixed map itself is injective. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
variable {k Ω K L : Type*} [Field k] [Field Ω] [Field K] [Field L]
  [Algebra k Ω] [Algebra k K] [Algebra k L]

theorem extend_sheet [IsAlgClosed K] {t : L} (ht : Parameter k t)
    (C : IntermediateField k L) (hc : t ∈ C) (j : C →ₐ[k] K) :
    ∃ b : L →ₐ[k] K, ∀ c : C, b c = j c := by
  have hle : k⟮t⟯ ≤ C := adjoin_simple_le_iff.mpr hc
  have : Algebra.IsAlgebraic C L := ⟨fun x ↦ IsAlgebraic.tower_top_of_subalgebra_le
    (show k⟮t⟯.toSubalgebra ≤ C.toSubalgebra from hle) (ht.alg.isAlgebraic x)⟩
  obtain ⟨b,hb⟩ := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L)) j
  exact ⟨b,fun c ↦ AlgHom.congr_fun hb c⟩

theorem chart_prescribed [IsAlgClosed k] [CharZero k] [IsAlgClosed K]
    {A B : IntermediateField k Ω} (ind : Separate A B) {s : A} {t : B}
    (hs : Parameter k s) (ht : Parameter k t) (C : IntermediateField k A) (D : IntermediateField k B)
    (hc : s ∈ C) (hd : t ∈ D) (i : C →ₐ[k] K) (j : D →ₐ[k] K) (he : i ⟨s,hc⟩ = j ⟨t,hd⟩) :
    ∃ (a : A →ₐ[k] K) (b : B →ₐ[k] K), (∀ x : C, a x = i x) ∧ (∀ y : D, b y = j y) ∧
      a s = b t ∧ Nonempty (Chart A B a b t) := by
  obtain ⟨a,ha⟩ := extend_sheet hs C hc i
  obtain ⟨b,hb⟩ := extend_sheet ht D hd j
  exact ⟨a,b,ha,hb,(ha ⟨s,hc⟩).trans (he.trans (hb ⟨t,hd⟩).symm),chart A B ht ind a b⟩

end
end Audit104.ChordDivisor
