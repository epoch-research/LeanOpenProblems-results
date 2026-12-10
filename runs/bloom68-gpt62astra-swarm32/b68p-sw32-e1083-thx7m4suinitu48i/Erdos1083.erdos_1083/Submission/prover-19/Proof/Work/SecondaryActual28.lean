import Submission.Proof.Work.SecondaryNull28
import Submission.Proof.Work.SecondaryExit29
import Submission.Proof.Work.SecLowType28

/-! # One paid part and one strict lower-rank raw node, on the actual secondary mask -/
namespace Erdos1083.SecondaryExit29
open RealRank RQE Module PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SecLow28 Finset QuadraticMap

private theorem wider {n b D : ℕ} {S : Set (Pt n)} (h : HasFormat (RingHom.id ℝ) S b)
    (hb : b ≤ D) : HasFormat (RingHom.id ℝ) S D := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,hT.card_le.trans hb,fun p hp ↦ (hT.degree_le p hp).trans hb,hT.controls⟩



theorem of_low {d e L : ℕ} {ε : ℝ} (he : 2 ≤ d-e) (fmt : ℕ)
    (hlo : ∃ C : ℝ, 0 < C ∧ LowRule d e L ε C) :
    ∃ (out : ℕ) (A : ℝ), 0 ≤ A ∧ Rule d e L fmt out ε A := by
  classical
  obtain ⟨D,move⟩ := SecondaryNull28.exists_resection.{0} d e fmt he
  obtain ⟨A,hA,run⟩ := hlo
  refine ⟨max D fmt,A,hA.le,?_⟩
  intro r i X Y T S E hr mask ends hroot hf hc hdim marks hi
  let Z := E \ low T S E
  have hl : low T S E ⊆ E := filter_subset _ _
  refine ⟨Z,sdiff_subset,?_,?_⟩
  · have pay := run i T S hroot hdim.ge E mask ends marks
    have cover : Z.card + (low T S E).card = E.card := card_sdiff_add_card_eq_card hl
    exact (show (E.card : ℝ) = (low T S E).card + Z.card from by exact_mod_cast cover.symm.trans (Nat.add_comm ..)).le.trans
      (add_le_add pay le_rfl)
  intro _
  let B : LinearMap.BilinForm ℝ i.A.V := AmbientForm i.A
  have hn : B.Nondegenerate := by
    change (associated i.A.Q).Nondegenerate
    rw [nondegenerate_associated_iff,nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero]
    have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q:=i.A.Q)
    rw [i.hdim,i.hpos,i.hneg] at h
    omega
  obtain ⟨_,_,red,W,hsub,hW,hD,hit⟩ := move B hn ⟨associated_isSymm ℝ i.A.Q⟩
    i.hdim X Y T.blue S T.red_rank hf hc hdim hroot
  let T' : Charts i X Y 0 0 := {T with red := red}
  refine ⟨((d-e)+d-1) + ((d-e)+d-1), by omega,
    ⟨⟨X,Y,0,0,by decide,by decide,T',W,S,hsub,hroot,wider hW (le_max_left ..),
      wider hf (le_max_right ..),sdiff_subset.trans ends,?_,Nat.add_le_add hD hdim.le⟩⟩⟩
  intro z hz
  obtain ⟨hE,hlo⟩ := mem_sdiff.mp hz
  have hx := (mem_product.mp (ends hE)).1
  have null : QuadricCore.TotallyNull B z.1 := by
    have hh := i.hX.mem_carrier _ (T.red_original hx)
    rcases hh with h | h
    · exact h.1
    · have := T.red_rank _ hx; have := h.2; omega
  refine ⟨hit z.1 hx (fun u hu ↦ null u hu u hu) ?_ (hi z hE), marks z hE⟩
  change 2 ≤ finrank ℝ (z.1.map (core T S).mkQ)
  have hnot : ¬ finrank ℝ (z.1.map (core T S).mkQ) ≤ 1 :=
    fun small ↦ hlo (mem_filter.mpr ⟨hE,small⟩)
  omega

end Erdos1083.SecondaryExit29
