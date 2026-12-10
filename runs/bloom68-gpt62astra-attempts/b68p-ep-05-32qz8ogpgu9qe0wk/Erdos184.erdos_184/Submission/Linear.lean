import Submission.Cleanup
import Submission.Route
import Submission.Batch
import Submission.Lift
import Submission.Park
import Submission.Marks
import Submission.Thin
import Submission.EndPaths
import Submission.CircPartition
import Submission.Cheap
import Submission.Kernel
import Submission.Pool

/-! Closing the two-level argument. After routing the jobs, the unused spokes and
trimmed edges are processed by the same ordered kernel. Its parameter is fixed before
choosing the bottom scale, so the support of the residual can be made at most half. -/
namespace EG184
open Finset

private theorem pay_with_reserve {E S B D T : ES} {k h : ℕ} (hSE : S ⊆ E)
    (hs : Strip (E \ S) (B ∪ D) k) (hT : T ⊆ S) (hd : Disjoint B D) (hp : Pay (B ∪ T) h) :
    Strip E ((S \ T) ∪ D) (k+h) := by
  have hB : B ⊆ E \ S := subset_union_left.trans hs.1
  have hD : D ⊆ E \ S := subset_union_right.trans hs.1
  refine ⟨union_subset (sdiff_subset.trans hSE) (hD.trans sdiff_subset), ?_⟩
  have eq : E \ ((S\T) ∪ D) = ((E\S)\(B∪D)) ∪ (B∪T) := by
    ext e
    have hb : e ∈ B → e ∈ E ∧ e ∉ S := fun he => mem_sdiff.mp (hB he)
    have hd' : e ∈ D → e ∈ E ∧ e ∉ S := fun he => mem_sdiff.mp (hD he)
    have hn : e ∈ B → e ∉ D := fun he => Finset.disjoint_left.mp hd he
    have ht : e ∈ T → e ∈ S := fun he => hT he
    have hse : e ∈ S → e ∈ E := fun he => hSE he
    simp only [mem_sdiff, mem_union]; tauto
  rw [eq]
  refine hs.2.add hp (disjoint_left.mpr fun e he hf => ?_)
  rcases mem_union.mp hf with hb | ht
  · exact (mem_sdiff.mp he).2 (mem_union_left D hb)
  · exact (mem_sdiff.mp (mem_sdiff.mp he).1).2 (hT ht)

private theorem halve : ∃ N : ℕ, ∀ E : ES, Simple E →
    ∃ R, Strip E R (N*(verts E).card) ∧ 2*(verts R).card ≤ (verts E).card := by
  classical
  obtain ⟨C, thin⟩ := powerThin_of_inputs endPaths_nat circPartition richSparse
  obtain ⟨J, clean⟩ := clean_jobs (jointKernel_of_endPaths endPaths_nat)
  obtain ⟨b0, mark⟩ := makeMarks_of_pool hubPool
  let A0 := 1024*(C+1)
  let b := b0+64+2*(J*A0+1)
  have hb : 64 ≤ b := by dsimp [b]; omega
  have hbase : b0 ≤ b := by dsimp [b]; omega
  have hfactor : 2*(J*A0+1) ≤ b := by dsimp [b]; omega
  obtain ⟨K, park⟩ := makePark_of_inputs scaleSep richSparse (cheapCycles_of_partition circPartition) b C hb thin
  refine ⟨K+1+64*(C+1)+J*(A0+1),?_⟩
  intro E hE
  let A := verts E
  by_cases h0 : A.card = 0
  · have eq : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hx : e.out.1 ∈ A := mem_verts.mpr ⟨e,he,Sym2.out_fst_mem e⟩
      rw [card_eq_zero.mp h0] at hx; exact notMem_empty _ hx
    subst E; exact ⟨∅,⟨by rfl, by simpa [verts] using (Pay.zero (V := ℕ))⟩,by simp [verts]⟩
  obtain ⟨l,s,hl,hstart⟩ := stageExists b E.card hb
  obtain ⟨m,hm⟩ := mark s E A hbase hb hE le_rfl
  have hinit (i : Fin l) (hi : i.val=0) : E.card ≤ A.card*(s.p i)^1000000 := by
    have h := Nat.mul_le_mul_right ((s.p i)^1000000) (show 1 ≤ A.card by omega)
    rw [one_mul] at h; exact (hstart _ hi).trans h
  obtain ⟨a,ha⟩ := park s m E A hl hinit hE le_rfl hm
  obtain ⟨d,hd⟩ := makeBatch_of_sep scaleSep s m a E A C K hb hE le_rfl hm ha
  obtain ⟨T,hT,hp⟩ := routeBatch_of_inputs scaleSep liftClass s m a d E A C K hb hm ha hd
  have hrs : m.allRes ⊆ E := biUnion_subset.mpr (fun i _ => hm.reserveSub i)
  have hstrip := pay_with_reserve hrs (ha.strip.trans hd.strip) hT hd.split hp
  obtain ⟨R,hR,hsize⟩ := clean s m a d E A C K hb hE le_rfl hm ha hd T
  refine ⟨R, ?_, ?_⟩
  · have H := hstrip.trans hR
    convert H using 1 <;> dsimp [A0,A] <;> ring
  · change 2*(verts R).card ≤ A.card
    apply Nat.le_of_mul_le_mul_right (c := J*A0+1) _ (Nat.succ_pos _)
    calc
      2*(verts R).card*(J*A0+1) = (verts R).card*(2*(J*A0+1)) := by ring
      _ ≤ (verts R).card*b := Nat.mul_le_mul_left _ hfactor
      _ ≤ J*A0*A.card := hsize
      _ ≤ (J*A0+1)*A.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = _ := mul_comm ..

/-- Uniform linear price for finite simple edge sets. -/
theorem linear_pay : ∃ K : ℕ, ∀ E : ES, Simple E → Pay E (K*(verts E).card) := by
  obtain ⟨N,step⟩ := halve
  refine ⟨2*N,?_⟩
  suffices hp : ∀ n (E : ES), (verts E).card = n → Simple E → Pay E (2*N*n) by
    intro E; exact hp _ E rfl
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E hcard hs
    by_cases hn : n=0
    · have he : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
        have hv := card_pos.mpr (show (verts E).Nonempty from ⟨e.out.1,mem_verts.mpr ⟨_,he,Sym2.out_fst_mem _⟩⟩)
        omega
      subst E; exact Pay.zero.mono (Nat.zero_le _)
    obtain ⟨R,hR,hhalf⟩ := step E hs
    have hr := ih (verts R).card (by omega) R rfl (hs.mono hR.1)
    have pay := hR.2.add hr (Finset.disjoint_sdiff.symm : Disjoint (E \ R) R)
    rw [sdiff_union_of_subset hR.1] at pay
    refine pay.mono ?_
    have h := Nat.mul_le_mul_left N hhalf
    rw [← hcard]; nlinarith only [h]

end EG184
