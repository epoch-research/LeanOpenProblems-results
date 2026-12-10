import Submission.Core
import Submission.SamplingBlock

/-! Quantitative statements for the actual independent fair vertex sample.
All counts are over the uniform powerset of `B`; multiplying by `2^t`
avoids a probability-measure interface and division by a real cardinal. -/

open SimpleGraph Finset
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy (degreeTo Robust)
variable {V : Type*}

/-- The marking condition is separate from the structural properties. -/
theorem Reservoir.changeMarks [Fintype V] {G : SimpleGraph V} {B M M' R : Finset V} {q d k D : ℕ}
    (h : Reservoir G B M R q d k D) (hm : M'.card ≤ 2*(M' \ R).card) : Reservoir G B M' R q d k D :=
  ⟨h.sub,hm,h.degree,h.robust,h.spokes,h.paths⟩

/-- Size above which the marking test itself has a two-sided tail. -/
def cutoff (q t : ℕ) := 16*(testBits q + t + 1)

/-- The empty mark argument switches off just the half-mark condition in
`Reservoir`. A large mark set is required to keep a third outside the draw. -/
def Failed [Fintype V] (G : SimpleGraph V) (B M R : Finset V) (q d k D t : ℕ) : Prop :=
  ¬ Reservoir G B ∅ R q d k D ∨ (cutoff q t ≤ M.card ∧ 3*(M \ R).card < M.card)

/-- Probability of structural failure, or losing more than two thirds of a
large mark set, is at most `2⁻ᵗ`. The draw itself is not recolored. -/
theorem sample_block_tail [Fintype V] (G : SimpleGraph V) (B M : Finset V) (q d k D t : ℕ)
    (hM : M ⊆ B) (hq : 0 < q) (hsize : B.card ≤ q*d) (horder : B.card ≤ 2^q)
    (hscale : 16*q*k ≤ d) (hDK : D ≤ k) (hbits : cutoff q t ≤ D)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B k D) :
    (B.powerset.filter (fun R => Failed G B M R q d k D t)).card * 2^t ≤ B.powerset.card := by
  classical
  have hD : 0 < D := (by unfold cutoff; omega : 0 < cutoff q t).trans_le hbits
  obtain ⟨F,hF,hc,hcert⟩ := block_test_certificate G B q d k D hq hsize horder hscale hDK hD hdeg hrob
  let F' := insert M F
  have hc' : 2*F'.card ≤ 2^(testBits q + 1) := by
    have h' : F'.card ≤ F.card+1 := card_insert_le ..
    rw [pow_succ]; have := Nat.two_pow_pos (testBits q); omega
  let E := B.powerset.filter (fun R => Failed G B M R q d k D t)
  have hs : E ⊆ B.powerset.filter (fun R => ¬ Balanced F' (cutoff q t) R) := by
    intro R hR
    obtain ⟨hr,hfail⟩ := mem_filter.mp hR
    refine mem_filter.mpr ⟨hr,fun hbal => ?_⟩
    have hgood := hcert R (mem_powerset.mp hr) (fun S hs hl =>
      (hbal S (mem_insert_of_mem hs) (hbits.trans hl)).1) ∅ (by simp)
    rcases hfail with hn | ⟨hm,hn⟩
    · exact hn hgood
    · exact hn.not_ge (hbal M (mem_insert_self ..) hm).2
  have hsub : ∀ S ∈ F', S ⊆ B := by
    intro S hS; rcases mem_insert.mp hS with rfl | h; exacts [hM,hF S h]
  have hcount := half_sample_tail B F' (testBits q+t+1) hsub
  apply Nat.le_of_mul_le_mul_right (c := 2^(testBits q+1)) _ (Nat.two_pow_pos _)
  calc E.card*2^t*2^(testBits q+1) = E.card * 2^(testBits q+t+1) := by
          rw [mul_assoc,← pow_add]; congr 2; omega
       _ ≤ _ := (Nat.mul_le_mul_right _ (card_le_card hs)).trans hcount
       _ ≤ _ := (Nat.mul_le_mul_right B.powerset.card hc').trans_eq (mul_comm ..)

/-- Under the fair draw, the probability of retaining at least half the
marks outside is at least one half, with no mark-size hypothesis. -/
theorem half_marks (B M : Finset V) (hM : M ⊆ B) :
    B.powerset.card ≤ 2*(B.powerset.filter (fun R => M.card ≤ 2*(M \ R).card)).card := by
  classical
  let T := B.powerset.filter (fun R => M.card ≤ 2*(M \ R).card)
  have ht : T ⊆ B.powerset := filter_subset ..
  have hle : (B.powerset \ T).card ≤ T.card := by
    apply card_le_card_of_injOn (fun R => B \ R)
    · intro R hr
      obtain ⟨hrB,hfail⟩ := mem_sdiff.mp hr
      have hlt : 2*(M \ R).card < M.card := lt_of_not_ge (fun h => hfail (mem_filter.mpr ⟨hrB,h⟩))
      have he : M \ (B \ R) = M ∩ R := by
        ext x; simp only [mem_sdiff,mem_inter]; specialize @hM x; tauto
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr sdiff_subset,?_⟩
      rw [he]; have := card_sdiff_add_card_inter M R; omega
    · intro R hr S hs he
      have hR := mem_powerset.mp (mem_sdiff.mp hr).1
      have hS := mem_powerset.mp (mem_sdiff.mp hs).1
      simpa only [Finset.sdiff_sdiff_eq_self hR, Finset.sdiff_sdiff_eq_self hS] using congrArg (fun T => B \ T) he
  have := card_sdiff_add_card_eq_card ht
  change B.powerset.card ≤ 2*T.card
  omega

/-- At least a quarter of all fair draws work *including* the stronger
half-mark conclusion, even for very small mark sets. -/
theorem sample_block_quarter [Fintype V] (G : SimpleGraph V) (B M : Finset V) (q d k D : ℕ)
    (hM : M ⊆ B) (hq : 0 < q) (hsize : B.card ≤ q*d) (horder : B.card ≤ 2^q)
    (hscale : 16*q*k ≤ d) (hDK : D ≤ k) (hbits : cutoff q 2 ≤ D)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B k D) :
    B.powerset.card ≤ 4*(B.powerset.filter (fun R => Reservoir G B M R q d k D)).card := by
  classical
  let A := B.powerset.filter (fun R => M.card ≤ 2*(M \ R).card)
  let E := B.powerset.filter (fun R => Failed G B M R q d k D 2)
  let U := B.powerset.filter (fun R => Reservoir G B M R q d k D)
  have hA : B.powerset.card ≤ 2*A.card := half_marks B M hM
  have hE : E.card*4 ≤ B.powerset.card := sample_block_tail G B M q d k D 2 hM hq hsize horder hscale hDK hbits hdeg hrob
  have hsub : A ⊆ U ∪ E := by
    intro R hr
    obtain ⟨hb,hm⟩ := mem_filter.mp hr
    by_cases h : Reservoir G B ∅ R q d k D
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h.changeMarks hm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,Or.inl h⟩)
  have := (card_le_card hsub).trans (card_union_le ..)
  change B.powerset.card ≤ 4*U.card
  omega

end EGSolve.Sampling
