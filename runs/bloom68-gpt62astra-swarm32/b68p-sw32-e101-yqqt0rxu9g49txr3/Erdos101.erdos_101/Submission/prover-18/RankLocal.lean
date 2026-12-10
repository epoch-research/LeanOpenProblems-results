import Submission.RankGeom
import Submission.RankBins
import Submission.RankSelect
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace RankLoc

noncomputable section
open scoped BigOperators

/-- Cells visited by points from `E` on a fixed line. -/
private def visit {M : ℕ} (r : Pt → ℕ × ℕ) (E : Finset Pt) (l : Line) (u v : Fin M) :
    Finset (ℕ × ℕ) := by
  classical exact (E.filter (hits l)).image (fun p => bins M u v (r p))

private lemma visit_sum {M : ℕ} (hM : 0 < M) (A B : Finset Line) (E : Finset Pt) (l : Line) :
    ∑ u : Fin M, ∑ v : Fin M, (visit (fun p => (rank A p, rank B p)) E l u v).card ≤
      M^2 + M * (A.card + B.card) := by
  classical
  let F := E.filter (hits l)
  let X := F.image Prod.fst
  by_cases h : X.card = 0
  · have hX := Finset.card_eq_zero.mp h
    have hF : F = ∅ := by simpa [X] using hX
    have he : E.filter (hits l) = ∅ := hF
    simp [visit, he]
  obtain ⟨k, hX⟩ := Nat.exists_eq_succ_of_ne_zero h
  let x := X.orderIsoOfFin hX
  let p (i : Fin (k+1)) : Pt := (x i, l.1*(x i : ℝ) + l.2)
  have hl : ∀ i, hits l (p i) := fun i => rfl
  have hm : Monotone (fun i => (p i).1) := x.monotone
  have heq (u v : Fin M) : visit (fun a => (rank A a, rank B a)) E l u v =
      Finset.univ.image (fun i => bins M u v (rank A (p i), rank B (p i))) := by
    ext c
    change c ∈ F.image _ ↔ _
    constructor
    · rintro hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      have hx : a.1 ∈ X := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      let i := x.symm ⟨a.1,hx⟩
      have hxi : (x i : ℝ) = a.1 := congrArg Subtype.val (x.apply_symm_apply _)
      have hpi : p i = a := Prod.ext hxi (by simpa [p,hxi,hits] using (Finset.mem_filter.mp ha).2)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hpi]⟩
    · intro hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨a, ha, hh⟩ := Finset.mem_image.mp (show (x i : ℝ) ∈ X from (x i).property)
      have hpi : p i = a := Prod.ext hh.symm (by simpa [p, ←hh,hits] using (Finset.mem_filter.mp ha).2)
      exact Finset.mem_image.mpr ⟨a, ha, by rw [hpi]⟩
  simp_rw [heq]
  exact (signatures_sum_le hM (fun i => rank A (p i)) (fun i => rank B (p i))).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
      (rank_variation A l p hl hm) (rank_variation B l p hl hm))) _)

/-- Density localization for distinct points of incidence with two
slope-separated families. The chosen subset `P` uses few lines of `H`, even
counting every line of `H` incident with at least one of its points. -/
theorem exists_local_dense {A B H : Finset Line} {E : Finset Pt} {M n D : ℕ}
    (hM : 1 ≤ M) (hMn : M ≤ n) (hA : A.card ≤ n) (hB : B.card ≤ n) (hH : H.card ≤ n)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1)
    (hE : ∀ p ∈ E, (∃ a ∈ A, hits a p) ∧ (∃ b ∈ B, hits b p))
    (hd : n^2 ≤ D * E.card) :
    ∃ P ⊆ E, ∃ S ⊆ H, M^2 ≤ 18*D*(P : Finset Pt).card ∧ (S : Finset Line).card ≤ 6*D*M ∧
      ∀ l ∈ H, ∀ p ∈ P, hits l p → l ∈ S := by
  classical
  let r (p : Pt) := (rank A p, rank B p)
  have hr : Set.InjOn r E := (rankPair_injOn hsep).mono hE
  let f (u v : Fin M) := ∑ l ∈ H, (visit r E l u v).card
  have hsum : ∑ u : Fin M, ∑ v : Fin M, f u v ≤ H.card * (M^2 + M*(A.card+B.card)) := by
    dsimp [f]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := H)]
    simpa using Finset.sum_le_sum (fun l (_ : l ∈ H) => visit_sum hM A B E l)
  have hc : H.card * (M^2 + M*(A.card+B.card)) ≤ M * (3*n^2) := calc
    _ ≤ n * (M*M + M*(n+n)) := Nat.mul_le_mul hH (Nat.add_le_add (le_of_eq (pow_two _))
      (Nat.mul_le_mul_left _ (Nat.add_le_add hA hB)))
    _ ≤ n * (M*n + M*(n+n)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hMn) _)
    _ = _ := by ring
  let _ : NeZero M := ⟨by omega⟩
  have hchoose : ∃ u v : Fin M, M * f u v ≤ 3*n^2 := by
    by_contra! hh
    have hi : ∑ u : Fin M, ∑ v : Fin M, 3*n^2 < ∑ u : Fin M, ∑ v : Fin M, M*f u v := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro u _
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hh _ _)
    simp [← Finset.mul_sum] at hi
    have := Nat.mul_le_mul_left M (hsum.trans hc)
    omega
  obtain ⟨u,v,hf⟩ := hchoose
  let g (p : Pt) := bins M u v (r p)
  let C := E.image g
  let P (i : ℕ×ℕ) := E.filter fun p => g p = i
  let S (i : ℕ×ℕ) := H.filter fun l => i ∈ visit r E l u v
  have hv : ∑ i ∈ C, (S i).card = f u v := by
    simp only [S, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hL
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext c
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    obtain ⟨p,hp,hg⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, hg⟩
  have hd' : ∑ i ∈ C, (P i).card = E.card := (Finset.card_eq_sum_card_fiberwise
    (f := g) (s := E) (t := C) (fun _ hp => Finset.mem_image_of_mem _ hp)).symm
  have hC := rankBin_cell_count E r hM hMn u v (fun p _ => And.intro
    ((Finset.card_filter_le A _).trans hA) ((Finset.card_filter_le B _).trans hB))
  obtain ⟨i,hi,hw,hv'⟩ := rankSelect_exists_cell C (fun i=> (P i).card) (fun i=> (S i).card)
    hM hMn (fun i _ => bins_preimage_card hM E r hr u v i) hC (by rwa [hv]) (by rwa [hd'])
  refine ⟨P i,Finset.filter_subset _ _, S i,Finset.filter_subset _ _,hw,hv',?_⟩
  intro l hl p hp hh
  obtain ⟨hpE,hpi⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hl, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE,hh⟩,hpi⟩⟩

end
end RankLoc
