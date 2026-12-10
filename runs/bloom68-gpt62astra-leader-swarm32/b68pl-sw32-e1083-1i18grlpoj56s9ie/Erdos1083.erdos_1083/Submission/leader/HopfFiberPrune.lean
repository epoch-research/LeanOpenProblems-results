import Submission.HopfFiberAmbient
import Submission.HopfCover

/-! # Removing all projective-line-concentrated points on a unit three-sphere -/
namespace Erdos1083.HopfFiberMass

open Matrix Hopf4

private noncomputable def signPair (v : V 3) : Finset (V 3) := {v, -v}

private lemma signPair_eq (v w : V 3) : signPair v = signPair w ↔ SamePole v w := by
  classical
  constructor
  · intro e
    have hv : v ∈ signPair w := e ▸ (by simp [signPair] : v ∈ signPair v)
    simpa [SamePole,signPair] using hv
  · intro e; rcases e with rfl | rfl
    · rfl
    · ext i; simp [signPair,or_comm]

/-- Cover a finite exceptional family by a bounded number of coherent Hopf fibrations
and add their masses. `hclass` is the geometric input from the two-circle theorem:
if both planes are rich then their cross Gram matrix is singular or is a similarity. -/
theorem mass_of_exceptional (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (W : Finset Frame) (hclass : ∀ i ∈ W, ∀ j ∈ W, Similar (proj i j) ∨ (proj i j).det = 0)
    {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    m^2 * (footprint P W).card ≤ 48*(massConstant*S.card^3) := by
  classical
  let vec := fun F : Frame ↦ WithLp.toLp 2 F.pl
  have hi (F G : Frame) : inner ℝ (vec F) (vec G) = F.pl ⬝ᵥ G.pl := inner_eq_dot _ _
  obtain ⟨T,_,h6,_,_,hcover⟩ := HopfCover.exists_matching W (fun F ↦ signPair F.u)
    (fun F ↦ signPair F.v) vec (fun i _ ↦ by
      have h := hi i i; rw [real_inner_self_eq_norm_sq,i.pl_dot_self] at h
      nlinarith [norm_nonneg (vec i)]) (by
    intro i hiw j hjw hL hR
    rw [hi,pl_dot_eq_det]
    rcases hclass i hiw j hjw with h | h
    · rcases (similar_iff_shared_pole _ _).mp h with hu | hv
      · exact False.elim (hL ((signPair_eq _ _).mpr hu))
      · exact False.elim (hR ((signPair_eq _ _).mpr hv))
    · exact h)
  have h6' : T.card ≤ 6 := by simpa using h6
  let layer := fun (l : Bool) (j : Frame) ↦ W.filter fun i ↦ SamePole (commonPole l i) (commonPole l j)
  let piece := fun j ↦ footprint P (layer true j) ∪ footprint P (layer false j)
  have hsub : footprint P W ⊆ T.biUnion piece := by
    intro x hx
    obtain ⟨i,hiW,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,he | he⟩ := hcover i hiW
    · refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_left _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hiW,(signPair_eq _ _).mp he⟩,hx⟩
    · refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_right _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hiW,(signPair_eq _ _).mp he⟩,hx⟩
  have hmLayer l j : m^2*(footprint P (layer l j)).card ≤ 4*(massConstant*S.card^3) := by
    refine one_family_mass hPP hPin P hP S hS l _ (commonPole l j) ?_ hm ?_
    · intro i hiW; exact (Finset.mem_filter.mp hiW).2
    · intro i hiW; exact hW i (Finset.mem_filter.mp hiW).1
  calc
    m^2 * (footprint P W).card ≤ m^2 * (∑ j ∈ T, (piece j).card) :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ j ∈ T, m^2 * (piece j).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ T, 8*(massConstant*S.card^3) := by
      apply Finset.sum_le_sum
      intro j _
      have e := Nat.mul_le_mul_left (m^2) (Finset.card_union_le (footprint P (layer true j))
        (footprint P (layer false j)))
      rw [mul_add] at e
      exact e.trans (by linarith [hmLayer true j,hmLayer false j])
    _ ≤ 48*(massConstant*S.card^3) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      nlinarith [Nat.mul_le_mul_right (8*(massConstant*S.card^3)) h6']

/-- Remove all points on `m`-rich great circles. The hypothesis classifies any rich
pair of plane frames. It suffices to test finitely many of those frames, selecting
one witness for each removal. No compactness/discretization hypothesis on frames. -/
theorem prune (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    {m : ℕ} (hm : 128 ≤ m)
    (hclass : ∀ F G : Frame, m ≤ (bag P F).card → m ≤ (bag P G).card →
      Similar (proj F G) ∨ (proj F G).det = 0) :
    ∃ T ⊆ P, m^2 * (P.card - T.card) ≤ 48*(massConstant*S.card^3) ∧
      ∀ F : Frame, (bag T F).card < m := by
  classical
  let bad := P.filter fun x ↦ ∃ F : Frame, m ≤ (bag P F).card ∧ x ∈ bag P F
  have he (x : bad) : ∃ F : Frame, m ≤ (bag P F).card ∧ x.val ∈ bag P F :=
    (Finset.mem_filter.mp x.property).2
  choose chooseFrame hr hf using he
  let W := bad.attach.image chooseFrame
  have hW (j) (hj : j ∈ W) : m ≤ (bag P j).card := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj; exact hr x
  have hs := mass_of_exceptional hPP hPin P hP S hS W (fun i hi j hj ↦ hclass i j (hW _ hi) (hW _ hj)) hm hW
  have hsub : bad ⊆ footprint P W := by
    intro x hx
    let i : bad := ⟨x,hx⟩
    exact Finset.mem_biUnion.mpr ⟨chooseFrame i,Finset.mem_image_of_mem _ (Finset.mem_attach _ i),hf i⟩
  refine ⟨P \ bad,Finset.sdiff_subset,?_,?_⟩
  · have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P : bad ⊆ P)
    change (P\bad).card + bad.card = P.card at hc
    rw [show P.card - (P\bad).card = bad.card by omega]
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hs
  · intro F; by_contra! hn
    have grow : bag (P\bad) F ⊆ bag P F := by
      intro x hx
      obtain ⟨hc, h⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1,h⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((show 0 < m by omega).trans_le hn)
    obtain ⟨hc,_⟩ := Finset.mem_filter.mp hx
    have hxP := (Finset.mem_sdiff.mp hc).1
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr
      ⟨hxP,F,hn.trans (Finset.card_mono grow),grow hx⟩)

end Erdos1083.HopfFiberMass
