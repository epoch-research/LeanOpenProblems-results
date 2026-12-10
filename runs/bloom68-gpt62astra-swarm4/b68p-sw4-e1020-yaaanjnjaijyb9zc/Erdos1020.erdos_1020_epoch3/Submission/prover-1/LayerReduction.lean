import Submission.Trace
import Submission.Profile
import Submission.Interpolate

/-!
# Reduction to two consecutive layers

A size--link tradeoff on just the `r`-th and `(r-1)`-st layers of a fixed `(r*k-1)`-set suffices
for the entire Erdős matching conjecture. The hypothesis `TwoLayer` below is the only unsolved
inequality used by the reduction. The induction on the rank combines Kruskal--Katona-based
normalized upper-shadow growth with an affine interpolation between the clique and the star.
-/

namespace Erdos1020.LayerReduction
open Finset Shifts Trace Interpolate
open scoped FinsetFamily

/-- Two-level tradeoff on the critical prefix. `R` holds the admissible `r`-sets and `A` the
admissible `(r-1)`-sets, all of whose one-point extensions are in `R`. -/
def TwoLayer (r k : ℕ) : Prop :=
  ∀ A R : Finset (Finset (Fin (r*k-1))), (A : Set (Finset (Fin (r*k-1)))).Sized (r-1) →
    (R : Set (Finset (Fin (r*k-1)))).Sized r → ∂⁺ A ⊆ R → ¬ HasMatching (A ∪ R) k →
    ((r*k-1) - (k-1)).choose r * A.card ≤
      ((r*k-1).choose r - R.card) * B (r*k-1) (k-1) (r-1)

private lemma singleton_size {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hu : (F : Set (Finset (Fin n))).Sized 1) (hno : ¬HasMatching F k) : F.card < k := by
  by_contra! h
  obtain ⟨M,hM,hc⟩ := F.exists_subset_card_eq h
  apply hno
  refine ⟨M,hM,hc,?_⟩
  intro a ha b hb hne
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hu (hM ha))
  obtain ⟨y,rfl⟩ := card_eq_one.mp (hu (hM hb))
  change Disjoint ({x} : Finset (Fin n)) {y}
  simp only [Finset.disjoint_singleton_left, mem_singleton]
  exact fun hh ↦ hne (hh ▸ rfl)

private lemma no_empty_trace {r k n : ℕ} {F : Finset (Finset (Fin n))} (hr : 2 ≤ r)
    (hk : 2 ≤ k) (hn : r*k-1 ≤ n) (hs : LeftShifted F) (hu : (F : Set (Finset (Fin n))).Sized r)
    (hno : ¬HasMatching F k) : ∅ ∉ trace F hn := by
  intro h0
  have hs1 (x : Fin (r*k-1)) : {x} ∈ layer (trace F hn) 1 := by
    apply mem_layer.mpr; constructor
    · simpa using insert_mem_trace hn hs hu h0 (by simpa using (by omega : 0 < r)) (i:=x) (by simp)
    · simp
  have hop := singleton_size (layer_sized (trace F hn) 1) (not_hasMatching_layer_trace hn hs hu hno 1)
  have hle : (univ.image (fun x : Fin (r*k-1) ↦ ({x} : Finset _))).card ≤
      (layer (trace F hn) 1).card := card_le_card (fun a ha ↦ by
        obtain ⟨x,-,rfl⟩ := mem_image.mp ha; exact hs1 x)
  rw [card_image_of_injective _ (fun _ _ h ↦ singleton_injective h), card_univ, Fintype.card_fin] at hle
  have hj := Nat.mul_le_mul_right k hr
  omega

/-- The two-layer tradeoff in ranks `2..r` implies every matching-free cardinality bound
in rank `r`, for all ground-set sizes in the nontrivial range. -/
theorem upper_of_twoLayer {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hP : ∀ d, 2 ≤ d → d ≤ r → TwoLayer d k)
    {n : ℕ} (hn : r*k-1 ≤ n) {F : Finset (Finset (Fin n))}
    (hu : (F : Set (Finset (Fin n))).Sized r) (hno : ¬HasMatching F k) :
    F.card ≤ max ((r*k-1).choose r) (B n (k-1) r) := by
  classical
  induction r using Nat.strong_induction_on generalizing n F with
  | h r ih =>
    rcases Nat.eq_or_lt_of_le hr with heq | hr2
    · subst r
      have := singleton_size hu hno
      exact le_max_of_le_left (by simpa using (show F.card ≤ k-1 by omega))
    obtain ⟨G,hcard,hG,hnoG,hshift⟩ := exists_leftShifted F hu hno
    rw [←hcard]
    let m := r*k-1
    let T := trace G hn
    let L := layer T
    let f := fun d ↦ (L d).card
    have hrkpos : 0 < r*k := Nat.mul_pos (by omega) (by omega)
    have hr' : r ≤ m := by dsimp [m]; nlinarith [Nat.mul_le_mul_left r hk, Nat.sub_add_cancel hrkpos]
    have hk' : k ≤ m := by dsimp [m]; nlinarith [Nat.mul_le_mul_right k hr2, Nat.sub_add_cancel hrkpos]
    have hcap (d : ℕ) (hd : 1 ≤ d) (hdr : d < r) : f d ≤ B m (k-1) d := by
      have hh := ih d hdr hd (fun i hi hir ↦ hP i hi (hir.trans hdr.le))
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right k hdr.le) 1)
        (F:=L d) (layer_sized _ _) (not_hasMatching_layer_trace hn hshift hG hnoG d)
      exact hh.trans (max_le (choose_le_B hd hdr hk) le_rfl)
    have hstep (d : ℕ) (hd : 1 ≤ d) (hdr : d < r-1) : f d * B m (k-1) (d+1) ≤
        f (d+1) * B m (k-1) d := by
      have hd' : d < r := by omega
      have hh := Profile.upperShadow_profile (L d) hd (by omega : d+1 ≤ m)
        (by omega : 1 ≤ k-1) (by omega : k-1 ≤ m) (layer_sized _ _) (hcap d hd hd')
      exact hh.trans (Nat.mul_le_mul_right _ (card_le_card (upShadow_layer_subset hn hshift hG hd')))
    have hf0 : f 0 = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ht,he⟩ := mem_layer.mp ha
      exact no_empty_trace hr2 hk hn hshift hG hnoG (card_eq_zero.mp he ▸ ht)
    have hun : L (r-1) ∪ L r ⊆ T := union_subset (layer_subset _ _) (layer_subset _ _)
    have hm' : ¬HasMatching (L (r-1) ∪ L r) k := fun ⟨M,hM,hc,hd⟩ ↦
      not_hasMatching_trace hn hshift hG hnoG ⟨M,hM.trans hun,hc,hd⟩
    have hup := upShadow_layer_subset hn hshift hG (d:=r-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at hup
    have hP' := hP r hr2 le_rfl (L (r-1)) (L r) (layer_sized _ _) (layer_sized _ _)
      hup hm'
    have hfr : f r ≤ m.choose r := by
      calc
        f r ≤ (univ.powersetCard r : Finset (Finset (Fin m))).card :=
          card_le_card (fun a ha ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_layer.mp ha).2⟩)
        _ = _ := by simp
    exact (card_le_sum_layers hn hG).trans (interpolate f hr2 hk hn hf0 hcap hstep hP' hfr)

end Erdos1020.LayerReduction
