import Submission.HeavyLocate
import Submission.Admiss
import Submission.CleanLoss

/-!
# Discarding the paths with heavy subsegments

Uniform thresholds are chosen one length at a time.  At the next length we count
admissible paths, all of whose proper segments belong to a previously accepted
family.  A prolific endpoint pair is rich by disjoint packing.  If too many
paths have such a pair then the neighborhood rectangle supplies a forbidden
routed complete bipartite graph.  The remaining endpoint fibers are bounded.
-/

namespace E571
open Finset

/-- The uniform forcing statement supplied by the two-apex heavy embedding lemma. -/
def HeavyGadget (k m : ℕ) : Prop :=
  ∃ s : ℕ, ∀ C : ℕ, ∃ M : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j D : ℕ) (w : V) (X Y : Finset V),
    2 ≤ j → j ≤ k → 1 ≤ D → (∀ v, G.degree v ≤ D) → s ≤ X.card →
    (∀ x ∈ X, G.Adj w x) → D^(j-1) ≤ C * Y.card →
    (∀ x ∈ X, ∀ y ∈ Y, RichPair G j M x y) →
    Nonempty (Routed G k (fun (_ _ : Fin m) => True))

open Classical in
private theorem uniform_truncate (k m W F j : ℕ) (hj : 0 < j) (hjk : j ≤ k)
    (hg : HeavyGadget k m) : ∃ F' D0 : ℕ, F ≤ F' ∧ ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), D0 ≤ D → (∀ v, G.degree v ≤ D) →
    ¬ Nonempty (Routed G k (fun (_ _ : Fin m) => True)) → ∀ A : Finset (PFrame V j),
    (∀ p ∈ A, IsSP G p) → (∀ a l, ∀ (hh : a+l≤j), 0<l → l<j → ∀ x y,
      (fib (A.image (seg a l hh)) x y).card ≤ F) →
    ∃ T : Finset (PFrame V j), T ⊆ A ∧ (∀ x y, (fib T x y).card ≤ F') ∧
      (A \ T).card * W ≤ Fintype.card V * D^j := by
  classical
  by_cases h : j=1
  · subst j
    refine ⟨F+1, 1, by omega, fun G _ D _ _ _ A _ _ => ?_⟩
    exact ⟨A, Subset.rfl, fun x y => (fib_one_le A x y).trans (by omega), by simp⟩
  have hj2 : 2 ≤ j := by omega
  obtain ⟨s, hs⟩ := hg
  obtain ⟨C, D0, hloc⟩ := locate_rich s W F
  obtain ⟨M, hM⟩ := hs C
  refine ⟨F + (j+1)^2 * F^2 * M, D0+1, by omega, fun G _ D hD hd hno A hsp hseg => ?_⟩
  obtain ⟨T, hTA, hthin, hrich, hsuf⟩ := truncate_paths (M := M) hj2 A hsp hseg
  refine ⟨T, hTA, fun x y => (hthin x y).trans (Nat.le_add_left ..), ?_⟩
  by_contra! hbad
  obtain ⟨w, X, Y, hX, hw, hY, hr⟩ := hloc G (by omega) (by omega) hj2 hd _ hrich hsuf hbad
  exact hno (hM G j D w X Y hj2 hjk (by omega) hd hX hw hY hr)

open Classical in
/-- The finite accepted path families up through `j` need not be defined by a recursion in the
host. We carry them explicitly so that the constants in the induction are independent of it. -/
private theorem clean_aux (k m : ℕ) (hg : HeavyGadget k m) (j W : ℕ) (hj : j≤k) :
    ∃ F D0 : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), D0 ≤ D → (∀ v, G.degree v ≤ D) →
    ¬ Nonempty (Routed G k (fun (_ _ : Fin m) => True)) →
    ∃ (S : Finset (PFrame V (k+2))) (P : (l : ℕ) → Finset (PFrame V l)),
    (∀ p ∈ S, IsSP G p) ∧ (((univ : Finset _).filter (IsSP G)) \ S).card * W ≤ Fintype.card V * D^(k+2) ∧
    (∀ l, 0<l → l≤j → ∀ x y, (fib (P l) x y).card ≤ F) ∧
    ∀ p ∈ S, ∀ a l, ∀ (h : a+l≤k+2), 0<l → l≤j → seg a l h p ∈ P l := by
  classical
  induction j generalizing W with
  | zero =>
    refine ⟨1, 1, fun G _ D _ _ _ => ?_⟩
    exact ⟨univ.filter (IsSP G), fun _ => ∅, fun _ hp => (mem_filter.mp hp).2,
      by simp, fun _ hp hl => by omega, fun _ _ _ _ _ hp hl => by omega⟩
  | succ j ih =>
    obtain ⟨F, D1, hind⟩ := ih (2*W) (by omega)
    obtain ⟨F', D2, hFF, hcut⟩ := uniform_truncate k m (2*W*(k+2+1)) F (j+1) (by omega) hj hg
    refine ⟨F', D1+D2, ?_⟩
    intro V _ G _ D hD hd hno
    obtain ⟨S, P, hsp, hsmall, hthin, hgood⟩ := hind G D (by omega) hd hno
    let A : Finset (PFrame V (j+1)) := univ.filter (fun p => IsSP G p ∧
      ∀ a l, ∀(h:a+l≤j+1), 0<l → l≤j → seg a l h p ∈ P l)
    have hA (p : PFrame V (j+1)) (hp : p∈A) := (mem_filter.mp hp).2
    obtain ⟨T, _, hTthin, hTsmall⟩ := hcut G D (by omega) hd hno A
      (fun p hp => (hA p hp).1) (fun a l h h0 hl x y => by
        refine (Finset.card_le_card (fib_mono (t := P l) ?_)).trans (hthin l h0 (by omega) x y)
        intro q hq
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
        exact (hA _ hr).2 a l h h0 (by omega))
    let bad : Finset (PFrame V (k+2)) := S.filter (fun p => ∃ (a:ℕ) (h:a+(j+1)≤k+2), seg a (j+1) h p ∈ A \ T)
    have hb := dirty_loss_le G hd (show j+1≤k+2 by omega) S hsp _ hTsmall
    change bad.card * (2*W*(k+2+1)) ≤ _ at hb
    have hb2 : bad.card * (2*W) ≤ Fintype.card V * D^(k+2) := by
      apply Nat.le_of_mul_le_mul_left (c := k+2+1) _ (by omega)
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hb
    refine ⟨S \ bad, Function.update P (j+1) T, fun p hp => hsp p (mem_sdiff.mp hp).1, ?_, ?_, ?_⟩
    · let U : Finset (PFrame V (k+2)) := univ.filter (IsSP G)
      have hsub : U \ (S \ bad) ⊆ (U \ S) ∪ bad := by
        intro p hp; simp only [mem_sdiff, mem_union] at *; tauto
      refine (Nat.mul_le_mul_right W ((Finset.card_le_card hsub).trans (card_union_le ..))).trans ?_
      change ((U \ S).card + bad.card) * W ≤ _
      change (U \ S).card * (2*W) ≤ Fintype.card V * D^(k+2) at hsmall
      rw [show (2*W) = W+W by omega, Nat.mul_add] at hsmall hb2
      rw [Nat.add_mul]
      omega
    · intro l h0 hl x y
      by_cases he : l=j+1
      · subst l; simpa using hTthin x y
      rw [Function.update_of_ne he]; exact (hthin l h0 (by omega) x y).trans hFF
    · intro p hp a l h h0 hl
      obtain ⟨hp, hpb⟩ := mem_sdiff.mp hp
      by_cases he : l=j+1
      · subst l
        rw [Function.update_self]
        by_contra hT
        apply hpb
        refine mem_filter.mpr ⟨hp, a, h, mem_sdiff.mpr ⟨?_, hT⟩⟩
        apply mem_filter.mpr
        refine ⟨mem_univ _, (hsp p hp).seg a (j+1) h, ?_⟩
        intro b l hs h0 hl
        rw [seg_seg]
        exact hgood p hp (a+b) l (by omega) h0 hl
      rw [Function.update_of_ne he]
      exact hgood p hp a l h h0 (by omega)

open Classical in
/-- After discarding a small proportion of all candidate paths, their subsegments have
uniformly bounded multiplicities between every pair of endpoints. -/
theorem clean_paths (k m W : ℕ) (hg : HeavyGadget k m) : ∃ F D0 : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), D0 ≤ D → (∀ v, G.degree v ≤ D) →
    ¬ Nonempty (Routed G k (fun (_ _ : Fin m) => True)) →
    ∃ S : Finset (PFrame V (k+2)), (∀p∈S, IsSP G p) ∧
    (((univ : Finset _).filter (IsSP G)) \ S).card * W ≤ Fintype.card V * D^(k+2) ∧
    ∀ a l, ∀(h:a+l≤k+2), 0<l → l≤k → ∀ x y, (fib (S.image (seg a l h)) x y).card ≤ F := by
  classical
  obtain ⟨F, D0, hc⟩ := clean_aux k m hg k W (by omega)
  refine ⟨F, D0, fun G _ D hD hd hno => ?_⟩
  obtain ⟨S, P, hsp, hsmall, hthin, hgood⟩ := hc G D hD hd hno
  refine ⟨S, hsp, hsmall, fun a l h h0 hk x y => ?_⟩
  refine (Finset.card_le_card (fib_mono (t := P l) ?_)).trans (hthin l h0 hk x y)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact hgood q hq a l h h0 hk

end E571
