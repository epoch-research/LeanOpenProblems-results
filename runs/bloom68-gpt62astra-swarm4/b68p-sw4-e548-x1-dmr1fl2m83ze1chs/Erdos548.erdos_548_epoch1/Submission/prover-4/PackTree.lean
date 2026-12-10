import Submission.PackBase
import Submission.PackCoupling
import Submission.PackLeaves
import Submission.PackMerge

/-!
# Positive mass on injective tree copies

The mass at order `r` is affine in `r`. The singleton and edge masses are
respectively the sum of the degrees plus one per vertex, and the sum of the
degrees. At larger orders the two-leaf subcoupling supplies the sum of the
masses at the two one-leaf deletions minus the mass at their common deletion.
Construct the laws for *all* induced subtrees at each order so that this common
deletion has the same previously chosen law on both sides.
-/

open SimpleGraph
namespace Erdos548.Pack

variable {V W : Type*} [Fintype V] [Fintype W] [LinearOrder V]

/-- The amount of tree-copy weight required on `r` positions. -/
noncomputable def mass (G : SimpleGraph W) (r : ℕ) : ℚ :=
  2 * (G.edgeSet.ncard : ℚ) + (2 - (r : ℚ)) * (Fintype.card W : ℚ)

private def Sound (T : SimpleGraph V) (G : SimpleGraph W) (z : W) (l : ℕ)
    (M : Finset V → (V → W) → ℚ) : Prop :=
  ∀ s : Finset V, 1 ≤ s.card → s.card ≤ l → (T.induce (s : Set V)).IsTree →
    LawOn T G s z (mass G s.card) (M s) ∧
    ∀ a, 2 ≤ s.card → Mark T s a → Cap z a (M s) (M (s.erase a))

private theorem sound_base (T : SimpleGraph V) (G : SimpleGraph W) (z : W) :
    Sound T G z 2 (baseLaw G z) := by
  intro s hp hle _
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with hs | hs
  · constructor
    · convert base_one T G z s hs using 2; norm_num [mass, hs]
    · intro _ h _; omega
  · constructor
    · simpa [mass, hs] using base_two T G z s hs
    · exact fun a _ hm => base_cap G z s hs hm.1.1

private theorem extend_one (T : SimpleGraph V) (G : SimpleGraph W) (z : W)
    (hd : 0 ≤ mass G (Fintype.card V)) {l : ℕ} (hl : 2 ≤ l)
    {M : Finset V → (V → W) → ℚ} (hM : Sound T G z l M)
    (s : Finset V) (hs : s.card = l + 1) (ht : (T.induce (s : Set V)).IsTree) :
    ∃ L, LawOn T G s z (mass G s.card) L ∧ ∀ i, Mark T s i → Cap z i L (M (s.erase i)) := by
  classical
  obtain ⟨a, ha, b, hb, hab, hn, hm, mb, ma, hta, htb, htu⟩ :=
    split_leaves T s ht (by omega)
  have ca : (s.erase a).card = l := by rw [Finset.card_erase_of_mem ha, hs]; omega
  have cb : (s.erase b).card = l := by rw [Finset.card_erase_of_mem hb, hs]; omega
  have cu : ((s.erase a).erase b).card + 1 = l := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), ca]; omega
  have comm : (s.erase b).erase a = (s.erase a).erase b := by
    ext i; simp only [Finset.mem_erase]; tauto
  obtain ⟨La, Ba⟩ := hM (s.erase a) (by omega) (by omega) hta
  obtain ⟨Lb, Bb⟩ := hM (s.erase b) (by omega) (by omega) htb
  have Lu := (hM ((s.erase a).erase b) (by omega) (by omega) htu).1
  have Cb := Bb a (by omega) ma
  rw [comm] at Cb
  have hnonneg : 0 ≤ mass G s.card := by
    have hsV : (s.card : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast s.card_le_univ
    unfold mass at hd ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hsV) (Nat.cast_nonneg (α := ℚ) (Fintype.card W))]
  have budget : mass G s.card ≤ mass G (s.erase a).card + mass G (s.erase b).card -
      mass G ((s.erase a).erase b).card := by
    have cc : (((s.erase a).erase b).card : ℚ) + 1 = (l : ℚ) := by exact_mod_cast cu
    rw [hs, ca, cb]
    unfold mass
    push_cast
    rw [← cc]
    ring_nf
    rfl
  obtain ⟨L, hL, cA, cB⟩ := merge T G z s ha hb hab hn coupling La Lb Lu
    (Ba b (by omega) mb) Cb hnonneg budget
  refine ⟨L, hL, fun i hi => ?_⟩
  rcases hm i hi with rfl | rfl
  · exact cA
  · exact cB

private theorem sound_succ (T : SimpleGraph V) (G : SimpleGraph W) (z : W)
    (hd : 0 ≤ mass G (Fintype.card V)) {l : ℕ} (hl : 2 ≤ l)
    {M : Finset V → (V → W) → ℚ} (hM : Sound T G z l M) :
    ∃ M', Sound T G z (l + 1) M' := by
  classical
  let M' (s : Finset V) := if h : s.card = l + 1 ∧ (T.induce (s : Set V)).IsTree then
    (extend_one T G z hd hl hM s h.1 h.2).choose else M s
  have same (s : Finset V) (hk : s.card ≤ l) : M' s = M s := by
    have : ¬ (s.card = l + 1 ∧ (T.induce (s : Set V)).IsTree) := fun h => by omega
    simp [M', this]
  refine ⟨M', ?_⟩
  intro s hpos hbound ht
  by_cases low : s.card ≤ l
  · rw [same s low]
    have H := hM s hpos low ht
    refine ⟨H.1, fun a hs hm => ?_⟩
    rw [same _ (le_trans (Finset.card_le_card (Finset.erase_subset _ _)) low)]
    exact H.2 a hs hm
  · have hsc : s.card = l + 1 := by omega
    have ht' := And.intro hsc ht
    have hcur : M' s = (extend_one T G z hd hl hM s hsc ht).choose := dif_pos ht'
    rw [hcur]
    have H := (extend_one T G z hd hl hM s hsc ht).choose_spec
    refine ⟨H.1, fun a _ hm => ?_⟩
    rw [same _ (by rw [Finset.card_erase_of_mem hm.1.1]; omega)]
    exact H.2 a hm

/-- Strictly positive final mass gives an injective homomorphism of the whole tree. -/
theorem contained_of_mass_pos (T : SimpleGraph V) (G : SimpleGraph W) (z : W)
    (hp : 1 ≤ Fintype.card V) (hd : 0 < mass G (Fintype.card V)) (ht : T.IsTree) :
    T.IsContained G := by
  classical
  have stages (t : ℕ) : ∃ M, Sound T G z (2 + t) M := by
    induction t with
    | zero => exact ⟨_, sound_base T G z⟩
    | succ t ih =>
      obtain ⟨M, hM⟩ := ih
      exact sound_succ T G z hd.le (Nat.le_add_right 2 t) hM
  obtain ⟨M, hM⟩ := stages (Fintype.card V)
  let s : Finset V := Finset.univ
  have hs : s.card = Fintype.card V := Finset.card_univ
  have ht' : (T.induce (s : Set V)).IsTree := by
    change (T.induce ((Finset.univ : Finset V) : Set V)).IsTree
    rw [Finset.coe_univ]; exact T.induceUnivIso.isTree_iff.mpr ht
  have law := (hM s (by omega) (by omega) ht').1
  obtain ⟨f, hf⟩ : ∃ f, M s f ≠ 0 := by
    by_contra! hz
    have eq := law.2.2
    rw [Finset.sum_eq_zero fun f _ => hz f, hs] at eq
    linarith
  have fit := law.2.1 f hf
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro a b he
    exact fit.2.2 a (Finset.mem_univ _) b (Finset.mem_univ _) he
  · intro a b he
    exact fit.2.1 (Finset.mem_univ _) (Finset.mem_univ _) he

end Erdos548.Pack
