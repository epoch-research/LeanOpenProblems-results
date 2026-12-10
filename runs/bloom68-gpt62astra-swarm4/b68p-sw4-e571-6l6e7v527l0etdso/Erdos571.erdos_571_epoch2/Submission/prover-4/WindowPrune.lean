import Submission.WindowRectangle

/-! Prune bounded subwalk multiplicities one length at a time. -/

namespace Erdos571.Anchor.Window
open Finset
universe u
variable {V : Type u}

lemma windows_mono {m s j : ℕ} {P Q : Finset (Seq V m)} (hPQ : Q ⊆ P) (hs : s+j ≤ m) (x y : V) :
    windows Q s j hs x y ⊆ windows P s j hs x y := by
  intro q hq
  have a := mem_windows.mp hq
  obtain ⟨p,hp,ep⟩ := mem_segs.mp a.1
  exact mem_windows.mpr ⟨mem_segs.mpr ⟨p,hPQ hp,ep⟩,a.2⟩

lemma windows_one {m : ℕ} (P : Finset (Seq V m)) : LightWindows P 1 1 := by
  intro s l hs hl h1 x y
  have e : l=1 := by omega
  subst l
  apply card_le_one.mpr
  intro q hq r hr
  funext i; fin_cases i
  · exact (mem_windows.mp hq).2.1.trans (mem_windows.mp hr).2.1.symm
  · exact (mem_windows.mp hq).2.2.trans (mem_windows.mp hr).2.2.symm

def cropSize (c m : ℕ) := 2*c*(m+1)
def boundSize (B j M : ℕ) := max B ((j+1)*M*(B*B))

/-- Single pruning round. Either at least half of `P` can be kept with all
windows up to length `j` bounded, or the desired mass-rich rectangle exists.
Crucially the constant `fanCost` uses `B` (the *previous* bound), not `M`. -/
theorem crop_or_rectangle [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : 0 < D) (hdeg : ∀ v, G.degree v ≤ D)
    {m j B c h M : ℕ} (hj : 2 ≤ j) (hB : 0 < B) (hc : 0 < c)
    (hlo : ∀ v, 4*(cropSize c m*B)*(h+1) ≤ G.degree v)
    (P : Finset (Seq V m)) (pw : ∀ p ∈ P, Walking G p) (pi : ∀ p ∈ P, Function.Injective p)
    (short : LightWindows P (j-1) B) (mass : Fintype.card V * D^m ≤ c*P.card) :
    (∃ Q ⊆ P, P.card ≤ 2*Q.card ∧ LightWindows Q j (boundSize B j M)) ∨
      Rectangle G j h M (fanCost (cropSize c m*B) h) D := by
  classical
  let L := boundSize B j M
  let bad (s : ℕ) := if hs : s+j ≤ m then P.filter (fun p ↦ L <
    (windows P s j hs (cutSeq p s j hs 0) (cutSeq p s j hs (Fin.last j))).card) else ∅
  let A := (range (m+1)).biUnion bad
  have sub : A ⊆ P := by
    apply biUnion_subset.mpr; intro i _
    dsimp only [bad]; split <;> simp
  let Q := P \ A
  have sq : Q ⊆ P := sdiff_subset
  by_cases hq : P.card ≤ 2*Q.card
  · left; refine ⟨Q,sq,hq,?_⟩
    intro s l hs hl hlj x y
    by_cases he : l=j
    · subst l
      by_contra! too
      obtain ⟨q,hq'⟩ := card_pos.mp (show 0 < (windows Q s j hs x y).card by omega)
      have hqw := mem_windows.mp hq'
      obtain ⟨p,hp,ep⟩ := mem_segs.mp hqw.1
      have hbad : p ∈ bad s := by
        dsimp only [bad]; rw [dif_pos hs]; apply mem_filter.mpr ⟨sq hp,?_⟩
        rw [ep,hqw.2.1,hqw.2.2]
        exact too.trans_le (card_le_card (windows_mono sq hs x y))
      exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨s,mem_range.mpr (by omega),hbad⟩)
    · exact (card_le_card (windows_mono sq hs x y)).trans
        ((short s l hs hl (by omega) x y).trans (le_max_left ..))
  · right
    obtain ⟨s,_,hmax⟩ := exists_max_image (range (m+1)) (fun s ↦ (bad s).card)
      ⟨0,mem_range.mpr (by omega)⟩
    have aB : A.card ≤ (m+1)*(bad s).card := by
      simpa only [card_range,A] using card_biUnion_le_card_mul (range (m+1)) bad _ hmax
    have pA : Q.card + A.card=P.card := card_sdiff_add_card_eq_card sub
    have hbig : Fintype.card V * D^m ≤ cropSize c m * (bad s).card := by
      calc
        _ ≤ c*P.card := mass
        _ ≤ c*(2*((m+1)*(bad s).card)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by dsimp [cropSize]; ring
    have hs : s+j ≤ m := by
      by_contra hn; have eq : bad s=∅ := by simp [bad,hn]
      simp only [eq, card_empty, mul_zero] at hbig
      exact Nat.not_le_of_gt (by positivity) hbig
    let T := segs (bad s) s j hs
    have bs : bad s ⊆ P := by dsimp only [bad]; rw [dif_pos hs]; exact filter_subset _ _
    have bound := segment_bound D hD hdeg (bad s) (fun p hp ↦ pw _ (bs hp)) s j hs
    let W (v : V) := T.filter (fun q ↦ q ⟨1,by omega⟩=v)
    obtain ⟨z,_,hz⟩ := exists_max_image (univ (α := V)) (fun v ↦ (W v).card) univ_nonempty
    have tbound : T.card ≤ Fintype.card V * (W z).card := by
      rw [card_eq_sum_card_fiberwise (s := T) (t := univ (α := V)) (f := fun q ↦ q ⟨1,by omega⟩) (by simp)]
      exact (sum_le_sum hz).trans_eq (by simp)
    have tW : W z ⊆ segs P s j hs := by
      intro q hq; obtain ⟨p,hp,eq⟩ := mem_segs.mp (mem_filter.mp hq).1
      exact mem_segs.mpr ⟨p,bs hp,eq⟩
    apply rectangle_at G hD hdeg hj hs (by dsimp [cropSize]; positivity) hB P pw short
      (W z) tW z (fun q h ↦ (mem_filter.mp h).2) _ _ (hlo z)
    · intro q hq
      obtain ⟨p,hp,ep⟩ := mem_segs.mp (mem_filter.mp hq).1
      have ht : L < (windows P s j hs (q 0) (q (Fin.last j))).card := by
        dsimp only [bad] at hp; rw [dif_pos hs] at hp
        simpa only [ep] using (mem_filter.mp hp).2
      exact many_windows_rich pw pi hs short ((le_max_right ..).trans_lt ht)
    · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hD (n := m-j))
      calc
        _ = Fintype.card V * D^m := by rw [mul_assoc,←pow_add, Nat.add_sub_of_le (by omega : j ≤ m)]
        _ ≤ cropSize c m * (bad s).card := hbig
        _ ≤ cropSize c m * ((Fintype.card V*(W z).card)*D^(m-j)) :=
          Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ tbound))
        _ = _ := by ring

end Erdos571.Anchor.Window
