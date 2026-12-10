import Submission.Upper.MomWalks

/-! For one fixed window, count its possible walks by the moment, and each
of its two extensions by the maximum degree. All estimates are integral. -/
namespace TuranLift.GoodProof
open Finset Function MomProof

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- All oriented walks whose endpoint pair carries more than `M` walks. -/
private noncomputable def heavy (l M : ℕ) : Finset (Word V l) := by
  classical
  exact (univ.filter fun xy : V × V => M < count G l xy.1 xy.2).biUnion
    (fun xy => walks G l xy.1 xy.2)

private theorem mem_heavy {l M : ℕ} {q : Word V l} (hq : WalkOK G q)
    (hm : M < count G l (q 0) (q (Fin.last l))) : q ∈ heavy G l M := by
  classical
  exact mem_biUnion.mpr ⟨(q 0, q (Fin.last l)), mem_filter.mpr ⟨mem_univ _, hm⟩,
    mem_walks_iff.mpr ⟨hq, rfl, rfl⟩⟩

private theorem heavy_le (l M : ℕ) : M * (heavy G l M).card ≤ mom G l := by
  classical
  let f (xy : V × V) := count G l xy.1 xy.2
  let T := univ.filter fun xy => M < f xy
  calc
    M * (heavy G l M).card ≤ M * ∑ xy ∈ T, f xy := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ xy ∈ T, M * f xy := mul_sum ..
    _ ≤ ∑ xy ∈ T, (f xy)^2 := sum_le_sum fun xy hxy => by
      rw [sq]; exact Nat.mul_le_mul_right _ (le_of_lt (mem_filter.mp hxy).2)
    _ ≤ ∑ xy : V × V, (f xy)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = mom G l := by rw [Fintype.sum_prod_type]; rfl

/-- Walks starting at one specified vertex. -/
private noncomputable def starting (l : ℕ) (x : V) : Finset (Word V l) := by
  classical exact univ.biUnion (walks G l x)

private theorem mem_starting {l : ℕ} {q : Word V l} {x : V} (hq : WalkOK G q) (hx : q 0 = x) :
    q ∈ starting G l x := by
  classical exact mem_biUnion.mpr ⟨q (Fin.last l), mem_univ _, mem_walks_iff.mpr ⟨hq,hx,rfl⟩⟩

private theorem row_le [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (l : ℕ) (x : V) : ∑ y, count G l x y ≤ D^l := by
  classical
  induction l generalizing x with
  | zero => simp [count_zero]
  | succ l ih =>
    have hdeg : (∑ z, count G 1 x z) = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
      simp only [count_one]
    calc
      ∑ y, count G (l+1) x y = ∑ z, count G 1 x z * ∑ y, count G l z y := by
        simp only [show l+1=1+l by omega, count_add G 1 l, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ z, count G 1 x z * D^l := sum_le_sum fun z _ => Nat.mul_le_mul_left _ (ih z)
      _ = G.degree x * D^l := by rw [← sum_mul, hdeg]
      _ ≤ D^(l+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hD x)

private theorem starting_le [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (l : ℕ) (x : V) : (starting G l x).card ≤ D^l := by
  classical exact (card_biUnion_le ..).trans (row_le G hD l x)

/-- The fiber of restriction to a segment has at most `D^(n-l)` members:
the reversed prefix starts at its first vertex and the suffix at its last. -/
private theorem extensions_le [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {n s l : ℕ} (hs : s+l ≤ n) (S : Finset (Word V n)) (A : Finset (Word V l))
    (hS : ∀ p ∈ S, WalkOK G p ∧ seg p s l hs ∈ A) : S.card ≤ D^(n-l) * A.card := by
  classical
  let mid (p : Word V n) := seg p s l hs
  let front (p : Word V n) := seg p 0 s (by omega)
  let back (p : Word V n) := seg p (s+l) (n-(s+l)) (by omega)
  refine card_le_mul_card_image_of_maps_to (f := mid) (fun p hp => (hS p hp).2) _ ?_
  intro m _
  let R := starting G s (m 0) ×ˢ starting G (n-(s+l)) (m (Fin.last l))
  have hc : (S.filter fun p => mid p = m).card ≤ R.card := by
    apply card_le_card_of_injOn (fun p => (MomProof.flip (front p), back p))
    · intro p hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      have hw := (hS p hp).1
      apply mem_product.mpr
      rw [← e]
      constructor
      · apply mem_starting G (flip_ok (seg_ok p hw 0 s (by omega)))
        simp [mid, flip_zero, seg]
      · apply mem_starting G (seg_ok p hw (s+l) (n-(s+l)) (by omega))
        simp [mid, seg]
    · intro p hp q hq e
      have ef : front p = front q := by simpa only [MomProof.flip_flip] using congrArg MomProof.flip (congrArg Prod.fst e)
      have em : mid p = mid q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      have eb : back p = back q := congrArg Prod.snd e
      apply word_ext
      intro t ht
      by_cases hf : t ≤ s
      · simpa only [front, get_seg, Nat.zero_add] using congrArg (fun w : Word V s => get w t hf) ef
      · by_cases hm : t ≤ s+l
        · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ t)
          exact congrArg (fun w : Word V l => get w u (by omega)) em
        · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s+l ≤ t)
          exact congrArg (fun w : Word V (n-(s+l)) => get w u (by omega)) eb
  calc
    _ ≤ R.card := hc
    _ = _ := card_product ..
    _ ≤ D^s * D^(n-(s+l)) := Nat.mul_le_mul (starting_le G hD ..) (starting_le G hD ..)
    _ = _ := by rw [← pow_add, show s+(n-(s+l)) = n-l by omega]

/-- Cross-multiplied upper bound for paths with one specified overfull window.
Simplicity is not required by this upper bound. -/
theorem window_le [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {n M : ℕ} (i j : Fin (n+1)) (hij : i ≤ j) (S : Finset (Word V n))
    (hS : ∀ p ∈ S, WalkOK G p ∧ M < (walks G (j.val-i.val) (p i) (p j)).card) :
    M * S.card ≤ mom G (j.val-i.val) * D^(n-(j.val-i.val)) := by
  classical
  let l := j.val-i.val
  have e : i.val+l = j.val := by have : i.val ≤ j.val := hij; dsimp [l]; omega
  have hs : i.val+l ≤ n := by omega
  have hext := extensions_le G hD hs S (heavy G l M) fun p hp => by
    obtain ⟨hw,hbig⟩ := hS p hp
    refine ⟨hw, mem_heavy G (seg_ok p hw i.val l hs) ?_⟩
    simpa only [seg, Fin.val_zero, Nat.add_zero, Fin.val_last, e, MomProof.get, count] using hbig
  calc
    M * S.card ≤ M * (D^(n-l) * (heavy G l M).card) := Nat.mul_le_mul_left _ hext
    _ = (M * (heavy G l M).card) * D^(n-l) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (heavy_le G l M)

end TuranLift.GoodProof
