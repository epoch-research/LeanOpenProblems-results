import Submission.Interfaces
import Submission.CleanFamilies

/-!
# Cleaning simple paths

The good full paths avoid all defects of lengths up to `k+1`. The extension
bound and a union bound over positions control the complement. We compare it
to the greedy lower bound on the number of full paths, using natural-number
inequalities throughout (in particular, no rounding of average degrees).
-/
namespace E571

open Route Finset CleanCounting CleanFamilies

open scoped Classical in
private theorem discarded_le {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {D m l Q L : ℕ} {B : Defects W} (hd : ∀ v, G.degree v ≤ D) (hm : m < l)
    (cert : Certificate G m Q L D B) :
    (paths G l \ family G B m l).card * Q ≤ l^2 * (Fintype.card W * D^l) := by
  let idx := range l ×ˢ range l
  let slice (p : ℕ × ℕ) : Finset (Route W l) :=
    if h : p.1+p.2 ≤ l ∧ 0 < p.2 ∧ p.2 ≤ m then
      (paths G l).filter (fun r => r.seg p.1 p.2 h.1 ∈ B p.2)
    else ∅
  have cover : paths G l \ family G B m l ⊆ idx.biUnion slice := by
    intro r hr
    obtain ⟨hp, hbad⟩ := mem_sdiff.mp hr
    have hn : ¬ Avoid B m r := fun ha => hbad (mem_family.mpr ⟨hp, ha⟩)
    unfold Avoid at hn
    push Not at hn
    obtain ⟨a,j,h,hj,hjm,hB⟩ := hn
    refine mem_biUnion.mpr ⟨(a,j), mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
    dsimp only [slice]
    rw [dif_pos ⟨h,hj,hjm⟩]
    exact mem_filter.mpr ⟨hp,hB⟩
  have cost (p : ℕ × ℕ) : (slice p).card * Q ≤ Fintype.card W * D^l := by
    dsimp only [slice]
    split
    next h =>
      have hext := extensions_le hd (B p.2) h.1
        ((paths G l).filter (fun r => r.seg p.1 p.2 h.1 ∈ B p.2)) (by
          intro r hr
          obtain ⟨hp,hB⟩ := mem_filter.mp hr
          exact ⟨(mem_paths.mp hp).1, hB⟩)
      calc
        _ ≤ ((B p.2).card * D^(l-p.2)) * Q := Nat.mul_le_mul_right _ hext
        _ = ((B p.2).card * Q) * D^(l-p.2) := by ac_rfl
        _ ≤ (Fintype.card W * D^p.2) * D^(l-p.2) :=
          Nat.mul_le_mul_right _ (cert.count _ h.2.1 h.2.2)
        _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (h.2.2.trans hm.le)]
    next => simp
  calc
    _ ≤ (idx.biUnion slice).card * Q := Nat.mul_le_mul_right _ (card_le_card cover)
    _ ≤ (∑ p ∈ idx, (slice p).card) * Q := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p ∈ idx, (slice p).card * Q := Finset.sum_mul ..
    _ ≤ ∑ _p ∈ idx, (Fintype.card W * D^l) := sum_le_sum (fun p _ => cost p)
    _ = _ := by simp [idx, pow_two]

private theorem retain_half {x C a b s : ℕ} (hs : 0 < s)
    (htotal : x ≤ C * (b+a)) (hbad : b * (2*C*s) ≤ s*x) : x ≤ 2*C*a := by
  have hhalf : 2*C*b ≤ x := by
    apply Nat.le_of_mul_le_mul_right (c := s) _ hs
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hbad
  rw [Nat.mul_add] at htotal
  simp only [two_mul, Nat.add_mul] at hhalf ⊢
  omega

/-- Heavy bounds at all lengths from `2` through `k+1` yield a uniformly large
family of full paths with bounded segment multiplicities. -/
theorem clean_of_heavy_bound (H : Shape) (k K : ℕ)
    (hh : ∀ j, 2 ≤ j → j ≤ k+1 → ∀ Q L, 0 < Q → 0 < L → HeavyBound H k j Q L) :
    Clean H k K := by
  classical
  let l := k+3
  let K' := max K 1
  let C := (2*K')^l
  let Q := 2*C*l^2
  have hl : 0 < l := by dsimp [l]; omega
  have hK : 0 < K' := by dsimp [K']; omega
  have hQ : 0 < Q := by dsimp only [Q, C]; positivity
  obtain ⟨L,d,_,uniform⟩ := thresholds H k Q
    (fun j hj hjk L hL => hh j hj hjk Q L hQ hL) k le_rfl
  refine ⟨2*C, L, max d (2*K'*l), ?_⟩
  intro W inst hn G dec D hD hmax hmin hno
  obtain ⟨B,cert⟩ := uniform W G D ((le_max_left ..).trans hD) hmax hno
  let A := family G B (k+1) l
  have hsub : A ⊆ paths G l := filter_subset ..
  refine ⟨A, hsub, ?_, ?_⟩
  · have hlow : Fintype.card W * D^l ≤ C * (paths G l).card :=
      paths_lower ((le_max_right ..).trans hD) (fun v =>
        (hmin v).trans (Nat.mul_le_mul_right _ (le_max_left K 1)))
    have hbad := discarded_le hmax (show k+1 < l by dsimp [l]; omega) cert
    apply retain_half (s := l^2) (b := (paths G l \ A).card) (pow_pos hl _) _ hbad
    rwa [card_sdiff_add_card_eq_card hsub]
  · intro a i hai hip hik u v
    exact (between_card_mono (segments_subset hai) u v).trans (cert.mult i hip hik u v)

end E571
