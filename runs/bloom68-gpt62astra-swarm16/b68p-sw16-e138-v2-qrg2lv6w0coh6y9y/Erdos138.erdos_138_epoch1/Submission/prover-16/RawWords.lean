import Submission.ShapeFamilies
import Submission.GridHash
import Submission.TruncBalance
import Submission.PureRadix

/-! Complete ordered radix words and a simultaneously balanced primary table. -/
namespace Erdos138.RawWords

open Finset

/-- Each radix word is an affine translate of a member of a small product of carry families. -/
theorem exists_family {p : ℕ} (hp : 0 < p) (D k : ℕ) :
    ∃ F : Finset (Fin k → ZMod p), F.card ≤ p^2 * (k*(k+1)+1)^(3*D) ∧
      ∀ a d : ℕ, GridHash.word p D k a d ∈ F := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let proc (c : Fin D → Fin k → ℤ) (t : Fin k) : ZMod p :=
    ∑ i : Fin D, ((k^3 : ℕ) : ZMod p)^i.val * (c i t : ZMod p)
  obtain ⟨S,hS,hcover⟩ := ShapeFamilies.full_shapes_cover (D := D) (k := k) Fin.val
    (fun i : Fin k => i.isLt.le) proc
  let codes := ((univ : Finset (ZMod p × ZMod p)) ×ˢ S)
  let decode (s : (ZMod p × ZMod p) × (Fin k → ZMod p)) (t : Fin k) :=
    s.1.1 + (t.val : ZMod p)*s.1.2 + s.2 t
  refine ⟨codes.image decode, Finset.card_image_le.trans ?_, ?_⟩
  · dsimp only [codes]; rw [Finset.card_product]; simp only [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin] at *
    rw [pow_two]; exact Nat.mul_le_mul_left _ hS
  · intro a d
    let shape (i : Fin D) (t : Fin k) : ℤ := ⌊GridHash.frac p i.val a + GridHash.frac p i.val d*t.val⌋
    have hs : proc shape ∈ S := hcover _ _ (fun i => ⟨(GridHash.frac_mem hp i.val a).1,
      (GridHash.frac_mem hp i.val a).2.le⟩) (fun i => ⟨(GridHash.frac_mem hp i.val d).1,
      (GridHash.frac_mem hp i.val d).2.le⟩)
    refine mem_image.mpr ⟨((GridHash.label p D k a,GridHash.label p D k d),proc shape),
      mem_product.mpr ⟨mem_univ _,hs⟩,?_⟩
    funext t
    rw [GridHash.word_eq p D k a d hp t]
    dsimp [shape,decode,proc]
    congr 1; apply sum_congr rfl; intro i _; rw [mul_comm (GridHash.frac p i.val d)]

open scoped Classical in
/-- Boolean version of the capped histogram guarantee, on the visited rows. -/
def Balanced {Z : Type*} [DecidableEq Z] {k : ℕ} (f : Fin k → Z) (b : Z → Bool) (cap : ℝ) : Prop :=
  let V := univ.image f
  let w := fun z => min (((univ.filter (f · = z)).card : ℕ) : ℝ) cap
  (k : ℝ)/4 ≤ ∑ z ∈ V, w z → ∀ c : Bool, (k : ℝ)/20 ≤ ∑ z ∈ V.filter (b · ≠ c), w z

theorem exists_base {Z : Type*} [DecidableEq Z] [Fintype Z] {k : ℕ}
    (F : Finset (Fin k → Z)) (R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (hin : 2*(F.card : ℝ)*Real.exp (-R/80)<1) :
    ∃ b : Z → Bool, ∀ f ∈ F, Balanced f b (k/R) := by
  classical
  obtain ⟨g,hg⟩ := TruncBalance.exists_trunc_word F R hk hR hin
  let b (z : Z) := decide (g z = 0)
  refine ⟨b,?_⟩
  intro f hf hmass c
  let w := fun z => min (((univ.filter (f · = z)).card : ℕ) : ℝ) (k/R)
  let V := univ.image f
  have hz (z : Z) (hz : z ∉ V) : w z = 0 := by
    have hnone : univ.filter (f · = z) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro t _ hh; exact hz (mem_image.mpr ⟨t,mem_univ _,hh⟩)
    simp [w,hnone, min_eq_left (show (0:ℝ) ≤ (k:ℝ)/R by positivity)]
  have hs : (k:ℝ)/4 ≤ ∑ z, w z := by
    exact hmass.trans_eq (sum_subset (subset_univ V) (fun z _ => hz z))
  let gcol : Fin 2 := if c then 1 else 0
  have h := hg f hf hs gcol
  have hiff (z : Z) : (g z = gcol) ↔ b z ≠ c := by
    have hor : g z = 0 ∨ g z = 1 := by omega
    cases c <;> rcases hor with hz|hz <;> simp [b,gcol,hz]
  change (k:ℝ)/20 ≤ ∑ z ∈ V.filter (b · ≠ c), w z
  apply le_trans h (le_of_eq ?_)
  change ∑ z ∈ univ.filter (fun z => g z = gcol), w z = _
  simp_rw [hiff]
  symm; apply sum_subset (filter_subset_filter _ (subset_univ V))
  intro z hu hv; apply hz z; intro hVz
  exact hv (mem_filter.mpr ⟨hVz,(mem_filter.mp hu).2⟩)

/-- Raw word and baseline pair specialized to the power scales. The final balance property is
exactly the row-protection balance condition with cap `n^5`. -/
theorem pure_base {b C n p : ℕ} (sc : PureRadix.Scales b C n p) :
    ∃ F : Finset (Fin (n^13) → ZMod p), ∃ base : ZMod p → Bool,
      F.card ≤ PureRadix.wordCap p (n^6) (n^13) ∧
      (∀ a d, GridHash.word p (n^6) (n^13) a d ∈ F) ∧
      (∀ f ∈ F, Balanced f base ((n^5:ℕ):ℝ)) := by
  classical
  let : NeZero p := ⟨sc.prime.ne_zero⟩
  have hn : 0 < n := by have := sc.nlarge; omega
  obtain ⟨F,hF,hmem⟩ := exists_family sc.prime.pos (n^6) (n^13)
  have hcap : F.card ≤ PureRadix.wordCap p (n^6) (n^13) := hF
  have ht : 2*(F.card:ℝ)*Real.exp (-(n:ℝ)^8/80)<1 :=
    lt_of_le_of_lt (by gcongr) sc.trunc
  obtain ⟨g,hg⟩ := exists_base F ((n:ℝ)^8) (pow_pos hn _) (by positivity) ht
  refine ⟨F,g,hcap,hmem,?_⟩
  intro f hf
  have heq : ((n^13:ℕ):ℝ)/(n:ℝ)^8 = ((n^5:ℕ):ℝ) := by
    push_cast; rw [div_eq_iff (by positivity)]; ring
  simpa only [heq] using hg f hf

end Erdos138.RawWords
