import Submission.RGDensity
import Submission.HECounting

/-! Delete high degrees by the small-side estimate, and peel low degrees using
the remaining edge surplus. All degree tests and the final degree window are integral. -/
namespace E571.RG
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

noncomputable def heavy (q : ℕ) (X Y : Finset V) : Finset V :=
  X.filter fun x ↦ q * edges G X Y < scale X Y * degTo G Y x

theorem heavy_card (q : ℕ) (X Y : Finset V) (he : 0 < edges G X Y) :
    q * (heavy G q X Y).card ≤ scale X Y := by
  let A := heavy G q X Y
  have hA : A ⊆ X := filter_subset ..
  apply Nat.le_of_mul_le_mul_right (c := edges G X Y) _ he
  calc
    _ = ∑ _x ∈ A, q * edges G X Y := by simp [A]; ring
    _ ≤ ∑ x ∈ A, scale X Y * degTo G Y x := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le
    _ = scale X Y * edges G A Y := by rw [edges, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (edges_mono_left G hA Y)

theorem heavy_loss {q : ℕ} {η : ℝ} (hη : 0 ≤ η) (hq : 4 ≤ (q:ℝ)^η)
    (X Y : Finset V) (hd : Disjoint X Y) (hc : Controls G η (score G η X Y))
    (he : 0 < edges G X Y) : 4 * edges G (heavy G q X Y) Y ≤ edges G X Y := by
  have hA : heavy G q X Y ⊆ X := filter_subset ..
  have hρ : 0 ≤ score G η X Y := by unfold score; positivity
  have small := thin_side G (n := scale X Y) hη hρ hq hc _ _ (hd.mono_left hA)
    ((card_le_card hA).trans (le_max_left ..)) (le_max_right ..) (heavy_card G q X Y he)
  rw [score_mul] at small
  exact_mod_cast small

/-- After trimming both tails, half the edges of the maximizing rectangle remain. -/
theorem trim {q : ℕ} {η : ℝ} (hη : 0 ≤ η) (hq : 4 ≤ (q:ℝ)^η) (X Y : Finset V)
    (hd : Disjoint X Y) (hc : Controls G η (score G η X Y)) (he : 0 < edges G X Y) :
    ∃ L ⊆ X, ∃ R ⊆ Y, edges G X Y ≤ 2 * edges G L R ∧
      (∀ x ∈ L, scale X Y * degTo G Y x ≤ q * edges G X Y) ∧
      (∀ y ∈ R, scale X Y * degTo G X y ≤ q * edges G X Y) := by
  classical
  let A := heavy G q X Y
  let B := heavy G q Y X
  let L := X \ A
  let R := Y \ B
  have hA : A ⊆ X := filter_subset ..
  have hB : B ⊆ Y := filter_subset ..
  have h₁ : 4 * edges G A Y ≤ edges G X Y := heavy_loss G hη hq X Y hd hc he
  have swap : scale Y X = scale X Y := max_comm ..
  have sc : score G η Y X = score G η X Y := by rw [score, score, swap, edges_comm G Y X]
  have h₂ := heavy_loss G hη hq Y X hd.symm (sc ▸ hc) ((edges_comm G Y X).symm ▸ he)
  rw [edges_comm G Y X] at h₂
  refine ⟨L,sdiff_subset,R,sdiff_subset,?_,?_,?_⟩
  · have e₁ : edges G L Y + edges G A Y = edges G X Y := edges_sdiff G hA Y
    have e₂ : edges G R L + edges G B L = edges G Y L := edges_sdiff G hB L
    rw [edges_comm G R L, edges_comm G Y L] at e₂
    have rem : edges G B L ≤ edges G B X := by
      rw [edges_comm G B L, edges_comm G B X]
      exact edges_mono_left G sdiff_subset B
    change 4 * edges G B X ≤ _ at h₂
    omega
  · intro x hx
    exact le_of_not_gt fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  · intro y hy
    rw [← swap, ← edges_comm G Y X]
    exact le_of_not_gt fun h ↦ (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩)

/-- A positive edge surplus after high-degree deletion yields a nonempty core with
all degrees in `[d,16*q*d]`. The floor choice for `d` will ensure `hlo` and `hhi`. -/
theorem regular_core {q d : ℕ} {η : ℝ} (hη : 0 ≤ η) (hq : 4 ≤ (q:ℝ)^η) (X Y : Finset V)
    (hdis : Disjoint X Y) (hc : Controls G η (score G η X Y)) (he : 0 < edges G X Y)
    (hn : 0 < scale X Y) (hlo : 8 * scale X Y * d ≤ edges G X Y)
    (hhi : edges G X Y ≤ 16 * scale X Y * d) :
    ∃ S ⊆ X, ∃ T ⊆ Y, S.Nonempty ∧
      (∀ x ∈ S, d ≤ degTo G T x ∧ degTo G T x ≤ 16*q*d) ∧
      (∀ y ∈ T, d ≤ degTo G S y ∧ degTo G S y ≤ 16*q*d) := by
  classical
  obtain ⟨L,hL,R,hR,keep,capL,capR⟩ := trim G hη hq X Y hdis hc he
  have hsize : L.card + R.card ≤ 2 * scale X Y := by
    have l : L.card ≤ scale X Y := (card_le_card hL).trans (le_max_left ..)
    have r : R.card ≤ scale X Y := (card_le_card hR).trans (le_max_right ..)
    omega
  have slack : 4 * (d * (L.card + R.card)) ≤ edges G X Y := calc
    _ ≤ 4 * (d * (2 * scale X Y)) := by gcongr
    _ = 8 * scale X Y * d := by ring
    _ ≤ _ := hlo
  have surplus : d * (L.card + R.card) < edges G L R := by omega
  obtain ⟨S,hS,T,hT,hs,_,minL,minR⟩ := HE.prune G.Adj d L R surplus
  have cap (a : ℕ) (ha : scale X Y * a ≤ q * edges G X Y) : a ≤ 16*q*d := by
    apply Nat.le_of_mul_le_mul_left (c := scale X Y) _ hn
    calc
      _ ≤ _ := ha
      _ ≤ q * (16 * scale X Y * d) := Nat.mul_le_mul_left _ hhi
      _ = _ := by ring
  refine ⟨S,hS.trans hL,T,hT.trans hR,hs,?_,?_⟩
  · intro x hx
    exact ⟨minL x hx, (degTo_mono G (hT.trans hR) x).trans (cap _ (capL x (hS hx)))⟩
  · intro y hy
    refine ⟨?_, (degTo_mono G (hS.trans hL) y).trans (cap _ (capR y (hT hy)))⟩
    exact (minR y hy).trans_eq (congrArg card (filter_congr fun x _ ↦ G.adj_comm x y))

end E571.RG
