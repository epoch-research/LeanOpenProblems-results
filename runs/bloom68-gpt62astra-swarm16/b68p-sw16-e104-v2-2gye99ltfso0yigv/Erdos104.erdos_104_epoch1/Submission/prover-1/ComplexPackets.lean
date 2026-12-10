import Submission.WallPackets
noncomputable section
namespace ComplexPackets
open Finset WallPrep WallCircles WallCuts Erdos104.F96WallPower
open scoped ComplexConjugate
attribute [local instance low] Classical.propDecidable
abbrev trueStar (a b c q : ℂ) : Prop :=
  ((q - a) * (conj q - conj a) = 1 ∧ (q - b) * (conj q - conj b) = 1) ∧
  (q - c) * (conj q - conj c) = 1 ∧
  (b - a) * (conj c - conj a) - (conj b - conj a) * (c - a) ≠ 0
private def xy (z : ℂ) : Pt := (z.re, z.im)
private theorem xy_inj : Function.Injective xy := fun _ _ h =>
  congrArg (fun z : Pt => Complex.mk z.1 z.2) h
private theorem on_of_unit {s q : ℂ} (h : (q - s) * (conj q - conj s) = 1) :
    On (xy s) (xy q) := by
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re] at hr
  change (s.re - q.re)^2 + (s.im - q.im)^2 = 1
  linear_combination hr
private theorem proper_of_star {a b c q : ℂ} (h : trueStar a b c q) :
    xy b ≠ xy a ∧ xy b ≠ xy c ∧ xy a ≠ xy c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> apply h.2.2 <;> rw [xy_inj he] <;> ring
theorem law {μ : Type*} (es : Finset μ) (a b c q : μ → ℂ) (p : Poly) {D n J : ℕ}
    (hp : p ≠ 0) (hD : p.totalDegree ≤ D)
    (hz : ∀ e ∈ es, WallCuts.read p ((b e).re, (b e).im) = 0)
    (ha : (es.image a).card ≤ n) (hb : (es.image b).card ≤ n) (hc : (es.image c).card ≤ n)
    (hm : n^2 ≤ J * es.card) (hi : Set.InjOn q es)
    (hg : ∀ e ∈ es, trueStar (a e) (b e) (c e) (q e)) :
    n ≤ 20000000000 * (J+1) * (D+1)^10 ∨ ∀ k, 2 ≤ k → k ≤ n →
      Nonempty (Sweep es a b c n (20000000000 * (J+1) * (D+1)^10) k) := by
  by_cases hn : n ≤ WallPackets.coeff J D
  · exact Or.inl hn
  right
  have mem (f : μ → ℂ) {e : μ} (he : e ∈ es) : xy (f e) ∈ (es.image f).image xy :=
    mem_image_of_mem _ (mem_image_of_mem _ he)
  let Y : Drawing μ := {
    E := es, A := (es.image b).image xy, V := (es.image a).image xy ∪ (es.image c).image xy
    a := xy ∘ b, b := xy ∘ a, w := xy ∘ c, q := xy ∘ q
    sites := fun _ he => ⟨mem b he, mem_union_left _ (mem a he), mem_union_right _ (mem c he)⟩
    proper := fun e he => proper_of_star (hg e he)
    bars := fun e he => ⟨on_of_unit (hg e he).1.2, on_of_unit (hg e he).1.1,
      on_of_unit (hg e he).2.1⟩
    inj := fun _ he _ hf h => hi he hf (xy_inj h) }
  have hA : Y.A.card ≤ n := card_image_le.trans hb
  have hV : Y.V.card ≤ 2*n := calc
    _ ≤ _ := card_union_le ..
    _ ≤ n+n := Nat.add_le_add (card_image_le.trans ha) (card_image_le.trans hc)
    _ = _ := (two_mul n).symm
  have hstart : WallPackets.start J D ≤ WallPackets.coeff J D :=
    Nat.mul_le_mul (Nat.mul_le_mul_right (J+1) (by decide))
      (Nat.pow_le_pow_right (Nat.succ_pos D) (by decide))
  intro k h2 hk
  obtain ⟨S⟩ := WallPackets.sweep Y p hp hD hz hA hV hm (hstart.trans (le_of_not_ge hn)) h2 hk
  exact ⟨S.mapSites (fun z => Complex.mk z.1 z.2)⟩
end ComplexPackets
