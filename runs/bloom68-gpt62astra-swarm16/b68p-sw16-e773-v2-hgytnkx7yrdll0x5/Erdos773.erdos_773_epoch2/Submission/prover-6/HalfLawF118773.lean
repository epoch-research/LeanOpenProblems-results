import Submission.HalfLawRows773
import Submission.MiddleF118773

/-! # Native half-chart tails to peaks on the original labelled law

The analytic input is the three ordinary f253 tails on primitive rows. For an arbitrary original
dependent bin selector `s`, its native selector is just `s ∘ unchart` (dependently typed).
The original first moment is not reproved. No comparison of two moments is assumed. -/
namespace Erdos773.HalfLaw
open Finset MiddleInput TriCRT
noncomputable section

/-- Total primitive family on signed half labels. Off support its default never contributes. -/
abbrev primitiveFrame (y : Triple) : PrimitiveFrame := originalFrame (unchart y)

theorem primitiveFrame_coords {S : Finset Triple} (hg : ∀ x ∈ S, Good x) {y : Triple}
    (hy : y ∈ S.image chart) : (primitiveFrame y).m = m y ∧ (primitiveFrame y).n = n y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have h := hg x hx
  change (originalFrame (unchart (chart x))).m = u x ∧ (originalFrame (unchart (chart x))).n = v x
  rw [unchart_chart h.parity]
  exact originalFrame_coords h

theorem primitiveFrame_coords_rows {U : Finset Pair} {A : Pair → Finset ℤ} (hg : PairGood U)
    {y : Triple} (hy : y ∈ halfRows U A) : (primitiveFrame y).m = m y ∧ (primitiveFrame y).n = n y := by
  rw [← chartRows_eq U A (fun b hb => (hg b hb).parity)] at hy
  exact primitiveFrame_coords (good_ofPairs hg) hy

/-- Exactly the unconditional f253 selector quantifier, with freely chosen tail thresholds. -/
abbrev Tails (S : Finset Triple) (w : Triple → ℝ) (F : Triple → PrimitiveFrame)
    {W : ℕ} (N : ℕ) (K : ℝ) (f g h : BoundedWord W) (τ E : ℝ) : Prop :=
  let X := fun x => (F x).data N K (a x) f g h
  ∀ s : (x : Triple) → ZMod (X x).B,
    (∑ x ∈ S, w x*((X x).T₁ τ (s x))^2) ≤ E ∧
    (∑ x ∈ S, w x*((X x).T₂ τ (s x))^2) ≤ E ∧
    (∑ x ∈ S, w x*((X x).T₃ τ (s x))^2) ≤ E

/-- Native frame constructors may use different total defaults outside the mask.
The dependent bin is transported on the support and can be zero elsewhere. -/
theorem Tails.of_eqOn {S : Finset Triple} {w : Triple → ℝ} {F G : Triple → PrimitiveFrame}
    {W N : ℕ} {K τ E : ℝ} {f g h : BoundedWord W}
    (ht : Tails S w F N K f g h τ E) (he : ∀ x ∈ S, F x = G x) : Tails S w G N K f g h τ E := by
  classical
  intro s
  let X (F : Triple → PrimitiveFrame) (x : Triple) := (F x).data N K (a x) f g h
  let t (x : Triple) : ZMod (X F x).B :=
    if h : F x = G x then cast (by simp only [X,h]) (s x) else 0
  have tr (T : (Y : GridRow) → ZMod Y.B → ℝ) :
      ∑ x ∈ S, w x*(T (X G x) (s x))^2 = ∑ x ∈ S, w x*(T (X F x) (t x))^2 := by
    apply sum_congr rfl
    intro x hx
    dsimp only [t]; rw [dif_pos (he x hx)]
    apply congrArg (fun z : ℝ => w x*z^2)
    have move {Y Z : GridRow} (e : Y = Z) (b : ZMod Z.B) :
        T Z b = T Y (cast (congrArg (fun J : GridRow => ZMod J.B) e.symm) b) := by subst Z; rfl
    exact move (congrArg (fun L : PrimitiveFrame => L.data N K (a x) f g h) (he x hx)) (s x)
  obtain ⟨h₁,h₂,h₃⟩ := ht t
  exact ⟨(tr (fun Y b => Y.T₁ τ b)).le.trans h₁,(tr (fun Y b => Y.T₂ τ b)).le.trans h₂,
    (tr (fun Y b => Y.T₃ τ b)).le.trans h₃⟩

/-- A native total primitive-frame constructor is interchangeable with `primitiveFrame` as
soon as its two signed coordinates agree on the support. No equality of tail moments is needed. -/
theorem Tails.of_native_coords {U : Finset Pair} {A : Pair → Finset ℤ} {w : Triple → ℝ}
    {F : Triple → PrimitiveFrame} {W N : ℕ} {K τ E : ℝ} {f g h : BoundedWord W}
    (ht : Tails (halfRows U A) w F N K f g h τ E) (hg : PairGood U)
    (hF : ∀ y ∈ halfRows U A, (F y).m = m y ∧ (F y).n = n y) :
    Tails (halfRows U A) w primitiveFrame N K f g h τ E := by
  apply ht.of_eqOn
  intro y hy
  obtain ⟨hm,hn⟩ := hF y hy
  obtain ⟨hu,hv⟩ := primitiveFrame_coords_rows hg hy
  have eqF {b c : PrimitiveFrame} (h₁ : b.m = c.m) (h₂ : b.n = c.n) : b = c := by
    cases b; cases c; congr
  exact eqF (hm.trans hu.symm) (hn.trans hv.symm)

/-- All three tails transfer simultaneously at the very same bin selector. -/
theorem tails_of_chart {S : Finset Triple} (hp : ∀ x ∈ S, Parity x) (w : Triple → ℝ)
    {W N : ℕ} {K τ E : ℝ} {f g h : BoundedWord W}
    (ht : Tails (S.image chart) (w ∘ unchart) primitiveFrame N K f g h τ E) :
    Tails S w originalFrame N K f g h τ E := by
  intro s
  let X (x : Triple) := (originalFrame x).data N K (a x) f g h
  obtain ⟨h₁,h₂,h₃⟩ := ht (fun y => s (unchart y))
  have tr := sum_unchart (V := ℝ) S hp
  exact ⟨(tr (fun x => w x*((X x).T₁ τ (s x))^2)).symm.le.trans h₁,
    (tr (fun x => w x*((X x).T₂ τ (s x))^2)).symm.le.trans h₂,
    (tr (fun x => w x*((X x).T₃ τ (s x))^2)).symm.le.trans h₃⟩

/-- Original masked first moment (in particular f377); only primitive-indexed analytic tails.
Output: the *original* signed triples, unchanged joint mass, and one common `(s,j)` for the
ordinary unmasked derivative sums in slots two and three, with the original lag signs. -/
theorem bounded_of_half_tails (U : Finset Pair) (A : Pair → Finset ℤ) (p : Pair → ℝ)
    (q : Pair → ℤ → ℝ) {W : ℕ} (N : ℕ) [NeZero N] (f g h : BoundedWord W) (D K C r ρ : ℝ)
    (hg : PairGood U) (hW : (W:ℝ) ≤ K*N) (hK : 1 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ x ∈ ofPairs U A, ∀ d ∈ ({(originalFrame x).row.a,(originalFrame x).row.b,
      (originalFrame x).row.c}:Finset ℕ), D ≤ K*d ∧ (d:ℝ) ≤ K*D)
    (hC : (27*K^4)^3 ≤ C) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hr : 10*C ≤ r*ρ)
    (hw : ∀ x ∈ ofPairs U A, 0 ≤ weight p q x) (hsub : ∑ x ∈ ofPairs U A, weight p q x ≤ 1)
    (hc : ρ ≤ ∑ x ∈ ofPairs U A, weight p q x*‖(originalFrame x).flatCount N D (a x) f g h‖)
    (ht : Tails (halfRows U A) (halfWeight p q) primitiveFrame N K f g h
      (1/r^160) (C*(1/r^160+1/r^140))) :
    ∃ R ⊆ ofPairs U A, 1/r^3 ≤ (∑ x ∈ R, weight p q x) ∧
      (∀ x ∈ R, ρ/2 ≤ ‖(originalFrame x).flatCount N D (a x) f g h‖) ∧
      ∃ (s : (x : Triple) → ZMod ((originalFrame x).row.B₀ (K*N)))
        (j : (x : Triple) → ZMod (originalFrame x).row.Q),
        Raw R W N g.val h.val (1/r^160) (fun x => (originalFrame x).row.freq (grid (s x)) (j x)) := by
  have hp : PairParity U := fun b hb => (hg b hb).parity
  rw [← chartRows_eq U A hp] at ht
  exact bounded_original_f118 _ originalFrame (weight p q) N f g h D K C r ρ
    (parity_ofPairs hp) (fun x hx => originalFrame_coords (good_ofPairs hg x hx))
    hW hK hD hN hd hC hρ hρ' hr hw hsub hc (tails_of_chart (parity_ofPairs hp) _ ht)

end
end Erdos773.HalfLaw
