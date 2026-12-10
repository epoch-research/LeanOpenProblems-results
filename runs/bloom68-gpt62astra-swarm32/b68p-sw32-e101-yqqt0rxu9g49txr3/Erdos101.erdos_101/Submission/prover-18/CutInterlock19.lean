import Submission.GoodReduction
import Submission.StripMix14

/-!
# Restricted lattice classes at super roots

The names in the full strip roster have a single lift `q`, in the common vector
space of this sample. Only the local coordinates of that lift vary with the site.
No choice of a separating prime, covectors, or coloring is part of a root test.
-/

namespace E101GoodReduction

open E101ArithmeticCut Erdos101.StripLattice Erdos101.StripMix

theorem away_interlock {α K Γ P ι V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module K V] {l : ℕ}
    (F : Roster α l) (I J : Set α) {H δ a Λ : ℝ}
    (ha : 0 < a) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hIJ : Transverse (F.pick I) (F.pick J) H δ)
    (hl : minWidth H ≤ l) (Bad : Set Site)
    (hcounts : ∀ x ∉ Bad,
      (a*l ≤ (F.pick I).count x ∧ (F.pick I).count x ≤ Λ*l) ∧
      (a*l ≤ (F.pick J).count x ∧ (F.pick J).count x ≤ Λ*l))
    (v : P → Valuation K Γ) (S : Finset P) (M : Finset (ι → K))
    (tailOK : ∀ p ∉ S, MenuOK (v p) M)
    (B : Site → Module.Basis ι K V) (q : α → V) (X : Site → α → ι → K) (b : Site → ℕ)
    (cap : ∀ x ∉ Bad, RosterCap (K := K) (F.near x) q (b x))
    (budget : ∀ x ∉ Bad, (2 : ℝ) * b x ≤ tolerance H δ (2*minWidth H) a Λ * l)
    (menu : ∀ x ∉ Bad, ∀ i ∈ F.near x, X x i ∈ M)
    (coords : ∀ x ∉ Bad, ∀ i ∈ F.near x, ∃ u : Kˣ, X x i = (u : K) • (B x).equivFun (q i))
    (c d : Site)
    (hc : Super (F.pick I) (F.pick J) Bad H a (tolerance H δ (2*minWidth H) a Λ) c)
    (hd : Super (F.pick I) (F.pick J) Bad H a (tolerance H δ (2*minWidth H) a Λ) d) :
    Away v S (B c) (B d) := by
  classical
  refine interlock F I J ha hΛ hδ hIJ hl Bad (fun y z => Away v S (B y) (B z)) hcounts ?_ c d hc hd
  intro y z ne _ _
  obtain ⟨p, _, f, g, t, _, _, hsep, herr⟩ := separating_menu_cut (α := α) v tailOK (B y) (B z) ne
  let T : Set α := {i | v p (f (q i)) ≤ t * v p (g (q i))}
  let U : Set Site := {x | dualCapacity (v p) (B x) f ≤ t * dualCapacity (v p) (B x) g}
  refine ⟨T, U, hsep, ?_⟩
  intro x hx
  have hcard := herr (B x) (F.near x) q (X x) (b x) (cap x hx) (menu x hx) (coords x hx)
  apply le_trans ?_ (budget x hx)
  simp only [Roster.wrong, T, U, Set.mem_ofPred_eq]
  exact_mod_cast hcard

open Classical in
theorem super_iff_box_sums {α β : Type*} {l : ℕ} (A : Roster α l) (D : Roster β l)
    (Bad : Set Site) (H a τ : ℝ) (e : Site) :
    Super A D Bad H a τ e ↔ e ∉ Bad ∧ a/4*l ≤ ((A.half e).card : ℝ) ∧
      (∀ R, innerRadius H l ≤ R →
        (∑ x ∈ Crit14.box e R, if x ∈ Bad then (1 : ℝ) else 0) ≤ Crit14.area R / 100) ∧
      (∀ R, innerRadius H l ≤ R →
        (∑ x ∈ Crit14.box e R, if x ∈ Bad then A.count x * D.count x else 0) ≤
          τ * (l : ℝ)^2 * Crit14.area R) := by
  simp only [Finset.sum_boole]
  exact ⟨fun h => ⟨h.good, h.half, h.bad, h.cost⟩, fun ⟨hg, hh, hm, hw⟩ => ⟨hg, hh, hm, hw⟩⟩

end E101GoodReduction
