import Submission.Lower.Certificate
import Submission.Lower.Grid
import Submission.Lower.Direction
import Submission.Lower.Records
import Submission.Lower.Power
import Submission.Lower.ModelBound

/-!
# Lower bound for a single clean rooted power

For `u` private vertices and at least `b = v + u` edges, sufficiently large
clean powers have extremal number `Ω(n^(2-u/b))`. The roots must be independent;
no tree or balance assumption is necessary for this one-sided statement. We
assume the template has no isolates in order to use padding with isolated vertices.
-/

namespace Erdos571.Alg
open Filter SimpleGraph Finset

open Classical in
theorem clean_lower {R : Type} [Fintype R] {u v : ℕ}
    (T : SimpleGraph (R ⊕ Fin u)) [DecidableRel T.Adj] (hu : 0 < u)
    (hR : ∀ x y : R, ¬ T.Adj (.inl x) (.inl y))
    (hE : v + u ≤ T.edgeFinset.card) (hni : ∀ x, ∃ y, T.Adj x y) :
    ∀ᶠ t : ℕ in atTop, Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ (((2 : ℚ) - (u : ℚ) / ((v : ℚ) + u) : ℚ) : ℝ))
      (fun n : ℕ => (extremalNumber n (cleanPower T t) : ℝ)) := by
  let b := v + u
  let s := Fintype.card R * b + 2
  let m := s * b
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (m^2 * Fintype.card (Inp u v) + 1)
  let : Fact p.Prime := ⟨hp⟩
  let V := R ⊕ (Fin s × Fin u)
  have hdim : Fintype.card V * (v+u) + 1 < u*m + s := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    change (Fintype.card R + s*u) * b + 1 < u*(s*b) + (Fintype.card R*b+2)
    ring_nf
    omega
  obtain ⟨P, hP, hc⟩ := record_certificate (ZMod p) u v m s V hdim
  obtain ⟨D,hD⟩ := grid_specialize P hP
  filter_upwards [eventually_gt_atTop (2*D^b)] with t ht
  apply lower_of_models (cleanPower T t) (power_no_isolates T hni (by omega)) u v p hu hp
  filter_upwards [eventually_gt_atTop D] with ell hell
  let K := GaloisField p ell
  let : Fintype K := Fintype.ofFinite K
  have hK : D < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p ell (by omega)]
    exact hell.trans_le (Nat.lt_pow_self hp.one_lt).le
  obtain ⟨c, hspec⟩ := hD K hK
  refine ⟨value (v := v) c, ?_⟩
  rintro ⟨g⟩
  let i0 : Fin u := ⟨0, hu⟩
  let g0 : Fin t ↪ Vert K u v :=
    ⟨fun i => g (.inr (i, i0)), fun i j h => congrArg Prod.fst (Sum.inr.inj (g.injective h))⟩
  apply ht.not_ge
  apply marker_bound g0
  intro j
  apply hspec
  intro z hz hzi
  have hsub : ∀ i, ∃ a : Fin t, untag (g0 a) j = z i := by
    simpa only [mem_image, mem_univ, true_and] using hz
  choose f hf using hsub
  have hinj : Function.Injective f := fun i i' h => hzi <| by rw [← hf i, ← hf i', h]
  let G := g.comp (power_select T ⟨f, hinj⟩)
  have hm : m ≤ (cleanPower T s).edgeFinset.card := by
    rw [power_edge_count T hR s]
    exact Nat.mul_le_mul_left _ hE
  obtain ⟨l,r,hsep,heval⟩ := copy_edge_records G hm
  let X (a : V) := untag (G a)
  let mark (i : Fin s) : V := .inr (i, i0)
  have hrec := hc K c X l r mark j (exists_direction _ hsep (by rw [ZMod.card]; omega)) heval
  have hz' : (fun i => X (mark i) j) = z := funext hf
  rwa [hz'] at hrec

end Erdos571.Alg
