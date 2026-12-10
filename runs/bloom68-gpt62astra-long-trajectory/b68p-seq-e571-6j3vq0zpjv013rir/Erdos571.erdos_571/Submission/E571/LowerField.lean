import Submission.E571.LowerDependence
import Submission.E571.LowerGrid
import Submission.E571.LowerHost
import Submission.E571.LowerPower

/-! # Large glued powers are excluded in a dense polynomial host

In each extension field, choose graph parameters by specializing the *same* identity.
A putative copy of a sufficiently large power would give a large coordinate range;
all injections of the smaller power into its slices satisfy the identity, contrary
to grid nonvanishing. Neither the power nor the required degree bounds vary with the field.
-/

namespace E571.Lower
open Function SimpleGraph Finset MvPolynomial Filter
noncomputable section

private theorem exclude_power (R : Rooted) (w : PrivateV R) {h t N : ℕ} {k K U A : Type}
    [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K] [Fintype U] [Fintype A]
    (θ : Coeff k A (R.b * h) → K) (P : MvPolynomial (Fin h ⊕ Coeff k A (R.b * h)) k)
    (ht : 2 * N ^ Fintype.card (Axes U A) < t)
    (hgrid : ∀ S : Finset K, N < S.card → ∃ z : Fin h → K, (∀ i, z i ∈ S) ∧
      Injective z ∧ aeval (Sum.elim z θ) P ≠ 0)
    (hrel : ∀ (v : (R.power h).V × Axes U A → K)
      (xi : Fin (R.b * h) → Input U A → (R.power h).V × Axes U A)
      (yi : Fin (R.b * h) → A → (R.power h).V × Axes U A) (zi : Fin h → (R.power h).V × Axes U A),
      Injective (fun e d => v (xi e d)) →
      (∀ e a, v (yi e a) = output θ (fun d => v (xi e d)) a) →
      aeval (Sum.elim (fun i => v (zi i)) θ) P = 0) :
    (R.power t).graph.Free (host U A θ).graph := by
  classical
  rintro ⟨big⟩
  let f (i : Fin t) : Bool × (Axes U A → K) := big (vertexAt R w.val i)
  have hf : Injective f := big.injective.comp (vertexAt_inj R w.property)
  obtain ⟨c,hc⟩ := exists_spread f hf ht
  obtain ⟨z,hz,hinj,hne⟩ := hgrid _ hc
  choose tag _ htag using fun i => mem_image.mp (hz i)
  let ι : Fin h ↪ Fin t := ⟨tag, fun i i' he => hinj (by rw [← htag i, ← htag i', he])⟩
  let small := big.comp (sliceCopy R ι)
  obtain ⟨xi,yi,hx,hy⟩ := embedded_data small (privateEdges R h)
  let v (p : (R.power h).V × Axes U A) : K := (small p.1).2 p.2
  let zi (i : Fin h) : (R.power h).V × Axes U A := (vertexAt R w.val i, c)
  have hzi : (fun i => v (zi i)) = z := by
    funext i; change (big (sliceCopy R ι (vertexAt R w.val i))).2 c = z i
    rw [sliceCopy_vertexAt]; exact htag i
  exact hne (hzi ▸ hrel v xi yi zi hx hy)

/-- The deterministic edge bound on a geometrically spaced sequence of field orders.
The prime and number of slices are fixed before taking the filter limit in `l`. -/
theorem field_orders (R : Rooted) (ha : 0 < R.a) (hab : R.a ≤ R.b) :
    ∃ p : ℕ, p.Prime ∧ ∃ t : ℕ, 2 ≤ t ∧ ∀ᶠ l : ℕ in atTop,
      (p ^ l) ^ (R.b + (R.b - R.a)) ≤ extremalNumber (2 * (p ^ l) ^ R.b) (R.power t).graph := by
  classical
  let h := R.b * coreCount R + 2
  let r := R.b * h
  let U := Fin (R.b - R.a)
  let A := Fin R.a
  let D := Input U A
  let V := (R.power h).V × Axes U A
  have hax : Fintype.card (Axes U A) = R.b := by simp [Axes, U, A, Fintype.card_sum, hab]
  have hv : Fintype.card V + 1 < Fintype.card (Fin h) + Fintype.card A * r := by
    change Fintype.card ((R.power h).V × Axes U A) + 1 < _
    rw [Fintype.card_prod, power_card, hax]
    simp only [Fintype.card_fin, A, r, h]; ring_nf; omega
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (r * r * Fintype.card D + 1)
  let : Fact p.Prime := ⟨hprime⟩
  have hk : r * r * Fintype.card D < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  obtain ⟨P,hP,hrel⟩ := uniform_relation (ZMod p) D A (Fin h) V r hk hv
  obtain ⟨L,N,hgrid⟩ := grid_specialize P hP
  let t := 2 * N ^ R.b + 2
  refine ⟨p,hprime,t,by dsimp [t]; omega,?_⟩
  have hL : ∀ᶠ l : ℕ in atTop, L < p ^ l :=
    (tendsto_pow_atTop_atTop_of_one_lt hprime.one_lt).eventually (eventually_gt_atTop L)
  filter_upwards [hL, eventually_gt_atTop 0] with l hl hl₀
  let K := GaloisField p l
  let : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = p ^ l := (Fintype.card_eq_nat_card).trans (GaloisField.card p l (by omega))
  obtain ⟨θ,hθ⟩ := hgrid K (hq ▸ hl)
  obtain ⟨w⟩ : Nonempty (PrivateV R) := Fintype.card_pos_iff.mp ha
  have ht : 2 * N ^ Fintype.card (Axes U A) < t := by rw [hax]; dsimp [t]; omega
  have hfree := exclude_power R w θ P ht hθ (hrel K θ)
  have he := (card_edges_eq (host U A θ)).le.trans (card_edgeFinset_le_extremalNumber hfree)
  have hc := host_cards (U := U) (A := A) (θ := θ)
  rw [hc.1, hc.2, hq] at he
  simpa [U, A, Nat.sub_add_cancel hab] using he

end
end E571.Lower
