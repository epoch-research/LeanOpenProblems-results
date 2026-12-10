import Submission.RootedPower
import Submission.GraphEliminate
import Submission.PolyGrid
import Submission.LowerTransfer

/-!
# Algebraic lower bound on the extremal number of a disjoint rooted power

The large-petal lower bound does not require the template to be a tree: it
uses only the number of unrooted vertices and edges. The evaluation family
always has exactly the desired number of edges; there is no need to estimate
the numbers of rational points of its fibres.
-/

namespace Erdos571

open Filter SimpleGraph MvPolynomial

variable {r a b : ℕ}

/-- Nontrivial powers of an isolate-free template have no isolated vertices. -/
theorem rootedPower_no_isolates (T : SimpleGraph (Fin r ⊕ Fin a))
    (hT : ∀ x, ∃ y, T.Adj x y) {t : ℕ} (ht : 0 < t) :
    ∀ u, ∃ v, (rootedPower T t).Adj u v := by
  intro u
  obtain ⟨i,x,hi⟩ : ∃ (i : Fin t) (x : Fin r ⊕ Fin a), petalIncl r a i x = u := by
    cases u with
    | inl x => exact ⟨⟨0,ht⟩,.inl x,rfl⟩
    | inr z => exact ⟨z.1,.inr z.2,rfl⟩
  obtain ⟨y,hxy⟩ := hT x
  exact ⟨petalIncl r a i y, (rootedPower_adj T).2 ⟨i, x, y, hxy, hi, rfl⟩⟩

/-- For every template with `a>0` private vertices and at least `b≥a` edges
(none joining two roots), sufficiently large rooted powers have extremal number
at least a positive constant times `n^(2−a/b)`. -/
theorem rootedPower_lower_isBigO (T : SimpleGraph (Fin r ⊕ Fin a))
    (ha : 0 < a) (hab : a ≤ b) (hedges : b ≤ Nat.card T.edgeSet)
    (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y)) (hisol : ∀ x, ∃ y, T.Adj x y) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ ((2:ℝ) - a/b))
        (fun n : ℕ => (extremalNumber n (rootedPower T t) : ℝ)) := by
  classical
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  let s := r*(a+d)+2
  let e := s*(a+d)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes ((a+d+d)*(e*e)+1)
  let : Fact p.Prime := ⟨hprime⟩
  let k₀ := ZMod p
  have hbase : (a+d+d)*(e*e) < Fintype.card k₀ := by simpa [k₀] using hp
  let G := rootedPower T s
  have hc : e ≤ Fintype.card G.edgeSet := by
    rw [← Nat.card_eq_fintype_card, rootedPower_edgeCard T s hroot]
    exact Nat.mul_le_mul_left s hedges
  let E := (Fin.castLEEmb hc).trans (Fintype.equivFin G.edgeSet).symm.toEmbedding
  let u (i : Fin s) : PetalV r a s := .inr (i,⟨0,ha⟩)
  have hdim : Fintype.card (PetalV r a s)*(a+d)+1 < a*e+s := by
    simp only [PetalV,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,e]
    dsimp [s]
    nlinarith
  choose Ψ hΨ rel using fun j : Fin (a+d+1) =>
    exists_graph_interpolation_relation G E u j hbase hdim
  obtain ⟨D,hD⟩ := exists_grid_specialization.{0} Ψ hΨ
  refine ⟨(s*(D+1))^(a+d+1)+1, fun t ht => ?_⟩
  have hfree (K : Type) [Field K] [Algebra k₀ K] [Fintype K] (hK : D < Fintype.card K) :
      ∃ c : CoeffIndex k₀ a e → K, (rootedPower T t).Free (interpolatingHost c d) := by
    obtain ⟨c,hc⟩ := hD K hK
    refine ⟨c, ?_⟩
    rintro ⟨f⟩
    let v (i : Fin t) := taggedCoords (f (.inr (i,⟨0,ha⟩)))
    have hv : Function.Injective v := by
      intro i i' h
      exact congrArg Prod.fst <| Sum.inr.inj <| f.injective <| taggedCoords_injective h
    obtain ⟨j,h,hj⟩ := exists_distinct_rows_of_grid
      (fun j y => aeval (Sum.elim c y) (Ψ j) ≠ 0) hc v hv (show (s*(D+1))^(a+d+1) < t by omega)
    have hrel := rel j K c (f.comp (rootedPower_subCopy T h))
    exact hj hrel
  apply lower_rpow_of_prime_powers hab (Nat.lt_of_lt_of_le ha hab) hprime.one_lt
    (rootedPower T t) (rootedPower_no_isolates T hisol (by omega))
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop D] with k hk hDk
  let K := GaloisField p k
  let : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = p^k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  have hK : D < Fintype.card K := by
    rw [hcard]
    exact lt_trans hDk (Nat.lt_pow_self hprime.one_lt)
  obtain ⟨c,hG⟩ := hfree K hK
  have hh := card_edgeFinset_le_extremalNumber hG
  have hvcard := incidenceVertex_card (Fin (a+d)) (Fin a) (Fin d) K
  have hecard := incidenceHost_natCard_edgeSet (fun (x : Fin (a+d) → K) (z : Fin d → K) => chartPoly c (Fin.append x z))
  simp only [Fintype.card_fin, hcard, ← two_mul] at hvcard
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,hcard] at hecard
  rw [hvcard] at hh
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at hh
  change Nat.card (incidenceHost _).edgeSet ≤ _ at hh
  rw [← Nat.card_eq_fintype_card] at hecard
  rw [hecard] at hh
  simpa only [show 2*(a+d)-a = a+d+d by omega] using hh

end Erdos571
