import Submission.Erdos672ClassRank
import Submission.Erdos672Grouping

/-!
# Seven indices require at least three valuation classes

A hypothetical primitive square-product AP cannot color seven consecutive
indices by only two small-prime valuation classes: a finite two-color lemma
forces a 4-term index progression whose classes pair, so its four-factor
product is a square, contrary to the formalized Euler descent.  Thus the
small-prime valuation rank is at least two when `k ≥ 7`.
-/

set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672RankSeven

/-- Equal small valuation classes yield a square product of the two terms. -/
theorem pair_product_square_of_equal_class {k n d q i j : ℕ}
    (hn : 0 < n) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^2)
    (hi : i < k) (hj : j < k)
    (hclass : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+i*d) : ZMod 2) = padicValNat r (n+j*d)) :
    IsSquare ((n+i*d)*(n+j*d)) := by
  obtain ⟨x,hx⟩ := Erdos672Classes.ap_equal_small_class_implies_ratio_power
    Nat.prime_two hn (by omega : 0 < k) hcop hprod hi hj hclass
  have hq : IsSquare ((((n+i*d : ℕ) : ℚ))*(((n+j*d : ℕ) : ℚ))) := by
    refine ⟨(((n+j*d : ℕ) : ℚ))*x, ?_⟩
    rw [hx]
    ring
  apply Rat.isSquare_natCast_iff.mp
  simpa only [Nat.cast_mul] using hq

/-- Seven classes satisfying the actual valuation equalities cannot be
encoded with only two Boolean colors. -/
theorem no_two_colors_on_seven {k n d q : ℕ}
    (hk : 7 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^2)
    (f : Fin 7 → Bool)
    (hclass : ∀ i j : Fin 7, f i=f j → ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+i.val*d) : ZMod 2) = padicValNat r (n+j.val*d)) : False := by
  let T : Fin 7 → ℕ := fun i => n+i.val*d
  have hs (i j : Fin 7) (hc : f i=f j) : IsSquare (T i*T j) := by
    apply pair_product_square_of_equal_class hn hcop hprod (by have := i.isLt; omega)
      (by have := j.isLt; omega)
    exact hclass i j hc
  have hno (a h : ℕ) (hh : 0 < h) (ha : a+3*h < 7) :
      ¬ Erdos672Grouping.Pairable
        (f ⟨a,by omega⟩) (f ⟨a+h,by omega⟩)
        (f ⟨a+2*h,by omega⟩) (f ⟨a+3*h,ha⟩) := by
    let i0 : Fin 7 := ⟨a,by omega⟩
    let i1 : Fin 7 := ⟨a+h,by omega⟩
    let i2 : Fin 7 := ⟨a+2*h,by omega⟩
    let i3 : Fin 7 := ⟨a+3*h,ha⟩
    change ¬ Erdos672Grouping.Pairable (f i0) (f i1) (f i2) (f i3)
    intro hp
    have hsall : IsSquare ((n+a*d)*(n+(a+h)*d)*(n+(a+2*h)*d)*(n+(a+3*h)*d)) := by
      rcases hp with ⟨h01,h23⟩ | ⟨h02,h13⟩ | ⟨h03,h12⟩
      · have H := (hs i0 i1 h01).mul (hs i2 i3 h23)
        have heq : (n+a*d)*(n+(a+h)*d)*(n+(a+2*h)*d)*(n+(a+3*h)*d) =
            T i0*T i1*(T i2*T i3) := by dsimp [T,i0,i1,i2,i3]; ring
        rw [heq]
        exact H
      · have H := (hs i0 i2 h02).mul (hs i1 i3 h13)
        have heq : (n+a*d)*(n+(a+h)*d)*(n+(a+2*h)*d)*(n+(a+3*h)*d) =
            T i0*T i2*(T i1*T i3) := by dsimp [T,i0,i1,i2,i3]; ring
        rw [heq]
        exact H
      · have H := (hs i0 i3 h03).mul (hs i1 i2 h12)
        have heq : (n+a*d)*(n+(a+h)*d)*(n+(a+2*h)*d)*(n+(a+3*h)*d) =
            T i0*T i3*(T i1*T i2) := by dsimp [T,i0,i1,i2,i3]; ring
        rw [heq]
        exact H
    obtain ⟨z,hz⟩ := hsall.exists_sq
    apply ConcordantDescent.euler_four_square_product (n+a*d) (h*d) z
      (by positivity) (by positivity)
    convert hz using 1 <;> ring
  rcases Erdos672Grouping.seven_two_colour_pairing f with h0 | h1 | h2 | h3 | h4
  · exact hno 0 1 (by omega) (by omega) (by simpa using h0)
  · exact hno 1 1 (by omega) (by omega) (by simpa using h1)
  · exact hno 2 1 (by omega) (by omega) (by simpa using h2)
  · exact hno 3 1 (by omega) (by omega) (by simpa using h3)
  · exact hno 0 2 (by omega) (by omega) (by simpa using h4)

#print axioms pair_product_square_of_equal_class

/-- A hypothetical square-product witness of length at least seven has
small-prime valuation rank at least two. -/
theorem hypothetical_square_rank_at_least_two {k n d q : ℕ}
    (hk : 7 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^2) :
    2 ≤ Erdos672RankZeroSum.apValueRank k n d 2 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra! hrank
  let v : ℕ → Nat.primesBelow k → ZMod 2 :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod 2)
  let V := Submodule.span (ZMod 2) (v '' (Finset.range k : Set ℕ))
  letI : Fintype V := Fintype.ofFinite V
  have hrank' : Module.finrank (ZMod 2) V ≤ 1 := by
    simpa [Erdos672RankZeroSum.apValueRank, Erdos672RankZeroSum.valueRank, V, v] using
      (show Erdos672RankZeroSum.apValueRank k n d 2 ≤ 1 by omega)
  have hcardeq : Fintype.card V = 2^Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V)]
    simp
  have hcard : Fintype.card V ≤ 2 := by
    rw [hcardeq]
    have hdim : Module.finrank (ZMod 2) V = 0 ∨ Module.finrank (ZMod 2) V = 1 := by omega
    rcases hdim with h0 | h1
    · simp [h0]
    · simp [h1]
  let enc : V → Bool := fun x => finTwoEquiv (Fin.castLE hcard (Fintype.equivFin V x))
  have henc : Function.Injective enc :=
    finTwoEquiv.injective.comp ((Fin.castLE_injective hcard).comp (Fintype.equivFin V).injective)
  let lift (i : Fin 7) : V := ⟨v i.val, Submodule.subset_span
    ⟨i.val,Finset.mem_range.mpr (by have := i.isLt; omega),rfl⟩⟩
  let f : Fin 7 → Bool := fun i => enc (lift i)
  apply no_two_colors_on_seven hk hn hd hcop hprod f
  intro i j hc r hr
  change enc (lift i) = enc (lift j) at hc
  have hv : (lift i : Nat.primesBelow k → ZMod 2) =
      (lift j : Nat.primesBelow k → ZMod 2) :=
    congrArg (fun x : V => (x : Nat.primesBelow k → ZMod 2)) (henc hc)
  simpa [lift,v] using congrFun hv ⟨r,hr⟩

#print axioms hypothetical_square_rank_at_least_two

#print axioms no_two_colors_on_seven

end Erdos672RankSeven
