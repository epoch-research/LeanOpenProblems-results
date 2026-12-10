import Submission.FiberDigits

/-! # Deterministic same-key mass in a physical rolling chart -/

namespace Erdos66.Roll.Chart
open Finset
noncomputable section
open scoped Classical
variable (c : Chart)

/-- All supported first digits at a cyclic target (signed so the input carry may be removed). -/
def loopHits (j : ℕ) (t : ℤ) : Finset ℕ :=
  (range (c.slot j).r).filter fun x => ((c.slot j).lab x).isSome ∧
    ((c.slot j).lab (((t - x) % ((c.slot j).r : ℤ)).toNat)).isSome

/-- Overcount all loops: drop every equality of active labels, retain only support plus
identical low prefix and high quotient. This removes all dependence on hash palette sizes. -/
def coarseLoops (n i : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun ab => c.validAt i ab.1 ∧ c.validAt i ab.2 ∧
    ab.1 % c.place (c.lo i) = ab.2 % c.place (c.lo i) ∧
    ab.1 / c.place (c.hi i) = ab.2 / c.place (c.hi i)

private theorem partner_sum (r x y : ℕ) :
    (((((x + y : ℕ) : ℤ) - ((x % r : ℕ) : ℤ)) % (r : ℤ)).toNat) = y % r := by
  have e : ((x % r : ℕ) : ℤ) + (r : ℤ) * ((x / r : ℕ) : ℤ) = x := by exact_mod_cast Nat.mod_add_div x r
  rw [show (((x+y : ℕ) : ℤ) - ((x % r : ℕ) : ℤ)) = (y : ℤ) + (r : ℤ)*((x / r : ℕ) : ℤ) by
    rw [Nat.cast_add]; linarith, Int.add_mul_emod_self_left, ← Int.natCast_emod, Int.toNat_natCast]

def possibleHit (j n : ℕ) : Finset ℕ :=
  c.loopHits j ((n / c.place j : ℕ) : ℤ) ∪ c.loopHits j (((n / c.place j : ℕ) : ℤ)-1)

theorem possibleHit_of_sum {a b n j} (hab : a+b=n)
    (h₁ : ((c.slot j).lab (c.digit a j)).isSome) (h₂ : ((c.slot j).lab (c.digit b j)).isSome) :
    c.digit a j ∈ c.possibleHit j n := by
  have h : c.digit a j ∈ c.loopHits j (((a/c.place j + b/c.place j : ℕ) : ℤ)) := by
    refine mem_filter.mpr ⟨mem_range.mpr (c.digit_lt a j),h₁,?_⟩
    simpa only [digit,partner_sum] using h₂
  have hd := Nat.add_div (a := a) (b := b) (c.place_pos j)
  rw [hab] at hd
  split_ifs at hd with ht
  · apply mem_union_right
    have e : ((n / c.place j : ℕ) : ℤ) - 1 = ((a / c.place j + b / c.place j : ℕ) : ℤ) := by
      rw [hd,Nat.cast_add,Nat.cast_one]; ring
    simpa only [e] using h
  · apply mem_union_left
    simpa only [hd,Nat.add_zero] using h

/-- For a fixed target and identical high quotients, the common quotient is fixed,
not a choice over all physical cells. -/
theorem common_top {a b p n : ℕ} (hp : 0 < p) (hab : a+b=n) (he : a/p=b/p) :
    a/p = n/p/2 := by
  have h := Nat.add_div (a := a) (b := b) hp
  rw [hab,← he] at h
  split_ifs at h <;> omega

/-- Finite uniform upper bound for the whole same-stage loop mass. Only physical cyclic
support counts in the *active window* enter: never the number of retired slots. -/
theorem coarseLoops_le (n i : ℕ) (U : ℕ → ℕ) (hU : ∀ j ∈ c.active i, ∀ t : ℤ,
    #(c.loopHits j t) ≤ U j) :
    #(c.coarseLoops n i) ≤ 2 * ∏ j ∈ c.active i, 2 * U j := by
  let P := c.place (c.lo i)
  let J := c.active i
  let H := c.place (c.hi i)
  let D := c.coarseLoops n i
  have facts (z : D) : z.1.1 + z.1.2 = n ∧ c.validAt i z.1.1 ∧ c.validAt i z.1.2 ∧
      z.1.1 % P = z.1.2 % P ∧ z.1.1 / H = z.1.2 / H := by
    obtain ⟨h,E⟩ := mem_filter.mp z.2
    exact ⟨HasAntidiagonal.mem_antidiagonal.mp h,E⟩
  have hcard (j : J) : #(c.possibleHit j n) ≤ 2*U j :=
    (card_union_le _ _).trans (by have := hU j j.2 ((n / c.place j : ℕ) : ℤ)
                                  have := hU j j.2 (((n / c.place j : ℕ) : ℤ)-1); omega)
  let carry (z : D) : Fin 2 := ⟨(z.1.1%P + z.1.2%P)/P, (Nat.div_lt_iff_lt_mul (c.place_pos _)).mpr (by
    have := Nat.mod_lt z.1.1 (c.place_pos (c.lo i)); have := Nat.mod_lt z.1.2 (c.place_pos (c.lo i))
    dsimp [P] at *; omega)⟩
  let dig (z : D) (j : J) : c.possibleHit j n :=
    ⟨c.digit z.1.1 j, c.possibleHit_of_sum (facts z).1 ((facts z).2.1 j j.2) ((facts z).2.2.1 j j.2)⟩
  let enc (z : D) : (Fin 2 × ((j : J) → ↥(c.possibleHit j n))) := (carry z,dig z)
  have carry_prop (z : D) : n%P + P*(carry z).val = z.1.1%P + z.1.1%P := by
    have hc := Nat.mod_add_div (z.1.1%P + z.1.2%P) P
    rw [← Nat.add_mod,(facts z).1] at hc
    calc n%P + P*(carry z).val = z.1.1%P+z.1.2%P := hc
         _ = _ := by rw [(facts z).2.2.2.1]
  have inj : Function.Injective enc := by
    intro x y hxy
    have E := congrArg (fun z : Fin 2 × ((j : J) → ↥(c.possibleHit j n)) => z.1.val) hxy
    change (carry x).val = (carry y).val at E
    have e₁ := carry_prop x; have e₂ := carry_prop y
    rw [E] at e₁
    have eb : x.1.1%P = y.1.1%P := by omega
    have et := (common_top (c.place_pos _) (facts x).1 (facts x).2.2.2.2).trans
      (common_top (c.place_pos _) (facts y).1 (facts y).2.2.2.2).symm
    have eQ := c.quotient_eq_of_digits (c.hlo i) et (fun j jl jh =>
      congrArg (fun z : Fin 2 × ((j : J) → ↥(c.possibleHit j n)) =>
        (z.2 ⟨j,mem_Ico.mpr ⟨jl,jh⟩⟩).val) hxy)
    change x.1.1/P = y.1.1/P at eQ
    have e1 := Nat.mod_add_div x.1.1 P
    rw [eQ,eb,Nat.mod_add_div] at e1
    have hx := (facts x).1; have hy := (facts y).1
    exact Subtype.ext (Prod.ext e1.symm (by omega))
  calc
    #D = Fintype.card (↥D) := by simp
    _ ≤ Fintype.card (Fin 2 × ((j : J) → ↥(c.possibleHit j n))) := Fintype.card_le_of_injective enc inj
    _ = 2 * ∏ j : J, #(c.possibleHit j n) := by simp only [Fintype.card_prod,Fintype.card_fin,
      Fintype.card_pi,Fintype.card_coe]
    _ ≤ 2 * ∏ j : J, 2 * U j := Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun j _ => hcard j)
    _ = _ := by congr 1; exact (Finset.prod_subtype J (fun _ => Iff.rfl) (fun j => 2*U j)).symm

theorem same_key_mem_coarse {n a b : ℕ} {u : Key} (hn : a+b=n) (ha : c.inFiber u a) (hb : c.inFiber u b) :
    (a,b) ∈ c.coarseLoops n u.i := by
  obtain ⟨_,_,htA,hlA,hsA,_⟩ := c.inFiber_properties ha
  obtain ⟨_,_,htB,hlB,hsB,_⟩ := c.inFiber_properties hb
  refine mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hn,fun j hj => ?_,fun j hj => ?_, hlA.trans hlB.symm,htA.trans htB.symm⟩
  · rw [hsA j hj]; rfl
  · rw [hsB j hj]; rfl

/-- Aggregation over all realized equal-key rows. This also bounds arbitrary thinnings of loops,
regardless of whether actual weights or independent-product weights are used. -/
theorem sum_diagonal_le (n : ℕ) (D : Finset (ℕ × ℕ)) (V : Finset Key) (I : Finset ℕ) (U : ℕ → ℕ)
    (hD : D ⊆ antidiagonal n) (hV : ∀u∈V,u.i∈I)
    (hU : ∀i∈I, ∀j∈c.active i, ∀t:ℤ, #(c.loopHits j t) ≤ U j) :
    (∑ u ∈ V, #(D.filter fun ab => c.key ab.1=some u ∧ c.key ab.2=some u)) ≤
    ∑ i ∈ I, 2 * ∏ j ∈ c.active i, 2*U j := by
  let A (u : Key) := D.filter fun ab => c.key ab.1=some u ∧ c.key ab.2=some u
  have Hd : (V:Set Key).PairwiseDisjoint A := by
    intro u hu v hv hne
    refine disjoint_left.mpr fun ab h h' => ?_
    exact hne (Option.some_inj.mp ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h').2.1))
  have sub : V.biUnion A ⊆ I.biUnion (c.coarseLoops n) := by
    intro ab hab
    obtain ⟨u,hu,hA⟩ := mem_biUnion.mp hab
    obtain ⟨hab,ha,hb⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨u.i,hV u hu,c.same_key_mem_coarse (HasAntidiagonal.mem_antidiagonal.mp (hD hab)) ha hb⟩
  calc
    _ = #(V.biUnion A) := (card_biUnion Hd).symm
    _ ≤ #(I.biUnion (c.coarseLoops n)) := card_le_card sub
    _ ≤ ∑ i∈I,#(c.coarseLoops n i) := card_biUnion_le
    _ ≤ _ := sum_le_sum fun i hi => c.coarseLoops_le n i U (hU i hi)

end
end Erdos66.Roll.Chart
