import Submission.Route713.ShadowAPI

/-!
# A finite cover of the corners failing the unit-shadow tests

A bad ordered pair is a pair that is not `Clean`. Some obstructions also need a
common neighbor of that pair. Their tokens record the actual common neighbor,
not the total choice `cross`. Both kinds of token are controlled by `badMass`
plus the number of ordered edges.
-/

namespace Route713.Robust
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

section Tokens
variable [Fintype V]

/-- Endpoints are ordered, and diagonal pairs are allowed. -/
private noncomputable def badPairs (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact univ.filter fun p => ¬ Clean G p.1 p.2

/-- A wedge retains its common vertex even when there is no uniqueness. -/
private abbrev BadWedge (G : SimpleGraph V) :=
  (p : badPairs G) × G.commonNeighbors p.val.1 p.val.2

private def pairToken {x y : V} (h : ¬ Clean G x y) : badPairs G := by
  classical
  exact ⟨(x,y), mem_filter.mpr ⟨mem_univ _, h⟩⟩

private def wedgeToken {x y z : V} (h : ¬ Clean G x y) (hx : G.Adj x z) (hy : G.Adj y z) :
    BadWedge G :=
  ⟨pairToken h, ⟨z, hx, hy⟩⟩

private theorem card_common_eq_cn (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Fintype.card (G.commonNeighbors x y) = cn G x y := by
  classical
  rw [← Set.toFinset_card]
  apply congrArg Finset.card
  ext z
  simp [mem_commonNeighbors]

private theorem clean_of_unit [DecidableRel G.Adj] {x y : V} (hne : x ≠ y)
    (hn : ¬ G.Adj x y) (hc : cn G x y = 1) : Clean G x y := by
  obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp ((card_common_eq_cn G x y).trans hc)
  refine ⟨⟨hne, w.val, w.property⟩, hn, ?_⟩
  intro a b hxa hya hxb hyb
  exact congrArg Subtype.val ((hw ⟨a, hxa, hya⟩).trans (hw ⟨b, hxb, hyb⟩).symm)

/-- For each non-clean pair of codegree `c`, charge `max 1 c`. This controls
both the number of pairs and the number of wedges. Off the diagonal at unit
codegree, a non-clean pair is necessarily an edge and its charge is just one. -/
private theorem token_bounds [DecidableRel G.Adj] {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    #(badPairs G) ≤ badMass G + Fintype.card V * D ∧
    Fintype.card (BadWedge G) ≤ badMass G + Fintype.card V * D := by
  classical
  let k (p : V × V) := max 1 (cn G p.1 p.2)
  let mass (x y : V) := if x = y ∨ cn G x y ≠ 1 then 1 + cn G x y else 0
  let edge (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have row (x : V) : ∑ y, edge x y = G.degree x := by
    simp [edge, degree, neighborFinset_eq_filter]
  have charge : ∑ p ∈ badPairs G, k p ≤ badMass G + Fintype.card V * D := by
    rw [badPairs, sum_filter]
    calc
      _ ≤ ∑ p : V × V, (mass p.1 p.2 + edge p.1 p.2) := by
        refine sum_le_sum fun ⟨x,y⟩ _ => ?_
        by_cases h : Clean G x y
        · simp [h]
        · rw [if_pos h]
          by_cases hb : x = y ∨ cn G x y ≠ 1
          · simp only [k, mass, if_pos hb]
            omega
          · have hne : x ≠ y := fun e => hb (.inl e)
            have hc : cn G x y = 1 := by by_contra e; exact hb (.inr e)
            have ha : G.Adj x y := by by_contra hn; exact h (clean_of_unit hne hn hc)
            simp [k, mass, edge, ha, hc]
      _ = badMass G + ∑ x, G.degree x := by
        rw [Fintype.sum_prod_type' (fun x y => mass x y + edge x y)]
        simp only [sum_add_distrib, row, badMass, mass]
      _ ≤ badMass G + Fintype.card V * D := by
        apply Nat.add_le_add_left
        simpa using (sum_le_sum (s := (univ : Finset V)) (fun v _ => hd v))
  constructor
  · calc
      #(badPairs G) = ∑ _p ∈ badPairs G, 1 := by simp
      _ ≤ ∑ p ∈ badPairs G, k p := sum_le_sum fun _ _ => le_max_left ..
      _ ≤ _ := charge
  · calc
      Fintype.card (BadWedge G) = ∑ p ∈ badPairs G, Fintype.card (G.commonNeighbors p.1 p.2) := by
        rw [Fintype.card_sigma]
        exact (badPairs G).sum_coe_sort (fun p => Fintype.card (G.commonNeighbors p.1 p.2))
      _ ≤ ∑ p ∈ badPairs G, k p := sum_le_sum fun p _ => (card_common_eq_cn G p.1 p.2).le.trans
        (le_max_right ..)
      _ ≤ _ := charge

end Tokens

/-! ## Six obstruction decoders -/

private abbrev Three (D : ℕ) := Fin D × Fin D × Fin D
private abbrev Four (D : ℕ) := Fin D × Fin D × Fin D × Fin D

/-- In order: pair, triple; opposite sides, grid; adjacent sides, mixed point/side. -/
private abbrev Codes (E W V : Type*) (D : ℕ) :=
  ((E × V × V) ⊕ (V × V × Three D)) ⊕
  ((E × Four D) ⊕ (E × Four D)) ⊕
  ((W × Fin D × Fin D × V) ⊕ (W × Four D))

private def codeCount (B W n D : ℕ) :=
  B * n^2 + n^2 * D^3 + 2 * B * D^4 + W * D^2 * n + W * D^4

private theorem card_codes (E W V : Type*) [Fintype E] [Fintype W] [Fintype V] (D : ℕ) :
    Fintype.card (Codes E W V D) = codeCount (Fintype.card E) (Fintype.card W) (Fintype.card V) D := by
  simp [Codes, Three, Four, codeCount]
  ring

private noncomputable def decode [Fintype V] {D : ℕ} (G : SimpleGraph V) (N : V → Fin D → V) :
    Codes (badPairs G) (BadWedge G) V D → Corner V
  | .inl (.inl (t,c,d)) => ![t.val.1, t.val.2, c, d]
  | .inl (.inr (l,d,i,j,k)) => ![N l i, N l j, N l k, d]
  | .inr (.inl (.inl (t,i,j,k,r))) =>
    ![N t.val.1 i, N t.val.1 j, N t.val.2 k, N t.val.2 r]
  | .inr (.inl (.inr (t,i,j,k,r))) =>
    let l := N t.val.1 i; let l' := N t.val.1 j
    let m := N t.val.2 k; let m' := N t.val.2 r
    ![cross G l m, cross G l m', cross G l' m, cross G l' m']
  | .inr (.inr (.inl (w,i,j,d))) =>
    ![w.2.val, N w.1.val.1 i, N w.1.val.2 j, d]
  | .inr (.inr (.inr (w,i,j,k,r))) =>
    let m := N w.1.val.2 j
    ![w.1.val.1, N w.2.val i, N m k, N m r]

/-- Close the output under all coordinate selections, not just permutations:
`Spans` does not require every listed vertex to be used. -/
private noncomputable def shadow {A : Type*} [Fintype A] (f : A → Corner V) : Finset (Corner V) := by
  classical
  exact univ.image fun t : A × (Fin 4 → Fin 4) => f t.1 ∘ t.2

private theorem card_shadow {A : Type*} [Fintype A] (f : A → Corner V) :
    #(shadow f) ≤ 256 * Fintype.card A := by
  classical
  unfold shadow
  convert Finset.card_image_le using 1
  simp [Nat.mul_comm]

private theorem mem_shadow {A : Type*} [Fintype A] {f : A → Corner V} {u : Corner V}
    (z : A) {a b c d : V} (hz : f z = ![a,b,c,d]) (h : Spans u a b c d) : u ∈ shadow f := by
  classical
  have H (i : Fin 4) : ∃ j, (f z) j = u i := by
    rw [hz]
    rcases h i with hi | hi | hi | hi
    · exact ⟨0, hi.symm⟩
    · exact ⟨1, hi.symm⟩
    · exact ⟨2, hi.symm⟩
    · exact ⟨3, hi.symm⟩
  choose g hg using H
  exact mem_image.mpr ⟨(z,g), mem_univ _, funext hg⟩

private theorem safe_of_not_shadow [Fintype V] [DecidableRel G.Adj] {D : ℕ} {N : V → Fin D → V}
    (nb : ∀ ⦃x y⦄, G.Adj x y → ∃ i, N x i = y) {u : Corner V}
    (hu : u ∉ shadow (decode G N)) : Safe G u := by
  classical
  constructor
  · intro a b c d cov
    by_contra h
    exact hu (mem_shadow (.inl (.inl (pairToken h,c,d))) rfl cov)
  · intro a b c d l cov ha hb hc
    obtain ⟨i, hi⟩ := nb ha
    obtain ⟨j, hj⟩ := nb hb
    obtain ⟨k, hk⟩ := nb hc
    exact hu (mem_shadow (.inl (.inr (l,d,i,j,k))) (by simp [decode, hi, hj, hk]) cov)
  · intro a b c d l m cov ha hb hc hd
    by_contra h
    obtain ⟨i, hi⟩ := nb ha
    obtain ⟨j, hj⟩ := nb hb
    obtain ⟨k, hk⟩ := nb hc
    obtain ⟨r, hr⟩ := nb hd
    exact hu (mem_shadow (.inr (.inl (.inl (pairToken h,i,j,k,r))))
      (by simp [decode, pairToken, hi, hj, hk, hr]) cov)
  · intro a b c d l m cov hla hlb hma hmc
    by_contra h
    obtain ⟨i, hi⟩ := nb hlb
    obtain ⟨j, hj⟩ := nb hmc
    exact hu (mem_shadow (.inr (.inr (.inl (wedgeToken h hla hma,i,j,d))))
      (by simp [decode, wedgeToken, pairToken, hi, hj]) cov)
  · intro l l' m m' p q cov ha hb hc hd
    by_contra h
    obtain ⟨i, hi⟩ := nb ha
    obtain ⟨j, hj⟩ := nb hb
    obtain ⟨k, hk⟩ := nb hc
    obtain ⟨r, hr⟩ := nb hd
    exact hu (mem_shadow (.inr (.inl (.inr (pairToken h,i,j,k,r))))
      (by simp [decode, pairToken, hi, hj, hk, hr]) cov)
  · intro a b c d p l m cov hal hpl hlb hpm hmc hmd
    by_contra h
    obtain ⟨i, hi⟩ := nb hlb
    obtain ⟨j, hj⟩ := nb hpm
    obtain ⟨k, hk⟩ := nb hmc
    obtain ⟨r, hr⟩ := nb hmd
    exact hu (mem_shadow (.inr (.inr (.inr (wedgeToken h hal hpl,i,j,k,r))))
      (by simp [decode, wedgeToken, pairToken, hi, hj, hk, hr]) cov)

private theorem enumerate_neighbors [Fintype V] [DecidableRel G.Adj] {D : ℕ}
    (hd : ∀ x, G.degree x ≤ D) :
    ∃ N : V → Fin D → V, ∀ ⦃x y⦄, G.Adj x y → ∃ i, N x i = y := by
  classical
  let f (x : V) := Fintype.equivFin (G.neighborSet x)
  let N (x : V) (i : Fin D) := if h : i.val < Fintype.card (G.neighborSet x) then
    ((f x).symm ⟨i.val,h⟩).val else x
  refine ⟨N, fun {x y} hxy => ?_⟩
  let v : G.neighborSet x := ⟨y,hxy⟩
  let k := f x v
  have hk : k.val < Fintype.card (G.neighborSet x) := k.isLt
  refine ⟨⟨k.val, hk.trans_le ((G.card_neighborSet_eq_degree x) ▸ hd x)⟩, ?_⟩
  dsimp only [N]
  rw [dif_pos hk]
  exact congrArg Subtype.val ((f x).symm_apply_apply v)

/-- Raw cover size, with separate counts for ordinary and wedged tokens. -/
private theorem raw_cover [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    ∃ s : Finset (Corner V), (∀ u, u ∉ s → Safe G u) ∧
      #s ≤ 256 * codeCount #(badPairs G) (Fintype.card (BadWedge G)) (Fintype.card V) D := by
  classical
  obtain ⟨N, nb⟩ := enumerate_neighbors hd
  refine ⟨shadow (decode G N), fun _ hu => safe_of_not_shadow nb hu, ?_⟩
  simpa only [card_codes, Fintype.card_coe] using card_shadow (decode G N)

/-- On `q²` vertices with maximum degree at most `2*q`, all corners outside
this finite exceptional set pass every test of `Safe`. No codegree bound or
forbidden-subgraph hypothesis is required. -/
theorem safe_cover_sq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (q D : ℕ)
    (hn : Fintype.card V = q^2) (hD : D ≤ 2*q) (hd : ∀ v, G.degree v ≤ D) :
    ∃ s : Finset (Corner V), (∀ u, u ∉ s → Safe G u) ∧
      #s ≤ 1000000 * (badMass G * q^4 + q^7) := by
  classical
  have hd' (v : V) : G.degree v ≤ 2*q := (hd v).trans hD
  obtain ⟨s, hs, hcard⟩ := raw_cover hd'
  obtain ⟨hB, hW⟩ := token_bounds hd'
  rw [hn] at hcard hB hW
  refine ⟨s, hs, hcard.trans ?_⟩
  let M := badMass G + q^2 * (2*q)
  calc
    256 * codeCount #(badPairs G) (Fintype.card (BadWedge G)) (q^2) (2*q) ≤
        256 * codeCount M M (q^2) (2*q) := by unfold codeCount; gcongr
    _ = 13568 * (badMass G * q^4) + 29184 * q^7 := by unfold M codeCount; ring
    _ ≤ 1000000 * (badMass G * q^4 + q^7) := by rw [Nat.mul_add]; gcongr <;> norm_num

end Route713.Robust
