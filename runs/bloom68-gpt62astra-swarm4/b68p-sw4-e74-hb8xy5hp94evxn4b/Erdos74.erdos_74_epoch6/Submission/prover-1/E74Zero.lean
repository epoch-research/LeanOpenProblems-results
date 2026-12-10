import Submission.E74Common

/-! A failure of bipartiteness on a bounded neighborhood of finitely many
centers has a witness of bounded order. For each putative assignment of
colors on the centers we retain two walks and the edge they fail to color. -/

open SimpleGraph

namespace E74

variable {V : Type*}

private def altern : ℕ → Fin 2 → Fin 2
  | 0, t => t
  | n+1, t => if altern n t = 0 then 1 else 0

private theorem color_walk {G : SimpleGraph V} {S : Finset V} {c : V → Fin 2}
    (hc : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y)
    {x y : V} (p : G.Walk x y) (hs : ∀ v ∈ p.support, v ∈ S) :
    c x = altern p.length (c y) := by
  induction p with
  | nil => rfl
  | @cons a b z e q ih =>
    have hq : ∀ v ∈ q.support, v ∈ S := fun v hv => hs v (by simp [hv])
    have hab := hc (hs a (by simp)) (hq b (by simp)) e
    have hflip : c a = (if c b = 0 then 1 else 0) := by
      generalize c a = u at *; generalize c b = v at *
      fin_cases u <;> fin_cases v <;> simp_all
    simpa only [Walk.length_cons, altern, ← ih hq] using hflip

/-- A small certificate that a bounded neighborhood of finitely many
vertices cannot be properly bicolored. -/
theorem near_obstruction_zero (G : SimpleGraph V) (r m : ℕ) (B : Finset V)
    (hB : B.card ≤ m) (h : ¬Good G (Near G r B) 0) :
    ∃ W : Finset V, W.card ≤ (2^m)*(2*r+2) ∧ ¬Good G (W : Set V) 0 := by
  classical
  let N := Near G r B
  have anchors (x : N) : ∃ b : ↥B, ∃ p : G.Walk x.val b.val, p.length ≤ r := by
    obtain ⟨b, hb, p, hp⟩ := x.property
    exact ⟨⟨b, hb⟩, p, hp⟩
  choose b p hp using anchors
  let P (a : ↥B → Fin 2) (v : N) : Fin 2 := altern (p v).length (a (b v))
  have bad (a : ↥B → Fin 2) : ∃ x y : N, G.Adj x.val y.val ∧ P a x = P a y := by
    by_contra! hn
    apply h
    let c (v : V) : Fin 2 := if hv : v ∈ N then P a ⟨v, hv⟩ else 0
    refine ⟨c, ∅, by simp, ?_⟩
    intro x y hx hy e hxy
    apply False.elim
    exact hn ⟨x,hx⟩ ⟨y,hy⟩ e (by simpa [c, show x ∈ N from hx, show y ∈ N from hy] using hxy)
  choose x y he hedge using bad
  let Q (a : ↥B → Fin 2) := (p (x a)).support.toFinset ∪ (p (y a)).support.toFinset
  let W := Finset.univ.biUnion Q
  have sv (v : N) : (p v).support.toFinset.card ≤ r+1 :=
    (p v).support.toFinset_card_le.trans (by simpa using Nat.add_le_add_right (hp v) 1)
  refine ⟨W, ?_, ?_⟩
  · calc
      W.card ≤ Finset.univ.card * (2*r+2) := Finset.card_biUnion_le_card_mul _ Q _ (by
        intro a _ha
        exact (Finset.card_union_le _ _).trans (by have := sv (x a); have := sv (y a); omega))
      _ ≤ (2^m)*(2*r+2) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        gcongr
        norm_num
  · rintro ⟨c,E,hc,hE⟩
    have hnil : E = ∅ := Finset.card_eq_zero.mp (by omega)
    have proper : ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y := by
      intro u v hu hv eu hmono
      simp [hnil] at *
      exact hE hu hv eu hmono
    let a : ↥B → Fin 2 := fun z => c z.val
    have hx : ∀ v ∈ (p (x a)).support, v ∈ W := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_union_left _ (by simpa using hv)⟩
    have hy : ∀ v ∈ (p (y a)).support, v ∈ W := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_union_right _ (by simpa using hv)⟩
    have hx' : c (x a).val = P a (x a) := color_walk proper (p _) hx
    have hy' : c (y a).val = P a (y a) := color_walk proper (p _) hy
    exact proper (hx _ (by simp)) (hy _ (by simp)) (he a) (hx'.trans ((hedge a).trans hy'.symm))

end E74
