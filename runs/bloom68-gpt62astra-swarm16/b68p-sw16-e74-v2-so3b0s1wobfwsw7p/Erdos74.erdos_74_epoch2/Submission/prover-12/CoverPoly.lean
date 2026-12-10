import Mathlib

/-! A polynomial witness for two-colorability near a finite set of centers.
Choose one short walk between each pair of centers, in each parity in which
such a walk exists. A coloring of the union of these walks respects *all* the
short parity relations on the centers, and therefore extends to their balls.
-/
namespace E74
open SimpleGraph
variable {V : Type*}

private lemma walk_color_parity {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (c : V → Bool) (W : Finset V) (hp : ∀ x ∈ p.support, x ∈ W)
    (hc : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y) :
    ((c u).toNat + p.length) % 2 = (c v).toNat := by
  induction p with
  | @nil a => simp [Nat.mod_eq_of_lt (Bool.toNat_lt _)]
  | @cons a b d ab p ih =>
    have hb : ∀ z ∈ p.support, z ∈ W := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    have ih' := ih hb
    have hab := hc a (hp a (by simp)) b (hb b p.start_mem_support) ab
    rw [Walk.length_cons]
    cases ha : c a <;> cases hbb : c b <;> simp_all <;> omega

/-- Vertex count in the bounded witness for the radius-`r` neighborhood of `s` centers. -/
def coverPolyBound (r s : ℕ) : ℕ := s * (s * 2) * (2*r+2)

theorem coverColorPoly (G : SimpleGraph V) (S : Set V) (T : Finset V) (r : ℕ)
    (hcov : ∀ x ∈ S, ∃ t ∈ T, ∃ p : G.Walk x t, p.length ≤ r)
    (hsmall : ∀ W : Finset V, W.card ≤ coverPolyBound r T.card →
      ∃ c : V → Bool, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y) :
    ∃ c : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  let I := T ×ˢ (T ×ˢ Finset.range 2)
  let P (i : V × V × ℕ) := ∃ p : G.Walk i.1 i.2.1, p.length ≤ 2*r+1 ∧ p.length % 2 = i.2.2
  let parts (i : V × V × ℕ) : Finset V := if h : P i then h.choose.support.toFinset else ∅
  let W := I.biUnion parts
  have hW : W.card ≤ coverPolyBound r T.card := by
    calc W.card ≤ I.card * (2*r+2) := by
            apply Finset.card_biUnion_le_card_mul
            intro i _
            dsimp [parts]
            split
            next h =>
              exact (List.toFinset_card_le _).trans ((by rw [Walk.length_support]; omega) : h.choose.support.length ≤ 2 * r + 2)
            next => simp
         _ = coverPolyBound r T.card := by simp [coverPolyBound, I]
  obtain ⟨c₀, hc₀⟩ := hsmall W hW
  have short {a b : V} (ha : a ∈ T) (hb : b ∈ T) (p : G.Walk a b) (hlen : p.length ≤ 2*r+1) :
      ((c₀ a).toNat + p.length) % 2 = (c₀ b).toNat := by
    let i : V × V × ℕ := (a,b,p.length % 2)
    have hi : i ∈ I := by simp [i,I,ha,hb, Nat.mod_lt _ (by decide : 0 < 2)]
    have h : P i := ⟨p,hlen,rfl⟩
    have hw (z : V) (hz : z ∈ h.choose.support) : z ∈ W := by
      apply Finset.mem_biUnion.mpr
      refine ⟨i, hi, ?_⟩
      simpa [parts, h] using hz
    have he := walk_color_parity h.choose c₀ W hw hc₀
    have hpar : h.choose.length % 2 = p.length % 2 := h.choose_spec.2
    change ((c₀ a).toNat + h.choose.length) % 2 = (c₀ b).toNat at he
    omega
  choose t ht q hq using hcov
  let outColor (x : V) := if hx : x ∈ S then
    decide (((c₀ (t x hx)).toNat + (q x hx).length) % 2 = 1) else false
  refine ⟨outColor, ?_⟩
  intro x hx y hy xy
  let p := ((q x hx).reverse.append (G := G) (Walk.cons xy (q y hy)))
  have hp : p.length = (q x hx).length + ((q y hy).length + 1) := by simp [p]
  have hlen : p.length ≤ 2*r+1 := by have := hq x hx; have := hq y hy; omega
  have hs := short (ht x hx) (ht y hy) p hlen
  simp only [outColor, hx,hy, ↓reduceDIte]
  have h₁ := (c₀ (t x hx)).toNat_lt
  have h₂ := (c₀ (t y hy)).toNat_lt
  intro hh
  simp only [decide_eq_decide] at hh
  omega

end E74
