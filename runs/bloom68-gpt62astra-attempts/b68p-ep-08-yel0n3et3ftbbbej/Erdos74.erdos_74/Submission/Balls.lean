import Submission.Common

/-!
# Two-coloring a finite union of graph balls

Short closed walks control parity within a ball. Distinct balls either have no edge
between them, or their centers are close enough to merge after increasing the radius.
-/

namespace Erdos74Proof

open SimpleGraph

variable {V : Type*}

/-- The length budget for at most `k` balls of radius `r`. Merging two centers
increases the radius to `3 * r + 1`, which triples the factor `2 * r + 1`. -/
def ballBound (k r : ℕ) : ℕ := 3 ^ k * (2 * r + 1)

/-- Joining two radius-`r` walks by an edge gives a short walk between their centers. -/
private lemma bridge_length_le {G : SimpleGraph V} {r : ℕ} {a b x y : V}
    (p : G.Walk a x) (q : G.Walk b y) (hxy : G.Adj x y)
    (hp : p.length ≤ r) (hq : q.length ≤ r) :
    ((p.concat hxy).append q.reverse).length ≤ 2 * r + 1 := by
  rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
  omega

/-- On the ball, use the parity of one chosen short walk; elsewhere the value is arbitrary. -/
private noncomputable def ballColor (G : SimpleGraph V) (r : ℕ) (a x : V) : Fin 2 := by
  classical
  exact if hx : Near G r a x then ⟨hx.choose.length % 2, Nat.mod_lt _ (by decide)⟩ else 0

private lemma ballColor_ne {G : SimpleGraph V} {r : ℕ} {a x y : V}
    (heven : ShortEven G (2 * r + 1)) (hx : Near G r a x) (hy : Near G r a y)
    (hxy : G.Adj x y) : ballColor G r a x ≠ ballColor G r a y := by
  let p := hx.choose
  let q := hy.choose
  have he := heven a _ (bridge_length_le p q hxy hx.choose_spec hy.choose_spec)
  rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, Nat.even_iff] at he
  intro h
  have hpar : p.length % 2 = q.length % 2 := by
    simpa only [ballColor, dif_pos hx, dif_pos hy] using congrArg Fin.val h
  omega

/-- If centers are separated, the two endpoints of any covered edge must select
    the same center, so the individual ball colorings fit together. -/
private lemma color_separated (G : SimpleGraph V) (r : ℕ) (S : Finset V)
    (heven : ShortEven G (2 * r + 1))
    (hsep : ¬ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Near G (2 * r + 1) a b) :
    ∃ c : V → Fin 2, ∀ ⦃x y⦄, (∃ a ∈ S, Near G r a x) →
      (∃ b ∈ S, Near G r b y) → G.Adj x y → c x ≠ c y := by
  classical
  let c (x : V) := if hx : ∃ a ∈ S, Near G r a x then ballColor G r hx.choose x else 0
  refine ⟨c, ?_⟩
  intro x y hx hy hxy
  have hcenters : hx.choose = hy.choose := by
    by_contra hne
    obtain ⟨p, hp⟩ := hx.choose_spec.2
    obtain ⟨q, hq⟩ := hy.choose_spec.2
    exact hsep ⟨_, hx.choose_spec.1, _, hy.choose_spec.1, hne, _, bridge_length_le p q hxy hp hq⟩
  simp only [c, dif_pos hx, dif_pos hy, hcenters]
  exact ballColor_ne heven (hcenters ▸ hx.choose_spec.2) hy.choose_spec.2 hxy

/-- The vertices within radius `r` of at most `k` centers can be two-colored
provided every closed walk up to length `ballBound k r` is even. -/
lemma color_near {V : Type*} (G : SimpleGraph V) (k r : ℕ) (S : Finset V)
    (hs : S.card ≤ k) (heven : ShortEven G (ballBound k r)) :
    ∃ c : V → Fin 2, ∀ ⦃x y⦄, (∃ a ∈ S, Near G r a x) →
      (∃ b ∈ S, Near G r b y) → G.Adj x y → c x ≠ c y := by
  classical
  induction k generalizing r S with
  | zero =>
    have hS := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    subst S
    exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    by_cases hclose : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Near G (2 * r + 1) a b
    · obtain ⟨a, ha, b, hb, hab, habNear⟩ := hclose
      have hcard : (S.erase b).card ≤ k := by
        have := Finset.card_erase_lt_of_mem hb
        omega
      have hbound : ballBound k (3 * r + 1) = ballBound (k + 1) r := by
        simp only [ballBound, pow_succ]
        ring
      obtain ⟨c, hc⟩ := ih (3 * r + 1) (S.erase b) hcard (by rwa [hbound])
      -- The surviving ball around `a` now covers everything that `b` used to cover.
      have cover {x : V} (hx : ∃ z ∈ S, Near G r z x) :
          ∃ z ∈ S.erase b, Near G (3 * r + 1) z x := by
        obtain ⟨z, hz, p, hp⟩ := hx
        by_cases hzb : z = b
        · subst z
          obtain ⟨q, hq⟩ := habNear
          refine ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, q.append p, ?_⟩
          rw [Walk.length_append]
          omega
        · exact ⟨z, Finset.mem_erase.mpr ⟨hzb, hz⟩, p, by omega⟩
      refine ⟨c, ?_⟩
      intro x y hx hy hxy
      exact hc (cover hx) (cover hy) hxy
    · have hbound : 2 * r + 1 ≤ ballBound (k + 1) r :=
        Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      exact color_separated G r S (fun x p hp => heven x p (hp.trans hbound)) hclose

end Erdos74Proof
