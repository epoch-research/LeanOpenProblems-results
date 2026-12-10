import Submission.Core

/-! Bicoloring unions of balls using evenness of short closed walks. -/

namespace E74Proof

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private abbrev InBall (G : SimpleGraph V) (a : V) (r : ℕ) (v : V) : Prop :=
  ∃ p : G.Walk a v, p.length ≤ r

/-- Crossing an edge between two balls gives a short walk between their centers. -/
private theorem crossing_length {a b u v : V} {r : ℕ} (p : G.Walk a u) (q : G.Walk b v)
    (hp : p.length ≤ r) (hq : q.length ≤ r) (huv : G.Adj u v) :
    ((p.concat huv).append q.reverse).length ≤ 2 * r + 1 := by
  rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
  omega

private theorem bicolOn_ball (a : V) (r : ℕ) (h : ShortEven G (2 * r + 1)) :
    BicolOn G (InBall G a r) := by
  classical
  let c (v : V) : Fin 2 := if hv : InBall G a r v then
    ⟨hv.choose.length % 2, Nat.mod_lt _ (by decide)⟩ else 0
  refine ⟨c, ?_⟩
  intro u v hu hv huv heq
  have he := h a _ (crossing_length hu.choose hv.choose hu.choose_spec hv.choose_spec huv)
  rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, Nat.even_iff] at he
  have hm : hu.choose.length % 2 = hv.choose.length % 2 := by
    simpa only [c, dif_pos hu, dif_pos hv] using congrArg Fin.val heq
  omega

private theorem shortEven_mono {l L : ℕ} (h : ShortEven G L) (hl : l ≤ L) : ShortEven G l :=
  fun v p hp => h v p (hp.trans hl)

private theorem bicolOn_mono {S T : V → Prop} (hT : BicolOn G T)
    (hST : ∀ ⦃v⦄, S v → T v) : BicolOn G S := by
  obtain ⟨c, hc⟩ := hT
  exact ⟨c, fun ⦃_ _⦄ hu hv huv => hc (hST hu) (hST hv) huv⟩

/-- With no crossing edge, color according to membership in the first set. -/
private theorem bicolOn_separated {S T : V → Prop} (hS : BicolOn G S) (hT : BicolOn G T)
    (hsep : ∀ ⦃u v⦄, S u → T v → ¬ G.Adj u v) : BicolOn G (fun v => S v ∨ T v) := by
  classical
  obtain ⟨c, hc⟩ := hS
  obtain ⟨d, hd⟩ := hT
  refine ⟨fun v => if S v then c v else d v, ?_⟩
  intro u v hu hv huv
  by_cases hSu : S u <;> by_cases hSv : S v
  · simpa only [if_pos hSu, if_pos hSv] using hc hSu hSv huv
  · exact (hsep hSu (hv.resolve_left hSv) huv).elim
  · exact (hsep hSv (hu.resolve_left hSu) huv.symm).elim
  · simpa only [if_neg hSu, if_neg hSv] using hd (hu.resolve_left hSu) (hv.resolve_left hSv) huv

/-- Evenness of closed walks up to `ballCost m r` suffices to bicolor at most `m`
balls of radius `r`. -/
theorem balls_bicol {V : Type*} (G : SimpleGraph V) (C : Finset V) (m r : ℕ)
    (hc : C.card ≤ m) (h : ShortEven G (ballCost m r)) : BicolOn G (InBalls G C r) := by
  classical
  induction m generalizing C r with
  | zero =>
    have hC : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst C
    exact ⟨fun _ => 0, by simp [InBalls]⟩
  | succ m ih =>
    rw [ballCost] at h
    have hsmall : ShortEven G (ballCost m r) := shortEven_mono h (by omega)
    by_cases hc' : C.card ≤ m
    · exact ih C r hc' hsmall
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    let D := C.erase x
    have hD : D.card ≤ m := by
      change (C.erase x).card ≤ m
      rw [Finset.card_erase_of_mem hx]
      omega
    have cover ⦃v : V⦄ (hv : InBalls G C r v) : InBall G x r v ∨ InBalls G D r v := by
      obtain ⟨a, ha, p, hp⟩ := hv
      by_cases hax : a = x
      · subst a
        exact Or.inl ⟨p, hp⟩
      · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩, p, hp⟩
    by_cases hnear : InBalls G D (2 * r + 1) x
    · -- A walk to `x` from a remaining center absorbs its ball into the larger radius.
      obtain ⟨y, hy, p, hp⟩ := hnear
      have hlarge : ShortEven G (ballCost m (3 * r + 1)) := shortEven_mono h (by omega)
      apply bicolOn_mono (ih D (3 * r + 1) hD hlarge)
      intro v hv
      rcases cover hv with ⟨q, hq⟩ | ⟨a, ha, q, hq⟩
      · refine ⟨y, hy, p.append q, ?_⟩
        rw [Walk.length_append]
        omega
      · exact ⟨a, ha, q, by omega⟩
    · -- Any edge from the remaining balls to the ball at `x` would give such a walk.
      have hone : ShortEven G (2 * r + 1) := shortEven_mono h (by omega)
      refine bicolOn_mono (bicolOn_separated (bicolOn_ball x r hone) (ih D r hD hsmall) ?_) cover
      rintro u v ⟨p, hp⟩ ⟨y, hy, q, hq⟩ huv
      exact hnear ⟨y, hy, _, crossing_length q p hq hp huv.symm⟩

end E74Proof
