import FormalConjecturesUtil

/-! # Capped graph distances and approximately integral vertex potentials

A binary assignment on a specified set of vertices extends to a real-valued
potential with small edge increments whenever oppositely assigned vertices
are separated by sufficiently long walks.
-/

namespace SimpleGraph

attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u}

/-- Distance from a set, capped at `M`.  This definition also handles components
which do not meet the set, and does not require finiteness or connectivity. -/
noncomputable def cappedSetDist (Q : SimpleGraph V) (A : Set V) (M : ℕ) (v : V) : ℕ :=
  sInf {n : ℕ | n = M ∨ ∃ a ∈ A, ∃ p : Q.Walk a v, p.length = n}

theorem cappedSetDist_spec (Q : SimpleGraph V) (A : Set V) (M : ℕ) (v : V) :
    Q.cappedSetDist A M v = M ∨
      ∃ a ∈ A, ∃ p : Q.Walk a v, p.length = Q.cappedSetDist A M v :=
  Nat.sInf_mem (s := {n : ℕ | n = M ∨ ∃ a ∈ A, ∃ p : Q.Walk a v, p.length = n})
    ⟨M, Or.inl rfl⟩

theorem cappedSetDist_le (Q : SimpleGraph V) (A : Set V) (M : ℕ) (v : V) :
    Q.cappedSetDist A M v ≤ M :=
  Nat.sInf_le (Or.inl rfl)

theorem cappedSetDist_le_walk (Q : SimpleGraph V) (A : Set V) (M : ℕ)
    {a v : V} (ha : a ∈ A) (p : Q.Walk a v) :
    Q.cappedSetDist A M v ≤ p.length :=
  Nat.sInf_le (Or.inr ⟨a, ha, p, rfl⟩)

theorem cappedSetDist_eq_zero (Q : SimpleGraph V) (A : Set V) (M : ℕ)
    {v : V} (hv : v ∈ A) : Q.cappedSetDist A M v = 0 := by
  exact Nat.eq_zero_of_le_zero (Q.cappedSetDist_le_walk A M hv .nil)

theorem cappedSetDist_eq_cap (Q : SimpleGraph V) (A : Set V) (M : ℕ)
    (v : V) (hsep : ∀ a ∈ A, ∀ p : Q.Walk a v, M ≤ p.length) :
    Q.cappedSetDist A M v = M := by
  apply le_antisymm (Q.cappedSetDist_le A M v)
  obtain h | ⟨a, ha, p, hp⟩ := Q.cappedSetDist_spec A M v
  · exact h.ge
  · simpa only [hp] using hsep a ha p

theorem cappedSetDist_adj_le (Q : SimpleGraph V) (A : Set V) (M : ℕ)
    {v w : V} (hvw : Q.Adj v w) :
    Q.cappedSetDist A M w ≤ Q.cappedSetDist A M v + 1 := by
  obtain h | ⟨a, ha, p, hp⟩ := Q.cappedSetDist_spec A M v
  · rw [h]
    exact (Q.cappedSetDist_le A M w).trans (Nat.le_succ _)
  · simpa only [Walk.length_concat, hp] using
      Q.cappedSetDist_le_walk A M ha (p.concat hvw)

theorem abs_cappedSetDist_sub_le_one (Q : SimpleGraph V) (A : Set V) (M : ℕ)
    {v w : V} (hvw : Q.Adj v w) :
    |(Q.cappedSetDist A M v : ℝ) - (Q.cappedSetDist A M w : ℝ)| ≤ 1 := by
  have h₁ := Q.cappedSetDist_adj_le A M hvw
  have h₂ := Q.cappedSetDist_adj_le A M hvw.symm
  have h₁' : (Q.cappedSetDist A M w : ℝ) ≤ (Q.cappedSetDist A M v : ℝ) + 1 := by
    exact_mod_cast h₁
  have h₂' : (Q.cappedSetDist A M v : ℝ) ≤ (Q.cappedSetDist A M w : ℝ) + 1 := by
    exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A binary assignment on separated terminals extends to a real potential,
exact on the terminals and `1/M`-Lipschitz along graph edges. -/
theorem exists_potential_of_separated_binary_ports
    (Q : SimpleGraph V) (S : Set V) (p : V → ℤ)
    (hbits : ∀ v ∈ S, p v = 0 ∨ p v = 1)
    (M : ℕ) (hM : 0 < M)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, p a ≠ p b →
      ∀ w : Q.Walk a b, M ≤ w.length) :
    ∃ h : V → ℝ,
      (∀ v ∈ S, h v = (p v : ℝ)) ∧
      (∀ v, 0 ≤ h v ∧ h v ≤ 1) ∧
      ∀ ⦃v w : V⦄, Q.Adj v w → |h v - h w| ≤ 1 / (M : ℝ) := by
  let A : Set V := {v | v ∈ S ∧ p v = 0}
  let h : V → ℝ := fun v => (Q.cappedSetDist A M v : ℝ) / (M : ℝ)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨h, ?_, ?_, ?_⟩
  · intro v hv
    rcases hbits v hv with hp | hp
    · have hz := Q.cappedSetDist_eq_zero A M ⟨hv, hp⟩
      simp only [h, hz, Nat.cast_zero, zero_div, hp, Int.cast_zero]
    · have hc : Q.cappedSetDist A M v = M := by
        apply Q.cappedSetDist_eq_cap A M v
        intro a ha w
        exact hsep a ha.1 v hv (by rw [ha.2, hp]; norm_num) w
      simp only [h, hc, hp, Int.cast_one]
      exact div_self (ne_of_gt hMr)
  · intro v
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hMr)
    · dsimp only [h]
      apply (div_le_one hMr).2
      exact_mod_cast Q.cappedSetDist_le A M v
  · intro v w hvw
    dsimp only [h]
    rw [← sub_div, abs_div, abs_of_pos hMr]
    exact div_le_div_of_nonneg_right (Q.abs_cappedSetDist_sub_le_one A M hvw) hMr.le

/-- A separated binary port assignment on the endpoints of an exceptional
edge set gives an approximate integer cochain supported exactly on that set. -/
theorem exists_approx_integer_potential_of_binary_ports
    (G : SimpleGraph V) (F : Set (Sym2 V)) (S : Set V) (p : V → ℤ)
    (hbits : ∀ v ∈ S, p v = 0 ∨ p v = 1)
    (hends : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F → v ∈ S ∧ w ∈ S)
    (hflip : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F → p v ≠ p w)
    (M : ℕ) (hM : 0 < M)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, p a ≠ p b →
      ∀ q : (G.deleteEdges F).Walk a b, M ≤ q.length) :
    ∃ (h : V → ℝ) (z : V → V → ℤ),
      (∀ v ∈ S, h v = (p v : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w →
        |h v - h w - (z v w : ℝ)| ≤ 1 / (M : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w →
        (z v w : ZMod 2) = if s(v, w) ∈ F then 1 else 0) := by
  classical
  obtain ⟨h, heq, _, hlip⟩ :=
    (G.deleteEdges F).exists_potential_of_separated_binary_ports S p hbits M hM hsep
  let z : V → V → ℤ := fun v w => if s(v, w) ∈ F then p v - p w else 0
  refine ⟨h, z, heq, ?_, ?_⟩
  · intro v w hvw
    by_cases he : s(v, w) ∈ F
    · obtain ⟨hv, hw⟩ := hends hvw he
      simp only [z, if_pos he, Int.cast_sub, heq v hv, heq w hw, sub_self, abs_zero]
      positivity
    · simpa only [z, if_neg he, Int.cast_zero, sub_zero] using
        hlip (deleteEdges_adj.mpr ⟨hvw, he⟩)
  · intro v w hvw
    by_cases he : s(v, w) ∈ F
    · obtain ⟨hv, hw⟩ := hends hvw he
      have hn := hflip hvw he
      rcases hbits v hv with hp | hp
      · rcases hbits w hw with hq | hq
        · exact (hn (hp.trans hq.symm)).elim
        · norm_num [z, he, hp, hq]
          rfl
      · rcases hbits w hw with hq | hq
        · norm_num [z, he, hp, hq]
        · exact (hn (hp.trans hq.symm)).elim
    · simp only [z, if_neg he, Int.cast_zero]

/-- The same extension theorem with terminal bits supplied as `ZMod 2`, matching
the signed-walk and parity-signature APIs. -/
theorem exists_approx_integer_potential_of_zmod_ports
    (G : SimpleGraph V) (F : Set (Sym2 V)) (S : Set V) (p : V → ZMod 2)
    (hends : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F → v ∈ S ∧ w ∈ S)
    (hflip : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F → p v ≠ p w)
    (M : ℕ) (hM : 0 < M)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, p a ≠ p b →
      ∀ q : (G.deleteEdges F).Walk a b, M ≤ q.length) :
    ∃ (h : V → ℝ) (z : V → V → ℤ),
      (∀ v ∈ S, h v = ((p v).val : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w →
        |h v - h w - (z v w : ℝ)| ≤ 1 / (M : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w →
        (z v w : ZMod 2) = if s(v, w) ∈ F then 1 else 0) := by
  classical
  have hbits : ∀ v ∈ S, ((p v).val : ℤ) = 0 ∨ ((p v).val : ℤ) = 1 := by
    intro v _
    have hv := (p v).val_lt
    omega
  have hflip' : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F →
      ((p v).val : ℤ) ≠ ((p w).val : ℤ) := by
    intro v w hvw he heq
    apply hflip hvw he
    have heq' : (p v).val = (p w).val := by exact_mod_cast heq
    exact ZMod.val_injective 2 heq'
  have hsep' : ∀ a ∈ S, ∀ b ∈ S, ((p a).val : ℤ) ≠ ((p b).val : ℤ) →
      ∀ q : (G.deleteEdges F).Walk a b, M ≤ q.length := by
    intro a ha b hb hne q
    apply hsep a ha b hb (fun heq => hne (by rw [heq])) q
  obtain ⟨h, z, heq, happrox, hparity⟩ :=
    G.exists_approx_integer_potential_of_binary_ports F S (fun v => (p v).val)
      hbits hends hflip' M hM hsep'
  refine ⟨h, z, ?_, happrox, hparity⟩
  intro v hv
  simpa only [Int.cast_natCast] using heq v hv

/-- A subtype-valued port assignment can be fed directly to the potential
extension. Agreement on all walks of length at most `M` supplies separation. -/
theorem exists_approx_integer_potential_of_subtype_ports
    (G : SimpleGraph V) (F : Set (Sym2 V)) (S : Set V) (p : S → ZMod 2)
    (hends : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F → v ∈ S ∧ w ∈ S)
    (hflip : ∀ v w : S, G.Adj v w → s(v.val, w.val) ∈ F → p v ≠ p w)
    (M : ℕ) (hM : 0 < M)
    (hshort : ∀ a b : S, ∀ q : (G.deleteEdges F).Walk a b,
      q.length ≤ M → p a = p b) :
    ∃ (h : V → ℝ) (z : V → V → ℤ),
      (∀ v : S, h v = ((p v).val : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w →
        |h v - h w - (z v w : ℝ)| ≤ 1 / (M : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w →
        (z v w : ZMod 2) = if s(v, w) ∈ F then 1 else 0) := by
  classical
  let p' : V → ZMod 2 := fun v => if hv : v ∈ S then p ⟨v, hv⟩ else 0
  have hp' (v : S) : p' v = p v := by simp only [p', dif_pos v.property]
  have hflip' : ∀ ⦃v w : V⦄, G.Adj v w → s(v, w) ∈ F → p' v ≠ p' w := by
    intro v w hvw he
    obtain ⟨hv, hw⟩ := hends hvw he
    simpa only [p', dif_pos hv, dif_pos hw] using hflip ⟨v, hv⟩ ⟨w, hw⟩ hvw he
  have hsep' : ∀ a ∈ S, ∀ b ∈ S, p' a ≠ p' b →
      ∀ q : (G.deleteEdges F).Walk a b, M ≤ q.length := by
    intro a ha b hb hne q
    by_contra hn
    apply hne
    have he := hshort ⟨a, ha⟩ ⟨b, hb⟩ q (by omega)
    simpa only [p', dif_pos ha, dif_pos hb] using he
  obtain ⟨h, z, heq, happrox, hparity⟩ :=
    G.exists_approx_integer_potential_of_zmod_ports F S p' hends hflip' M hM hsep'
  refine ⟨h, z, ?_, happrox, hparity⟩
  intro v
  simpa only [hp' v] using heq v v.property

end SimpleGraph
