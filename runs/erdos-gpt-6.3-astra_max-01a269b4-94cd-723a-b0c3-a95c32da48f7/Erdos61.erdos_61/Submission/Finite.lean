import FormalConjecturesUtil

/-! Finite criteria for the Erdős–Hajnal property. -/

open Filter SimpleGraph

namespace Erdos61

variable {α β : Type*}

/-- The largest size of a homogeneous vertex set, with either color permitted. -/
noncomputable def homSize (G : SimpleGraph β) : ℕ := max G.indepNum G.cliqueNum

lemma two_le_homSize {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) : 2 ≤ homSize G := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hpair (D : SimpleGraph (Fin n)) (h : D.Adj a b) : 2 ≤ D.cliqueNum := by
    have hp : D.IsClique (↑({a, b} : Finset (Fin n)) : Set (Fin n)) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton, isClique_pair] using
        (fun _ : a ≠ b => h)
    simpa only [Finset.card_pair hab] using hp.card_le_cliqueNum
  rw [homSize, le_max_iff]
  by_cases h : G.Adj a b
  · exact .inr (hpair G h)
  · exact .inl (by simpa only [cliqueNum_compl] using hpair Gᶜ ⟨hab,h⟩)

lemma cliqueNum_pull_le [Finite β] (G : SimpleGraph β) (f : α ↪ β) :
    (G.comap f).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨s,hs⟩ := (G.comap f).exists_isNClique_cliqueNum
  have hc : G.IsClique (↑(s.map f) : Set β) := by
    rw [Finset.coe_map]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact hs.isClique hx hy (fun h => hxy (congrArg f h))
  simpa only [Finset.card_map, hs.card_eq] using hc.card_le_cliqueNum

lemma homSize_pull_le [Finite β] (G : SimpleGraph β) (f : α ↪ β) :
    homSize (G.comap f) ≤ homSize G := by
  apply max_le_max _ (cliqueNum_pull_le G f)
  have hc : Gᶜ.comap f = (G.comap f)ᶜ := by
    ext x y
    simp [SimpleGraph.compl_adj, f.injective.ne_iff]
  rw [← cliqueNum_compl, ← hc, ← cliqueNum_compl]
  exact cliqueNum_pull_le Gᶜ f

/-- A polynomial bound on the order of every graph avoiding `H`, including small orders. -/
def FiniteBound (H : SimpleGraph α) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → n ≤ homSize G ^ d

lemma FiniteBound.bound {H : SimpleGraph α} (h : FiniteBound H) :
    ∃ d : ℕ, 0 < d ∧ ∀ (V : Type) [Fintype V], 2 ≤ Fintype.card V →
      ∀ G : SimpleGraph V, (¬∃ g : α ↪ V, H = G.comap g) →
        Fintype.card V ≤ homSize G ^ d := by
  obtain ⟨d,hd,hd'⟩ := h
  refine ⟨d,hd,?_⟩
  intro V _ hV G hG
  let e := (Fintype.equivFin V).symm.toEmbedding
  refine le_trans (hd' _ hV (G.comap e) ?_) (Nat.pow_le_pow_left (homSize_pull_le G e) _)
  rintro ⟨f,hf⟩
  exact hG ⟨f.trans e,hf⟩

lemma not_finiteBound_iff (H : SimpleGraph α) :
    ¬FiniteBound H ↔ ∀ d : ℕ, 0 < d → ∃ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)),
      (¬∃ g : α ↪ Fin n, H = G.comap g) ∧ homSize G ^ d < n := by
  unfold FiniteBound
  simp only [not_exists, not_and, not_forall, exists_prop, not_le]

/-- Reduction from the eventual lower bound to a uniform finite exponent and conversely. -/
theorem power_iff_finiteBound (H : SimpleGraph α) :
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : α ↪ Fin n, H = G.comap g) →
        G.indepNum ≥ (n : ℝ) ^ c ∨ G.cliqueNum ≥ (n : ℝ) ^ c) ↔ FiniteBound H := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    obtain ⟨m,hm⟩ := exists_nat_gt c⁻¹
    let d := N + m + 1
    refine ⟨d, Nat.succ_pos _, ?_⟩
    intro n hn G hG
    by_cases hlarge : N ≤ n
    · have hm' : c⁻¹ ≤ (d : ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ d by omega))
      have hc' : 1 ≤ c * (d : ℝ) := by
        simpa only [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hm' hc.le
      have hM : (n : ℝ) ^ c ≤ (homSize G : ℝ) := by
        rw [homSize, Nat.cast_max, le_max_iff]
        exact hN n hlarge G hG
      have : (n : ℝ) ≤ (homSize G : ℝ) ^ d := calc
        (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (c * (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show 1 ≤ n by omega)) hc'
        _ = ((n : ℝ) ^ c) ^ d := Real.rpow_mul_natCast (by positivity) _ _
        _ ≤ (homSize G : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hM d
      exact_mod_cast this
    · exact le_trans (show n ≤ d by omega) ((Nat.lt_two_pow_self (n := d)).le.trans
        (Nat.pow_le_pow_left (two_le_homSize G hn) d))
  · rintro ⟨d,hd,h⟩
    refine ⟨(d : ℝ)⁻¹, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn G hG
    have hM : (n : ℝ) ≤ (homSize G : ℝ) ^ d := by exact_mod_cast h n hn G hG
    have hpow := Real.rpow_le_rpow (by positivity) hM (inv_nonneg.2 (Nat.cast_nonneg d))
    rw [Real.pow_rpow_inv_natCast (by positivity) hd.ne', homSize, Nat.cast_max,
      le_max_iff] at hpow
    exact hpow

end Erdos61
