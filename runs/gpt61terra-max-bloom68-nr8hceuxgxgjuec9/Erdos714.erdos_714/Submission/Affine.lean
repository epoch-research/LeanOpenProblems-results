import FormalConjecturesUtil
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt

/-! Independent finite-field proof-of-concept for the r=2 case of Erdős 714.
    Does not import the sorry-backed submission specification. -/

open Filter SimpleGraph

namespace Erdos714AffineIndependent

variable (K : Type*) [Field K]

/-- Points versus nonvertical lines in the affine plane over K. -/
def affineGraph : SimpleGraph ((K × K) ⊕ (K × K)) where
  Adj u v := match u, v with
    | .inl p, .inr l => p.2 = l.1 * p.1 + l.2
    | .inr l, .inl p => p.2 = l.1 * p.1 + l.2
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> simpa using h⟩
  loopless := ⟨by intro u; cases u <;> simp⟩

/-- Two distinct affine points cannot lie on two distinct nonvertical lines. -/
lemma four_incidences (p₁ p₂ l₁ l₂ : K × K)
    (h₁₁ : p₁.2 = l₁.1 * p₁.1 + l₁.2)
    (h₁₂ : p₁.2 = l₂.1 * p₁.1 + l₂.2)
    (h₂₁ : p₂.2 = l₁.1 * p₂.1 + l₁.2)
    (h₂₂ : p₂.2 = l₂.1 * p₂.1 + l₂.2) :
    p₁ = p₂ ∨ l₁ = l₂ := by
  rcases p₁ with ⟨x₁,y₁⟩
  rcases p₂ with ⟨x₂,y₂⟩
  rcases l₁ with ⟨a₁,b₁⟩
  rcases l₂ with ⟨a₂,b₂⟩
  dsimp only at h₁₁ h₁₂ h₂₁ h₂₂
  have hm : (a₁-a₂)*(x₁-x₂) = 0 := by
    linear_combination -h₁₁ + h₁₂ + h₂₁ - h₂₂
  rcases mul_eq_zero.mp hm with ha | hx
  · right
    have ha' : a₁ = a₂ := sub_eq_zero.mp ha
    subst a₂
    have hb : b₁ = b₂ := by linear_combination -h₁₁ + h₁₂
    simp [hb]
  · left
    have hx' : x₁ = x₂ := sub_eq_zero.mp hx
    subst x₂
    have hy : y₁ = y₂ := by linear_combination h₁₁ - h₂₁
    simp [hy]

/-- This incidence graph is K₂,₂-free, in the non-induced mathlib sense. -/
theorem affine_free : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (affineGraph K) := by
  intro h
  obtain ⟨f⟩ := h
  have hfL : f (.inl 0) ≠ f (.inl 1) := by
    intro h
    have h' := f.injective h
    norm_num at h'
  have hfR : f (.inr 0) ≠ f (.inr 1) := by
    intro h
    have h' := f.injective h
    norm_num at h'
  have h₀₀ := f.toHom.map_adj (v := .inl 0) (w := .inr 0) (by simp)
  have h₀₁ := f.toHom.map_adj (v := .inl 0) (w := .inr 1) (by simp)
  have h₁₀ := f.toHom.map_adj (v := .inl 1) (w := .inr 0) (by simp)
  have h₁₁ := f.toHom.map_adj (v := .inl 1) (w := .inr 1) (by simp)
  change (affineGraph K).Adj (f (.inl 0)) (f (.inr 0)) at h₀₀
  change (affineGraph K).Adj (f (.inl 0)) (f (.inr 1)) at h₀₁
  change (affineGraph K).Adj (f (.inl 1)) (f (.inr 0)) at h₁₀
  change (affineGraph K).Adj (f (.inl 1)) (f (.inr 1)) at h₁₁
  cases hv₀ : f (.inl 0) with
  | inl p₁ =>
    cases hw₀ : f (.inr 0) with
    | inl p => rw [hv₀, hw₀] at h₀₀; exact h₀₀
    | inr l₁ =>
      cases hw₁ : f (.inr 1) with
      | inl p => rw [hv₀, hw₁] at h₀₁; exact h₀₁
      | inr l₂ =>
        cases hv₁ : f (.inl 1) with
        | inr l => rw [hv₁, hw₀] at h₁₀; exact h₁₀
        | inl p₂ =>
          have hp : p₁ ≠ p₂ := by
            intro hp; apply hfL; simp [hv₀, hv₁, hp]
          have hl : l₁ ≠ l₂ := by
            intro hl; apply hfR; simp [hw₀, hw₁, hl]
          have h₀₀' : p₁.2 = l₁.1*p₁.1+l₁.2 := by rw [hv₀, hw₀] at h₀₀; exact h₀₀
          have h₀₁' : p₁.2 = l₂.1*p₁.1+l₂.2 := by rw [hv₀, hw₁] at h₀₁; exact h₀₁
          have h₁₀' : p₂.2 = l₁.1*p₂.1+l₁.2 := by rw [hv₁, hw₀] at h₁₀; exact h₁₀
          have h₁₁' : p₂.2 = l₂.1*p₂.1+l₂.2 := by rw [hv₁, hw₁] at h₁₁; exact h₁₁
          rcases four_incidences K p₁ p₂ l₁ l₂ h₀₀' h₀₁' h₁₀' h₁₁' with h | h
          · exact hp h
          · exact hl h
  | inr l₁ =>
    cases hw₀ : f (.inr 0) with
    | inr l => rw [hv₀, hw₀] at h₀₀; exact h₀₀
    | inl p₁ =>
      cases hw₁ : f (.inr 1) with
      | inr l => rw [hv₀, hw₁] at h₀₁; exact h₀₁
      | inl p₂ =>
        cases hv₁ : f (.inl 1) with
        | inl p => rw [hv₁, hw₀] at h₁₀; exact h₁₀
        | inr l₂ =>
          have hp : p₁ ≠ p₂ := by
            intro hp; apply hfR; simp [hw₀, hw₁, hp]
          have hl : l₁ ≠ l₂ := by
            intro hl; apply hfL; simp [hv₀, hv₁, hl]
          have h₀₀' : p₁.2 = l₁.1*p₁.1+l₁.2 := by rw [hv₀, hw₀] at h₀₀; exact h₀₀
          have h₀₁' : p₂.2 = l₁.1*p₂.1+l₁.2 := by rw [hv₀, hw₁] at h₀₁; exact h₀₁
          have h₁₀' : p₁.2 = l₂.1*p₁.1+l₂.2 := by rw [hv₁, hw₀] at h₁₀; exact h₁₀
          have h₁₁' : p₂.2 = l₂.1*p₂.1+l₂.2 := by rw [hv₁, hw₁] at h₁₁; exact h₁₁
          rcases four_incidences K p₁ p₂ l₁ l₂ h₀₀' h₁₀' h₀₁' h₁₁' with h | h
          · exact hp h
          · exact hl h

/-- One edge for each x-coordinate and each line. -/
def edgeEmbedding : (K × K × K) ↪ (affineGraph K).edgeSet where
  toFun t := ⟨s(.inl (t.1, t.2.1*t.1+t.2.2), .inr (t.2.1,t.2.2)), by
    rw [mem_edgeSet]
    rfl⟩
  inj' := by
    rintro ⟨x,a,b⟩ ⟨x',a',b'⟩ h
    have h' := congrArg Subtype.val h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, false_and, or_false, Prod.mk.injEq] at h'
    rcases h' with ⟨⟨hx,_⟩,⟨ha,hb⟩⟩
    subst x'; subst a'; subst b'; rfl

/-- For any finite field with q elements, ex(2q²,K₂,₂) ≥ q³. -/
theorem affine_lower [Fintype K] :
    (Fintype.card K)^3 ≤ extremalNumber (2*(Fintype.card K)^2)
      (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  have hc := Fintype.card_le_of_embedding (edgeEmbedding K)
  rw [SimpleGraph.card_edgeSet] at hc
  have he := card_edgeFinset_le_extremalNumber (affine_free K)
  simp only [Fintype.card_prod, Fintype.card_sum] at hc he
  calc
    (Fintype.card K)^3 = Fintype.card K * (Fintype.card K * Fintype.card K) := by ring
    _ ≤ (affineGraph K).edgeFinset.card := hc
    _ ≤ extremalNumber (Fintype.card K * Fintype.card K + Fintype.card K * Fintype.card K)
        (completeBipartiteGraph (Fin 2) (Fin 2)) := he
    _ = extremalNumber (2*(Fintype.card K)^2)
        (completeBipartiteGraph (Fin 2) (Fin 2)) := by congr 1 <;> ring

/-- Copies of a graph without isolated vertices remain absent after adding isolated vertices. -/
theorem free_map_of_no_isolates {U V W : Type*} {F : SimpleGraph W} {G : SimpleGraph U}
    (f : U ↪ V) (hF : ∀ w, ∃ w', F.Adj w w') (hfree : F.Free G) :
    F.Free (G.map f) := by
  classical
  intro hc
  rcases hc with ⟨φ⟩
  have hrange (w : W) : φ w ∈ Set.range f := by
    obtain ⟨w', hww'⟩ := hF w
    have hadj := φ.toHom.map_adj hww'
    obtain ⟨a, _, _, ha, _⟩ := (SimpleGraph.map_adj f G _ _).mp hadj
    exact ⟨a, ha⟩
  let ψ : W → U := fun w ↦ Classical.choose (hrange w)
  have hψ (w : W) : f (ψ w) = φ w := Classical.choose_spec (hrange w)
  apply hfree
  refine ⟨⟨⟨ψ, ?_⟩, ?_⟩⟩
  · intro a b hab
    have hadj := φ.toHom.map_adj hab
    have hadj' : (G.map f).Adj (f (ψ a)) (f (ψ b)) := by simpa [hψ] using hadj
    exact SimpleGraph.map_adj_apply.mp hadj'
  · intro a b heq
    apply φ.injective
    calc φ a = f (ψ a) := (hψ a).symm
      _ = f (ψ b) := congrArg f heq
      _ = φ b := hψ b

/-- The K₂,₂ extremal number is monotone in the number of vertices. -/
theorem ex_mono {n m : ℕ} (hnm : n ≤ m) :
    extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) ≤
      extremalNumber m (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  have hno (v : Fin 2 ⊕ Fin 2) :
      ∃ w, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj v w := by
    cases v with
    | inl i => exact ⟨.inr i, by simp⟩
    | inr i => exact ⟨.inl i, by simp⟩
  have he : extremalNumber (Fintype.card (Fin n))
      (completeBipartiteGraph (Fin 2) (Fin 2)) ≤
        extremalNumber m (completeBipartiteGraph (Fin 2) (Fin 2)) := by
    rw [extremalNumber_le_iff]
    intro G _ hfree
    have hmap := free_map_of_no_isolates (Fin.castLEEmb hnm) hno hfree
    have hcard := card_edgeFinset_le_extremalNumber hmap
    have hcardeq : (G.map (Fin.castLEEmb hnm)).edgeFinset.card = G.edgeFinset.card := by
      convert! card_edgeFinset_map (Fin.castLEEmb hnm) G
    simpa only [hcardeq, Fintype.card_fin] using hcard
  simpa using he

/-- A prime in a square-root-sized interval, from Bertrand's postulate. -/
theorem prime_bracket (n : ℕ) (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2*p^2 ≤ n ∧ n ≤ 8*p^2 := by
  let m := Nat.sqrt (n/8)
  have hm : 0 < m := by
    apply Nat.sqrt_pos.mpr
    omega
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hs₁ : m*m ≤ n/8 := Nat.sqrt_le (n/8)
  have hs₂ : n/8 < (m+1)*(m+1) := by simpa [m] using Nat.lt_succ_sqrt (n/8)
  have hd := Nat.div_add_mod n 8
  have hr := Nat.mod_lt n (by norm_num : 0 < 8)
  have hsq₁ := Nat.mul_self_le_mul_self hpm
  have hsq₂ := Nat.mul_self_le_mul_self (show m+1 ≤ p by omega)
  have hdivle : 8*(n/8) ≤ n := by omega
  have hmsq : 8*(m*m) ≤ n := (Nat.mul_le_mul_left 8 hs₁).trans hdivle
  refine ⟨p, hp, ?_, ?_⟩
  · nlinarith [hsq₁, hmsq]
  · nlinarith [hsq₂, hd, hr, hs₂]

/-- An explicit finite threshold and constant for the r=2 bound. -/
theorem erdos_714_r2_bound (n : ℕ) (hn : 8 ≤ n) :
    (1/24 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) := by
  obtain ⟨p, hp, hpbelow, hpabove⟩ := prime_bracket n hn
  letI : Fact p.Prime := ⟨hp⟩
  have hpbound : p^3 ≤ extremalNumber (2*p^2)
      (completeBipartiteGraph (Fin 2) (Fin 2)) := by
    simpa only [ZMod.card] using affine_lower (ZMod p)
  have hn_bound := hpbound.trans (ex_mono hpbelow)
  have he : (p : ℝ)^3 ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) := by
    exact_mod_cast hn_bound
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpn : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hnreal : (n : ℝ) ≤ 8*(p : ℝ)^2 := by exact_mod_cast hpabove
  have hsquare : (n : ℝ) ≤ (3*(p : ℝ))^2 := by nlinarith [hnreal, sq_nonneg (p : ℝ)]
  have hsqrt : Real.sqrt (n : ℝ) ≤ 3 * (p : ℝ) := by
    have hs := Real.sqrt_le_sqrt hsquare
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 3 * (p : ℝ))] using hs
  have hpow : (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) =
      (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hexp : (2 : ℝ) - 1/2 = 1 + 1/2 := by norm_num
    rw [hexp, Real.rpow_add hnpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hupper : (n : ℝ) * Real.sqrt (n : ℝ) ≤ 24*(p : ℝ)^3 := by
    calc
      (n : ℝ) * Real.sqrt (n : ℝ) ≤ (8*(p : ℝ)^2)*(3*(p : ℝ)) :=
        mul_le_mul hnreal hsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = 24*(p : ℝ)^3 := by ring
  rw [hpow]
  linarith

/-- Unconditional r=2 case of the exact formula in the submission. -/
theorem erdos_714_r2 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) :=
  ⟨1/24, by norm_num, Filter.eventually_atTop.mpr ⟨8, erdos_714_r2_bound⟩⟩

/-- K₂,₂ is a subgraph of Kᵣ,ᵣ whenever r≥2. -/
theorem K22_isContained_Krr {r : ℕ} (hr : 2 ≤ r) :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑
      completeBipartiteGraph (Fin r) (Fin r) := by
  let f := Function.Embedding.sumMap (Fin.castLEEmb hr) (Fin.castLEEmb hr)
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro a b hab
  cases a <;> cases b <;>
    simp_all [completeBipartiteGraph, f, Function.Embedding.sumMap]

/-- The same (weaker) exponent is certified simultaneously for all r≥2. -/
theorem uniform_3_2_bound (n r : ℕ) (hn : 8 ≤ n) (hr : 2 ≤ r) :
    (1/24 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  have hnat : extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) ≤
      extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) :=
    (K22_isContained_Krr hr).extremalNumber_le
  have hreal : (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
    exact_mod_cast hnat
  exact (erdos_714_r2_bound n hn).trans hreal

#print axioms K22_isContained_Krr
#print axioms uniform_3_2_bound
#print axioms four_incidences
#print axioms affine_free
#print axioms affine_lower
#print axioms free_map_of_no_isolates
#print axioms ex_mono
#print axioms prime_bracket
#print axioms erdos_714_r2_bound
#print axioms erdos_714_r2

end Erdos714AffineIndependent
