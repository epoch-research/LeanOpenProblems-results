import Submission.TwoPathIncidence
import Submission.TwoPathForest

/-! # The dense-heavy-two-path forest scaffold

`dense_heavy_forests` takes two arbitrary finite acyclic simple graphs.
Each has its *own* specified end/auxiliary colouring. There is no rooting,
no assumption about components or isolates, and no transfer of heaviness
between host sides. Every cross-end pair in the output has the **input**
codegree threshold, not just the lower bound required for the counting.
-/
namespace E571.TwoPath
open Finset SimpleGraph
noncomputable section
variable {I J : Type*} {n : ℕ}

/-- Two disjoint labelled (not necessarily induced) copies. -/
structure ForestPair (A : SimpleGraph I) (B : SimpleGraph J) (endA : I → Bool) (endB : J → Bool)
    (H : Host n) (s : Bool) (M : ℕ) where
  left : A.Copy H.G
  right : B.Copy H.G
  apart : ∀ i j, left i ≠ right j
  left_side : ∀ i, H.side (left i) = if endA i then s else !s
  right_side : ∀ j, H.side (right j) = if endB j then s else !s
  common : ∀ i j, endA i = true → endB j = true → M ≤ #(middles H (left i) (right j))

/-- Fraction of witnesses retained at each insertion into the first forest. -/
def fraction (K L : ℕ) : ℝ := density K L ^ 2 / 12

/-- Integer reciprocal of the one-step retention fraction. -/
def lossFactor (K L : ℕ) : ℕ := 12 * (4*(K+1)^2*(L+1))^2

private theorem inv_fraction (K L : ℕ) : (fraction K L)⁻¹ = (lossFactor K L : ℝ) := by
  simp only [fraction,density,lossFactor,one_div,inv_div,inv_pow,div_inv_eq_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

/-- An integer bound uniform in the actual graphs and colourings; only the
forest orders enter. -/
def threshold (K L v w : ℕ) : ℕ :=
  max (v * lossFactor K L) ((v+w) * lossFactor K L^(v+1)) + 1

variable [Fintype I] [Fintype J]

/-- General dense-heavy-two-path forest theorem (§4). Only positive `d` is
needed: abundance itself forces `M ≤ K*d`. In particular one can also
require `d` large in terms of the pattern without changing the assertion. -/
theorem dense_heavy_forests (A : SimpleGraph I) (B : SimpleGraph J) (acyA : A.IsAcyclic) (acyB : B.IsAcyclic)
    (endA : I → Bool) (endB : J → Bool) (altA : ∀ {i i'}, A.Adj i i' → endA i ≠ endA i')
    (altB : ∀ {j j'}, B.Adj j j' → endB j ≠ endB j') (H : Host n) (s : Bool) {d M K L : ℕ}
    (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (ab : Abundant H s M d L)
    (large : threshold K L (Fintype.card I) (Fintype.card J) ≤ M) :
    Nonempty (ForestPair A B endA endB H s M) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let a := density K L
  let δ := fraction K L
  let γ := δ^(Fintype.card I)*δ
  let D := K*d
  have ha : 0 < a := density_pos ..
  have hδ : 0 < δ := by dsimp only [δ,fraction]; exact div_pos (sq_pos_of_pos ha) (by norm_num)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  unfold threshold at large
  have hM : 0 < M := by omega
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have roomA : (Fintype.card I:ℝ) * (1/(M:ℝ)) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ hm,mul_comm]
    apply (div_le_iff₀ hδ).mp
    rw [div_eq_mul_inv,show δ⁻¹ = (lossFactor K L:ℝ) from inv_fraction ..]
    exact_mod_cast (show Fintype.card I * lossFactor K L ≤ M by omega)
  have roomB : ((Fintype.card I:ℝ)+Fintype.card J)*(1/(M:ℝ)) ≤ γ := by
    rw [mul_one_div, div_le_iff₀ hm,mul_comm]
    apply (div_le_iff₀ hγ).mp
    dsimp only [γ]; rw [← pow_succ,div_eq_mul_inv,← inv_pow,show δ⁻¹ = (lossFactor K L:ℝ) from inv_fraction ..]
    exact_mod_cast (show (Fintype.card I + Fintype.card J) * lossFactor K L^(Fintype.card I+1) ≤ M by omega)
  have hK : 0 < K := by
    by_contra! h; have h' : K = 0 := by omega
    have hh := (reg ⟨0,hn⟩).1.trans (reg ⟨0,hn⟩).2; simp [h'] at hh; omega
  have hD : 0 < (D:ℝ) := by dsimp only [D]; positivity
  obtain ⟨U⟩ := localize H hn hd hK reg ab
  obtain ⟨u,hu⟩ := U.nonempty
  have hN := U.many u hu
  have hnum : a*D ≤ (#U.U:ℝ) := hN.trans (Nat.cast_le.mpr (card_le_card (U.sub u)))
  have hNpos : 0 < (#(U.N u):ℝ) := (mul_pos ha hD).trans_le hN
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp hNpos)
  have hMD : M ≤ D := (U.ample u v hv).trans ((card_le_card (inter_subset_left (s₁ := H.G.neighborFinset u)
    (s₂ := H.G.neighborFinset v))).trans (by simpa only [card_neighborFinset_eq_degree] using (reg u).2))
  obtain ⟨P,core⟩ := U.incidence hM hMD (fun x => (reg x).2)
  -- For a witness b require all first-forest ends to be in N(b). Outside
  -- the indexing set the choice of core is immaterial.
  let center (b : Fin n) := if b ∈ U.U then b else u
  have center_mem (b : Fin n) : center b ∈ U.U := by dsimp [center]; split_ifs <;> assumption
  have family (b : Fin n) := core (U.N (center b)) (U.sub _) (2*δ) (by positivity) (by
    have h := mul_le_mul_of_nonneg_left (U.many _ (center_mem b)) ha.le
    change 6*(2*(a^2/12))*D ≤ _; nlinarith only [h])
  choose C CA CZ using family
  have he : 0 ≤ 1/(M:ℝ) := by positivity
  obtain ⟨f,W,hWU,hW,_,hf⟩ := P.embed he A acyA endA altA ∅ hδ (by simpa using roomA) C U.U U.nonempty
  obtain ⟨b₀,hb₀⟩ := card_pos.mp (Nat.cast_pos.mp (show 0 < (#W:ℝ) from lt_of_lt_of_le (by
    have : 0 < (#U.U:ℝ) := Nat.cast_pos.mpr (card_pos.mpr U.nonempty); positivity) hW))
  obtain ⟨C',CX,CZ'⟩ := core W hWU (2*γ) (by positivity) (by
    have hp : 0 ≤ δ^(Fintype.card I) := by positivity
    have h := (mul_le_mul_of_nonneg_left hnum hp).trans hW
    have eqn : 6*(2*γ)*(D:ℝ) = a*(δ^(Fintype.card I)*(a*D)) := by
      change 6*(2*(δ^(Fintype.card I)*(a^2/12)))*D = _; ring
    rw [eqn]; exact mul_le_mul_of_nonneg_left h ha.le)
  let avoid := univ.image f
  have hroom : ((#avoid:ℝ)+Fintype.card J)*(1/(M:ℝ)) ≤ γ := by
    have hc : #avoid ≤ Fintype.card I := card_image_le.trans (le_of_eq card_univ)
    exact (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hc) (le_refl (Fintype.card J : ℝ))) he).trans roomB
  obtain ⟨g,T,_,hT,hg,hg'⟩ := P.embed he B acyB endB altB avoid hγ hroom (fun _ : Unit => C') univ univ_nonempty
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.cast_pos.mp (show 0 < (#T:ℝ) from lt_of_lt_of_le (by simp; positivity) hT))
  refine ⟨⟨f,g,fun i j eqn => hg j (eqn ▸ mem_image_of_mem f (mem_univ i)),?_,?_,?_⟩⟩
  · intro i; have h := hf b₀ hb₀ i
    cases hbit : endA i <;> simp only [hbit] at h ⊢
    · exact CZ _ _ h
    · exact U.side _ (U.sub _ (CA _ h))
  · intro j; have h := hg' t ht j
    cases hbit : endB j <;> simp only [hbit] at h ⊢
    · exact CZ' _ h
    · exact U.side _ (hWU (CX h))
  · intro i j hi hj
    have hh := hg' t ht j; rw [hj] at hh
    have hw := CX hh
    have hx := hf (g j) hw i; rw [hi] at hx
    have hy := CA (g j) hx; rw [show center (g j) = g j from if_pos (hWU hw)] at hy
    rw [middles_comm]; exact U.ample _ _ hy

end
end E571.TwoPath
