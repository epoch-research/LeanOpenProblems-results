import Submission.LatinInterProxy713
import Submission.RoundGroup713

/-!
# A finite dyadic gap for almost fully intercalating partial Latin charts

For a partial Latin chart of order `m`, `intercalates L` is a finite set of
ordered quadruples of two distinct rows and two distinct columns. If its size
is at least `(1 - 10⁻¹²) m³`, there is a power of two between `.999 m` and
`1.1 m` (hence certainly between `.85 m` and `1.2 m`).
-/

namespace Erdos713.LatinInter
open Finset
open scoped Classical
variable {m : ℕ}

/-- Fixed acceptable fractional loss in the intercalate count. -/
abbrev tolerance : ℝ := 0.000000000001

/-- Hamming-distance input for finite group rounding. The base permutation is
the identity and *every* retained row has small square defect. -/
structure RoundInput (m : ℕ) where
  A : Finset (Perm m)
  pos : 0 < A.card
  lo : (0.999 : ℝ) * m ≤ A.card
  hi : A.card ≤ m
  sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (0.9 : ℝ) ≤ hamm x y
  close : ∀ a ∈ A, ∃ U : Finset (Perm m), U ⊆ A ∧ (0.99 : ℝ)*A.card ≤ U.card ∧
    ∀ u ∈ U, ∃ v ∈ A, hamm (a*u) v ≤ 0.001
  one_mem : (1 : Perm m) ∈ A
  sq : ∀ a ∈ A, hamm (a^2) 1 ≤ 0.001

private lemma retain (P Q : Prop) (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ ind (P ∧ Q ∧ t ≤ 0.001) + (1 - ind P) + (1 - ind Q) + 1000*t := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases h : t ≤ 0.001 <;>
    simp [ind,hP,hQ,h] <;> linarith

private theorem clean [NeZero m] {L : Chart m} (D : ApproxData L tolerance) : Nonempty (RoundInput m) := by
  let p i j := hamm (D.g i*D.g j) (D.g (D.K i j))
  let s i := hamm ((D.g i)^2) 1
  let r i := av (hole L i)
  let c i := r i + s i + av (p i)
  have hp i j : 0 ≤ p i j := hamm_nonneg ..
  have hp' i : 0 ≤ av (p i) := av_nonneg (hp i)
  have hs i : 0 ≤ s i := hamm_nonneg ..
  have hr i : 0 ≤ r i := av_nonneg fun _ => ind_nonneg _
  have hn i : 0 ≤ c i := add_nonneg (add_nonneg (hr i) (hs i)) (hp' i)
  have hc : av c ≤ 21*tolerance := by
    simp only [c,av_add]
    linarith only [D.holes, D.squares, D.products]
  -- Discard high-cost rows once, retaining the identity base row.
  let J := univ.filter (fun i => c i ≤ 0.000001)
  have memJ i : i ∈ J ↔ c i ≤ 0.000001 := by simp [J]
  have part i : 1 ≤ ind (i ∈ J) + 1000000*c i := by
    by_cases h : i ∈ J
    · rw [ind_of_true h]; linarith only [hn i]
    · rw [ind_of_false h]; have := lt_of_not_ge (mt (memJ i).mpr h); linarith only [this]
  have dense : 0.999 ≤ av (fun i => ind (i ∈ J)) := by
    have ht := av_le part
    simp only [av_const, av_add, av_mul_left] at ht
    dsimp only [tolerance] at hc
    linarith only [ht, hc]
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have Jlow : (0.999 : ℝ)*m ≤ J.card := (le_div_iff₀ hm).mp ((av_mem J) ▸ dense)
  have Jhi : J.card ≤ m := by simpa using card_le_univ J
  have good i (hi : i ∈ J) : r i ≤ 0.000001 ∧ s i ≤ 0.000001 ∧ av (p i) ≤ 0.000001 := by
    have ht := (memJ i).mp hi
    dsimp only [c] at ht
    exact ⟨by linarith only [ht,hs i,hp' i], by linarith only [ht,hr i,hp' i],
      by linarith only [ht,hr i,hs i]⟩
  have sep i (hi : i ∈ J) j (hj : j ∈ J) (hij : i ≠ j) : 0.9 ≤ hamm (D.g i) (D.g j) := by
    linarith only [D.separated i j hij, (good i hi).1, (good j hj).1]
  have inj : Set.InjOn D.g ↑J := by
    intro i hi j hj he
    by_contra hij
    have h := sep i hi j hj hij
    rw [he, hamm_self] at h; norm_num at h
  let A := J.image D.g
  have cardA : A.card = J.card := card_image_of_injOn inj
  have baseJ : D.b ∈ J := by
    apply (memJ _).mpr
    simp only [c,s,p,D.base,D.baseK,one_pow,hamm_self,one_mul,Equiv.Perm.one_apply,av_const,add_zero]
    have hb := D.baseHole
    dsimp only [tolerance] at hb
    linarith only [hb]
  have baseA : (1 : Perm m) ∈ A := mem_image.mpr ⟨D.b, baseJ, D.base⟩
  refine ⟨⟨A, card_pos.mpr ⟨1, baseA⟩, cardA ▸ Jlow, cardA ▸ Jhi, ?_, ?_, baseA, ?_⟩⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact sep i hi j hj (fun he => hxy (congrArg D.g he))
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    -- Remove bad sources, bad targets and large product errors.
    let V := univ.filter (fun j => j ∈ J ∧ D.K i j ∈ J ∧ p i j ≤ 0.001)
    have memV j : j ∈ V ↔ j ∈ J ∧ D.K i j ∈ J ∧ p i j ≤ 0.001 := by simp [V]
    have sub : V ⊆ J := fun _ h => ((memV _).mp h).1
    have ht := av_le (fun j => retain (j ∈ J) (D.K i j ∈ J) (p i j) (hp i j))
    have ep : av (fun j => ind (D.K i j ∈ J)) = av (fun j => ind (j ∈ J)) :=
      av_perm (D.K i) (fun j => ind (j ∈ J))
    simp only [← memV, av_const, av_add, av_sub, av_mul_left, ep] at ht
    have hV : 0.99 ≤ av (fun j => ind (j ∈ V)) := by linarith only [ht, dense, (good i hi).2.2]
    rw [av_mem] at hV
    have hcard : (0.99 : ℝ)*J.card ≤ V.card :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Jhi) (by norm_num : (0:ℝ) ≤ 0.99)).trans
        ((le_div_iff₀ hm).mp hV)
    refine ⟨V.image D.g, image_subset_image sub, ?_, ?_⟩
    · rwa [cardA, card_image_of_injOn (inj.mono sub)]
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact ⟨D.g (D.K i j), mem_image_of_mem _ ((memV j).mp hj).2.1, ((memV j).mp hj).2.2⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    linarith only [(good i hi).2.1]

/-- Construct all the inputs to `RoundGroup.round_card_of_dist` from the chart. -/
theorem near_full_round_input (m : ℕ) (hm : 1 ≤ m) (L : Chart m) (hL : Latin L)
    (hI : (1-tolerance)*(m:ℝ)^3 ≤ (intercalates L).card) : Nonempty (RoundInput m) := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨D⟩ := chart_approx hL hI
  exact clean D

/-- Slightly stronger explicit constants than needed for the finite gap. -/
theorem gap_explicit (m : ℕ) (hm : 1 ≤ m) (L : Chart m) (hL : Latin L)
    (hI : (1-tolerance)*(m:ℝ)^3 ≤ (intercalates L).card) :
    ∃ k : ℕ, (0.999:ℝ)*m ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 1.1*m := by
  obtain ⟨D⟩ := near_full_round_input m hm L hL hI
  obtain ⟨k,h₁,h₂⟩ := Erdos713.RoundGroup.round_card_of_dist hamm hamm_self hamm_symm hamm_tri
    hamm_left hamm_right D.A D.pos D.sep D.close 1 D.one_mem
    ⟨D.A, Subset.rfl, by linarith only [Nat.cast_nonneg (α := ℝ) D.A.card], by simpa using D.sq⟩
  push_cast at h₁
  exact ⟨k, D.lo.trans h₁, h₂.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr D.hi) (by norm_num))⟩

/-- Finite gap theorem for almost maximal ordered intercalate counts. -/
theorem finite_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ), 1 ≤ m → ∀ L : Chart m,
    Latin L → (1-ε)*(m:ℝ)^3 ≤ (intercalates L).card →
    ∃ k : ℕ, (0.85:ℝ)*m ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 1.2*m := by
  refine ⟨tolerance, by norm_num [tolerance], fun m hm L hL hI => ?_⟩
  obtain ⟨k, h₁, h₂⟩ := gap_explicit m hm L hL hI
  exact ⟨k, by linarith only [h₁, Nat.cast_nonneg (α := ℝ) m], by linarith only [h₂, Nat.cast_nonneg (α := ℝ) m]⟩


end Erdos713.LatinInter
