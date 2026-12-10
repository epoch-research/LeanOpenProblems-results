import Submission.Wire713.CoreReady
import Submission.Wire713.ReadyCutCore

/-! # A uniform oriented cutoff for `Ready`

The only star input is the caller's minimum-degree criterion. The coefficient
`√(C+4)+1` depends only on its constant `C`; even the starting order can be
taken to depend on `b,h` alone. The cut is never reoriented or replaced by a
maximum cut.
-/

open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

namespace Wire713.Clean
namespace ReadyCut

/-- Coefficient of `√(r+1) n √n`. -/
def coefficient (C : ℕ) : ℝ := Real.sqrt ((C : ℝ)+4) + 1

/-- Sufficient starting order, not optimized. The first term permits high-degree
trimming, and the second absorbs its linear loss and the rounding of `D`. -/
def orderBound (b h : ℕ) : ℕ :=
  let m := (h+1)*(100*(b+1))
  max (2^m*h*m) ((100+2*m)^2)

private def target (C r n : ℕ) : ℕ := ((C+4)*(r+1)*n).sqrt + 100

private lemma target_sq (C r n : ℕ) : (C+4)*(r+1)*n < (target C r n)^2 := by
  apply (Nat.lt_succ_sqrt' _).trans_le
  exact Nat.pow_le_pow_left (by unfold target; omega) 2

private lemma fork_budget (C r b n : ℕ) :
    n*(r+2) + (2*b+1)*(n/(100*(b+1))) < (target C r n)^2 := by
  have cap : (2*b+1)*(n/(100*(b+1))) ≤ n :=
    (Nat.mul_le_mul_right _ (by omega : 2*b+1 ≤ 100*(b+1))).trans (Nat.mul_div_le _ _)
  calc
    _ ≤ n*(r+2) + n := Nat.add_le_add_left cap _
    _ = (r+3)*n := by ring
    _ ≤ (C+4)*(r+1)*n := Nat.mul_le_mul_right n
      ((by omega : r+3 ≤ 4*(r+1)).trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ C+4)))
    _ < _ := target_sq _ _ _

/-- Peeling costs `nD` and trimming costs at most `2mn`. Once `√n ≥ 100+2m`,
these costs together fit below the advertised uniform threshold. -/
private lemma cost_le (C r n m : ℕ) (hn : (100+2*m)^2 ≤ n) :
    ((n * target C r n + (2*m)*n : ℕ) : ℝ) ≤
      coefficient C * Real.sqrt ((r : ℝ)+1) * n * Real.sqrt n := by
  let t := (C+4)*(r+1)*n
  have hroot : (t.sqrt : ℝ) ≤ Real.sqrt ((C : ℝ)+4) * Real.sqrt ((r : ℝ)+1) * Real.sqrt n := by
    calc
      _ ≤ Real.sqrt (t : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ = _ := by
        dsimp [t]
        push_cast
        rw [Real.sqrt_mul (by positivity : 0 ≤ ((C : ℝ)+4)*((r : ℝ)+1)),
          Real.sqrt_mul (by positivity : 0 ≤ (C : ℝ)+4)]
  have hsmall : (100+2*(m : ℝ)) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hmul : Real.sqrt n ≤ Real.sqrt ((r : ℝ)+1) * Real.sqrt n :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r]))
  have hsum : (target C r n : ℝ) + 2*(m : ℝ) ≤
      coefficient C * Real.sqrt ((r : ℝ)+1) * Real.sqrt n := by
    change ((t.sqrt+100 : ℕ) : ℝ) + _ ≤ (Real.sqrt ((C : ℝ)+4)+1) * _ * _
    push_cast
    linarith only [hroot, hsmall.trans hmul]
  calc
    _ = ((target C r n : ℝ) + 2*(m : ℝ)) * n := by push_cast; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg n)).trans_eq (by ring)

variable {V : Type*} [Fintype V]

/-- Finite version with explicit coefficient and starting order. Its star premise
is only about this graph and this width. -/
theorem large_cut (G : SimpleGraph V) (A0 B0 : Finset V) (C r b h : ℕ)
    (hs : ∀ (A B : Finset V) (D : ℕ), A.Nonempty → Disjoint A B →
      (∀ x ∈ A, D ≤ (row G B x).card) → (∀ y ∈ B, D ≤ (row G A y).card) →
      100 ≤ D → C*(r+1)*Fintype.card V ≤ D^2 → Stars G A B r)
    (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G) (hn : orderBound b h ≤ Fintype.card V)
    (hd : Disjoint A0 B0)
    (he : coefficient C * Real.sqrt ((r : ℝ)+1) * Fintype.card V * Real.sqrt (Fintype.card V) <
      (cutCount G A0 B0 : ℝ)) : ∃ A ⊆ A0, ∃ B ⊆ B0, Ready G A B r b := by
  classical
  let n := Fintype.card V
  let q := 100*(b+1)
  let m := (h+1)*q
  let D := target C r n
  have hn₁ : 2^m*h*m ≤ n := (le_max_left _ _).trans hn
  have hn₂ : (100+2*m)^2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨A₁, hA₁, B₁, hB₁, capA, capB, htrim⟩ := trim_high G A0 B0 q h
    (by dsimp [q]; omega) hf hn₁
  have hcost : n*D + (2*m)*n < cutCount G A0 B0 := by
    exact_mod_cast lt_of_le_of_lt (cost_le C r n m hn₂) he
  change cutCount G A0 B0 ≤ cutCount G A₁ B₁ + (2*m)*n at htrim
  have hd₁ : Disjoint A₁ B₁ := hd.mono hA₁ hB₁
  obtain ⟨A, hA, B, hB, hne, dA, dB⟩ := prune_nonempty G D A₁ B₁ hd₁
    (by change n*D < cutCount G A₁ B₁; omega)
  have hab : Disjoint A B := hd₁.mono hA hB
  have hsquare : C*(r+1)*n ≤ D^2 :=
    (Nat.mul_le_mul_right n (Nat.mul_le_mul_right (r+1) (by omega : C ≤ C+4))).trans (target_sq C r n).le
  have stars := hs A B D hne hab dA dB (by dsimp [D, target]; omega) hsquare
  refine ⟨A, hA.trans hA₁, B, hB.trans hB₁, ready_of_degrees G A B r b D (n/q) hab stars dA dB
    (fun x hx => (card_le_card inter_subset_left).trans (capA x (hA hx)))
    (fun y hy => (card_le_card inter_subset_left).trans (capB y (hB hy))) ?_⟩
  exact fork_budget C r b n

end ReadyCut

/-- Uniform oriented cutoff from a uniform star criterion. The existential
coefficient is outside *all* width, forbidden-set, and biclique-size quantifiers. -/
theorem readyCut_of_stars.{u} (C : ℕ)
    (hs : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (r D : ℕ),
      A.Nonempty → Disjoint A B →
      (∀ x ∈ A, D ≤ (G.neighborFinset x ∩ B).card) →
      (∀ y ∈ B, D ≤ (G.neighborFinset y ∩ A).card) →
      100 ≤ D → C*(r+1)*Fintype.card V ≤ D^2 → Stars G A B r) :
    ∃ K : ℝ, 0 < K ∧ ∀ r b h : ℕ, 1 ≤ r → 1 ≤ b → 1 ≤ h →
      ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        Fintype.card V = n → (completeBipartiteGraph (Fin h) (Fin h)).Free G →
        ∀ A0 B0 : Finset V, Disjoint A0 B0 →
          K * Real.sqrt ((r : ℝ)+1) * n * Real.sqrt n < (cutCount G A0 B0 : ℝ) →
          ∃ A ⊆ A0, ∃ B ⊆ B0, Ready G A B r b := by
  refine ⟨ReadyCut.coefficient C, by unfold ReadyCut.coefficient; positivity, ?_⟩
  intro r b h _hr _hb _hh
  filter_upwards [eventually_ge_atTop (ReadyCut.orderBound b h)] with n hn
  intro V _ G hnV hf A0 B0 hd he
  subst n
  exact ReadyCut.large_cut G A0 B0 C r b h (fun A B D => hs G A B r D) hf hn hd he

end Wire713.Clean
