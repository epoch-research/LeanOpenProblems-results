import Submission.Pullback
import Submission.Geometry

/-! # Extending local cheap bipartitions to a four-coloring

Use a bounded repair certificate on a neighborhood of all exceptional edges. Recursing there
with one fewer allowed exception, and selecting a clean boundary, permits splicing the inner
four-coloring into the old outer bipartition with the two color palettes interchanged.
-/

namespace Erdos74.Patch
universe u

open SimpleGraph

/-- The radii needed when the available repair has successively more exceptional edges. -/
def rad : ℕ → ℕ
  | 0 => 0
  | k + 1 => (2 * k + 1) * (2 * rad k + 1)

/-- The vertices incident with the finite list of allowed color conflicts. -/
private noncomputable def ends {V : Type*} (F : Finset (Sym2 V)) : Finset V := by
  classical exact F.biUnion Sym2.toFinset

private theorem card_ends_le {V : Type*} (F : Finset (Sym2 V)) : (ends F).card ≤ 2 * F.card := by
  classical
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul F Sym2.toFinset 2
  intro z _
  rw [Sym2.card_toFinset]
  split <;> decide

private theorem left_mem_ends {V : Type*} {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ ends F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

private def Good {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k (U : Finset V), U.card ≤ Cert.bound (2 * (k+1)) (rad (k+1)) k → Cert.CheapOn G U k

private theorem good_mono {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (hg : Function.Injective g) (h : Good H) : Good G := by
  classical
  intro k U hU
  exact Cert.CheapOn.pullback g hg (h k (U.image g) (Finset.card_image_le.trans hU))

/-- Strengthening the assertion of four-colorability: the first color coordinate is fixed
outside the specified radius of all exceptional edges. -/
private theorem build (k : ℕ) : ∀ {V : Type u} (G : SimpleGraph V), Good G →
    ∀ F : Finset (Sym2 V), F.card ≤ k → ∀ c : V → Fin 2,
    (∀ x y, G.Adj x y → s(x,y) ∉ F → c x ≠ c y) → ∀ p : Fin 2,
    ∃ C : V → Fin 2 × Fin 2, (∀ x y, G.Adj x y → C x ≠ C y) ∧
      (∀ x, ¬ Geo.HasNear G (ends F) x (rad k) → (C x).1 = p) := by
  classical
  induction k with
  | zero =>
    intro V G _ F hF c hc p
    refine ⟨fun x => (p, c x), ?_, by simp⟩
    intro x y hxy heq
    have h0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hc x y hxy (by simp [h0]) (congrArg Prod.snd heq)
  | succ k ih =>
    intro V G hG F hF c hc p
    let S := ends F
    let R := rad (k + 1)
    let B := Geo.Ball G S R
    let H : SimpleGraph B := G.induce B
    let g : H ↪g G := Embedding.induce B
    have hH : Good H := good_mono g.toHom g.injective hG
    obtain ⟨A, hA, hcov⟩ := Geo.ball_cover G S R
    have hs : S.card ≤ 2 * (k+1) := (card_ends_le F).trans (Nat.mul_le_mul_left 2 hF)
    obtain ⟨F', hF', c', hc'⟩ := Cert.upgrade H A (2 * (k+1)) R k (hA.trans hs) hcov (hH k)
    obtain ⟨C', hC', houter⟩ := ih H hH F' hF' c' hc' (p + 1)
    let T := ends F'
    let w := rad k
    have hT : T.card ≤ 2 * k := (card_ends_le F').trans (Nat.mul_le_mul_left 2 hF')
    have hR : (T.card+1)*(2*w+1) ≤ R :=
      Nat.mul_le_mul_right (2 * w + 1) (Nat.add_le_add_right hT 1)
    obtain ⟨r, hrR, far⟩ := Geo.ball_separate G S R w T hR
    let C (x : V) : Fin 2 × Fin 2 :=
      if hx : Geo.HasNear G S x r then C' ⟨x, hx.mono hrR⟩ else (p, c x)
    have hswap : p + 1 ≠ p := by fin_cases p <;> decide
    have boundary {x y : V} (hxy : G.Adj x y) (hx : Geo.HasNear G S x r)
        (hy : ¬ Geo.HasNear G S y r) : C x ≠ C y := by
      have hfirst := houter (⟨x, hx.mono hrR⟩ : B) (far hxy hx hy)
      intro heq
      have he := congrArg Prod.fst heq
      simp only [C, dif_pos hx, dif_neg hy] at he
      exact hswap (hfirst.symm.trans he)
    refine ⟨C, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : Geo.HasNear G S x r <;> by_cases hy : Geo.HasNear G S y r
      · simpa only [C, dif_pos hx, dif_pos hy] using hC' ⟨x, hx.mono hrR⟩ ⟨y, hy.mono hrR⟩ hxy
      · exact boundary hxy hx hy
      · exact (boundary hxy.symm hy hx).symm
      · have hn : s(x,y) ∉ F := by
          intro he
          apply hx
          exact Geo.near_of_mem (left_mem_ends he)
        intro he
        have he' := congrArg Prod.snd he
        simp only [C, dif_neg hx, dif_neg hy] at he'
        exact hc x y hxy hn he'
    · intro x hx
      have ho : ¬ Geo.HasNear G S x r := fun h => hx (h.mono hrR)
      simp [C, ho]

/-- Uniform finite four-color bound from cheap bipartitions on bounded subsets. -/
theorem fourColor {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : ∀ (k : ℕ) (U : Finset V),
      U.card ≤ Cert.bound (2*(k+1)) (rad (k+1)) k → Cert.CheapOn G U k) :
    ∃ C : V → Fin 2 × Fin 2, ∀ x y, G.Adj x y → C x ≠ C y := by
  classical
  let _ := Fintype.ofFinite (Sym2 V)
  let F : Finset (Sym2 V) := Finset.univ
  obtain ⟨C, hC, -⟩ := build F.card G hG F le_rfl (fun _ => 0)
    (fun _ _ _ hn => (hn (Finset.mem_univ _)).elim) 0
  exact ⟨C, hC⟩

end Erdos74.Patch
