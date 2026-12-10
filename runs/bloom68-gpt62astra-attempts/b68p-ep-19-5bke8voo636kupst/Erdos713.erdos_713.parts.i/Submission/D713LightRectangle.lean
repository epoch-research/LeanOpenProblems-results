import Submission.D713LightRows

/-! The two uses of the rectangle argument: colors can be actual middles
(bounded multiplicities) or ordered pairs (rich incidences). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset Function
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype V]

structure Rectangle (N T : V → Finset V) (col : V → V → W) where
  x : Fin 7 ↪ V
  y : Fin 8 ↪ V
  edges : ∀ i j, x i ∈ N (y j)
  rain : Injective (fun p : Fin 7 × Fin 8 ↦ col (x p.1) (y p.2))
  sep : ∀ j k, j ≠ k → Disjoint (T (y j)) (T (y k))

structure Tokens (T : V → Finset V) (q : ℕ) : Prop where
  self : ∀ y, y ∈ T y
  size : ∀ y, (T y).card ≤ q
  freq : ∀ z, (univ.filter (fun y ↦ z ∈ T y)).card ≤ q

theorem rectangle (X Y : Finset V) (N T : V → Finset V) (col : V → V → W) {k s b q : ℕ}
    (xp : X.Nonempty) (sp : 0 < s) (ratio : X.card ≤ k*s)
    (sub : ∀ y ∈ Y, N y ⊆ X) (deg : ∀ y ∈ Y, s+7*b ≤ (N y).card)
    (xc : ∀ y ∈ Y, ∀ z, ((N y).filter fun x ↦ col x y = z).card ≤ b)
    (yc : ∀ x z, (Y.filter fun y ↦ x ∈ N y ∧ col x y = z).card ≤ b)
    (tok : Tokens T q) (space : k^7 * (8*((q+7)*(q+7*b))) < Y.card) :
    Nonempty (Rectangle N T col) := by
  classical
  obtain ⟨x,H,hH,hcnt,ok⟩ := rows X Y N col xp sp ratio sub deg xc
  let C y := univ.image fun i : Fin 7 ↦ col (x i) y
  let P y := (T y).disjSum (C y)
  have width y (_ : y ∈ H) : (P y).card ≤ q+7 := by
    rw [card_disjSum]; exact Nat.add_le_add (tok.size _) (card_image_le.trans_eq (by simp))
  have freq z : (H.filter fun y ↦ z ∈ P y).card ≤ q+7*b := by
    cases z with
    | inl z => exact (card_le_card (show H.filter (fun y ↦ Sum.inl z ∈ P y) ⊆ univ.filter (fun y ↦ z ∈ T y) by intro y hy; exact mem_filter.mpr ⟨mem_univ _,inl_mem_disjSum.mp (mem_filter.mp hy).2⟩)).trans (by have := tok.freq z; omega)
    | inr z =>
      let B i := Y.filter fun y ↦ x i ∈ N y ∧ col (x i) y = z
      have sub' : H.filter (fun y ↦ Sum.inr z ∈ P y) ⊆ univ.biUnion B := by
        intro y hy; obtain ⟨hy,e⟩ := mem_filter.mp hy; obtain ⟨i,_,ei⟩ := mem_image.mp (inr_mem_disjSum.mp e)
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hH hy,(ok y hy).1 i,ei⟩⟩
      exact (card_le_card sub').trans ((card_biUnion_le_card_mul _ _ b (fun i _ ↦ yc (x i) z)).trans (by simp))
  have many : 8*((q+7)*(q+7*b)) < H.card := Nat.lt_of_mul_lt_mul_left (space.trans_le hcnt)
  obtain ⟨y,hy,sep⟩ := freshColumns H P many width freq
  have witness (i j) : Sum.inr (col (x i) (y j)) ∈ P (y j) := inr_mem_disjSum.mpr (mem_image_of_mem _ (mem_univ i))
  refine ⟨⟨⟨x,fun i j e ↦ (ok _ (hy 0)).2 (congrArg (fun u ↦ col u (y 0)) e)⟩,
    ⟨y,fun j k e ↦ by_contra fun ne ↦ Finset.disjoint_left.mp (sep j k ne) (witness 0 j) (e ▸ witness 0 k)⟩,
    fun i j ↦ (ok _ (hy j)).1 i,?_,?_⟩⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩ e
    change col (x i) (y j) = col (x u) (y v) at e
    obtain rfl : j = v := by_contra fun ne ↦ Finset.disjoint_left.mp (sep j v ne) (witness i j) (e ▸ witness u v)
    exact Prod.ext ((ok _ (hy j)).2 e) rfl
  · intro j k ne; apply Finset.disjoint_left.mpr; intro z hz hz'
    exact Finset.disjoint_left.mp (sep j k ne) (inl_mem_disjSum.mpr hz) (inl_mem_disjSum.mpr hz')
end
end D713.Pack.Light
