import Submission.HeavyRoute
import Submission.BroomExtract

/-! # The heavy gadget from a rich certificate

A zero-arm-length auxiliary broom supplies a large star in `Y`. Its centers both
certify the relay-pool size and provide the first originals when the parity calls
for them. We exclude one anchor in `X` from this auxiliary broom so that the
final broom can be extracted after the first originals and their apex are fixed.
-/

namespace E571

open Finset

private theorem restrict_rich {V : Type*} {G : SimpleGraph V} {j M N : ℕ} {x y : V}
    (h : M ≤ N) (H : RichPair G j N x y) : RichPair G j M x y := by
  obtain ⟨p,hp,hsep⟩ := H
  exact ⟨fun u => p (Fin.castLE h u), fun u => hp _,
    fun u v huv => hsep _ _ (fun he => huv (Fin.castLE_injective h he))⟩

private def AtLength (k m C j M : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (w : V) (X Y : Finset V),
    1 ≤ D → (∀ v, G.degree v ≤ D) → heavyRouteSize k m + m + 2 ≤ X.card →
    (∀ x ∈ X, G.Adj w x) → D^(j-1) ≤ C * Y.card →
    (∀ x ∈ X, ∀ y ∈ Y, RichPair G j M x y) →
    Nonempty (Routed G k (fun (_ _ : Fin m) => True))

private theorem gadget_at (k m C j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    ∃ M, AtLength k m C j M := by
  classical
  let S := heavyRouteSize k m
  let r := S+m
  let h := k/j
  let i := k%j
  have hk : k = h*j+i := by simpa [h,i,Nat.mul_comm] using (Nat.div_add_mod k j).symm
  have hh : 1 ≤ h := Nat.div_pos hjk (by omega)
  have hi : i < j := Nat.mod_lt _ (by omega)
  obtain ⟨L,hL⟩ := rich_broom j 0 r 1 C 1 hj (by omega)
  obtain ⟨Q,hQ⟩ := rich_broom j i m m C (m+1) hj hi
  refine ⟨S+L+Q, ?_⟩
  intro V _ G _ D w X Y hD deg hX hN large rich
  change S+m+2 ≤ X.card at hX
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < X.card by omega)
  have hrem := card_erase_of_mem hz
  obtain ⟨z',hz'⟩ := card_pos.mp (show 0 < (X.erase z).card by omega)
  obtain ⟨hne',hz'X⟩ := mem_erase.mp hz'
  obtain ⟨star⟩ := hL G D z' Y {z} hD deg large (by simp) (by simpa using hne')
    (fun y hy => restrict_rich (by omega) (rich z' hz'X y hy))
  let c : Fin r ↪ V := ⟨fun b => star.node (.inr (.inl b)),
    fun _ _ he => Sum.inl.inj (Sum.inr.inj (star.node.injective he))⟩
  have hcY (b : Fin r) : c b ∈ Y := star.leaf_mem b (0 : Fin 1)
  have hstar (t) : star.node t ≠ z := by simpa using star.avoid t
  let cy (b : Fin r) : Y := ⟨c b, hcY b⟩
  have cy_inj : Function.Injective cy := fun _ _ he => c.injective (congrArg Subtype.val he)
  have hrY : r ≤ Y.card := by simpa using Fintype.card_le_of_injective cy cy_inj
  have hY : S ≤ Y.card := (Nat.le_add_right S m).trans hrY
  obtain ⟨p,A,ha,hside,hp,hAz⟩ :
      ∃ (p : V) (A : Fin m ↪ V), (∀ a, G.Adj p (A a)) ∧
        (∀ a, A a ∈ (if h%2=1 then X else Y)) ∧ p ≠ z ∧ (∀ a, A a ≠ z) := by
    by_cases odd : h % 2 = 1
    · obtain ⟨A,hA⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (s := X.erase z)
        (by simpa using (show m ≤ (X.erase z).card by omega))
      have hAs (a) := mem_erase.mp (show A a ∈ X.erase z from hA ⟨a,rfl⟩)
      exact ⟨w,A,fun a => hN _ (hAs a).2, fun a => by simpa [odd] using (hAs a).2,
        (hN z hz).ne, fun a => (hAs a).1⟩
    · let em := Fin.castLEEmb (show m ≤ r from Nat.le_add_left _ _)
      exact ⟨star.node (.inl ()), em.trans c, fun a => star.adj (em a),
        fun a => by simpa [odd] using hcY (em a), hstar _, fun a => hstar _⟩
  let Z := insert p (univ.image A)
  have hZ : Z.card ≤ m+1 := by
    have h1 := card_insert_le p (univ.image A)
    have h2 : (univ.image A).card ≤ m := by simpa using (card_image_le (s := univ) (f := A))
    dsimp [Z]
    omega
  have hzZ : z ∉ Z := by
    intro hm
    obtain he | hm := mem_insert.mp hm
    · exact hp he.symm
    · obtain ⟨a,_,he⟩ := mem_image.mp hm
      exact hAz a he
  obtain ⟨br⟩ := hQ G D z Y Z hD deg large hZ hzZ
    (fun y hy => restrict_rich (by omega) (rich z hz y hy))
  exact heavy_route hk hj hjk hh hi (show S ≤ X.card by omega) hY (show S ≤ S+L+Q by omega)
    rich p A ha hside br (mem_insert_self ..)
    (fun a => mem_insert_of_mem (mem_image_of_mem _ (mem_univ a)))

/-- A sufficiently large complete family of heavy pairs forces a two-apex routed gadget.
The first sample size is independent of the density constant `C`. The multiplicity `M`
is chosen after `C`, uniformly over all segment lengths `2 ≤ j ≤ k` and all hosts. -/
theorem heavy_gadget (k m : ℕ) : ∃ s : ℕ, ∀ C : ℕ, ∃ M : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j D : ℕ) (w : V) (X Y : Finset V),
    2 ≤ j → j ≤ k → 1 ≤ D → (∀ v, G.degree v ≤ D) → s ≤ X.card →
    (∀ x ∈ X, G.Adj w x) → D^(j-1) ≤ C * Y.card →
    (∀ x ∈ X, ∀ y ∈ Y, RichPair G j M x y) →
    Nonempty (Routed G k (fun (_ _ : Fin m) => True)) := by
  classical
  refine ⟨heavyRouteSize k m + m + 2, fun C => ?_⟩
  let J := {t : Fin (k+1) // 2 ≤ t.val}
  have localWitness (t : J) : ∃ N : ℕ, AtLength k m C t.val.val N :=
    gadget_at k m C _ t.property (by have := t.val.isLt; omega)
  choose N hN using localWitness
  refine ⟨univ.sup N, ?_⟩
  intro V _ G _ j D w X Y hj hjk hD deg hX hNw hY rich
  let t : J := ⟨⟨j, by omega⟩, hj⟩
  exact hN t G D w X Y hD deg hX hNw hY
    (fun x hx y hy => restrict_rich (le_sup (s := univ) (f := N) (mem_univ t)) (rich x hx y hy))

end E571
