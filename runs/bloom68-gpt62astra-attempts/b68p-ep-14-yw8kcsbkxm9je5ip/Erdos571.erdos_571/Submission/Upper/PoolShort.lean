import Submission.Upper.PoolBiclique

/-! With length two, a sibling list of leaves and its parent form the
ordinary star on the first side. With length three, the first star moves
up one level: its branches have many private leaf ports for the extra
ordinary edge. Stars on the second side always have their slots in the
common rich pool. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch Bounce Hub

variable {N V : Type} {G : SimpleGraph V} {h k t d Q s : ℕ}

private def bottom (W : Twigs G N (t+1) d) (width : t+1 ≤ d) : Stars G N (t+1) where
  name := (⟨fun (i,j) ↦ (i,some (Fin.last t,j.map (Fin.castLE width))), by
    rintro ⟨i,_|j⟩ ⟨i',_|j'⟩ eq <;> simp_all⟩ : StarPos N (t+1) ↪ TwigPos N (t+1) d).trans W.name
  edge i j := W.tip i (Fin.last t) (Fin.castLE width j)

private def top (W : Twigs G N (t+1) d) : Stars G N (t+1) where
  name := (⟨fun (i,j) ↦ (i,j.map (fun u ↦ (u,none))), by
    rintro ⟨i,_|j⟩ ⟨i',_|j'⟩ eq <;> simp_all⟩ : StarPos N (t+1) ↪ TwigPos N (t+1) d).trans W.name
  edge i j := W.stem i j

/-- Either use a direct rich pair, or its two-lift with a freshly chosen
leaf port at the first end. The avoidance statement is over underlying
vertices (in particular, it pays for the appended endpoint). -/
lemma first_stars (W : Twigs G N (t+1) d) (Y : Finset V) (short : k = 2 ∨ k = 3)
    (width : t+1 ≤ d) (ports : 3*Q < d) (room : 3*Q+1 < s)
    (cross : ∀ i j l, ∀ y ∈ Y, RichEnds G 2 s (W.leaf i j l) y) :
    ∃ F : Stars G N (t+1), ∀ i j y, y ∈ Y → F.name (i,some j) ≠ y → RichEnds G k Q (F.name (i,some j)) y := by
  classical
  rcases short with rfl | rfl
  · exact ⟨bottom W width,fun i j y hy _ ↦ pack_draw (fun T hT ↦ rich_draw (cross i (Fin.last t) _ y hy) T (by omega))⟩
  refine ⟨top W,?_⟩
  intro i j y hy ne
  let x := (top W).name (i,some j)
  apply Middle.rich_reverse
  apply pack_draw
  intro T hT
  have inj : Function.Injective (W.leaf i j) := fun l l' eq ↦ by simpa using W.name.injective eq
  have enough : T.card < (univ.image (W.leaf i j)).card := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]; omega
  obtain ⟨p,hp,fresh⟩ := exists_mem_notMem_of_card_lt_card enough
  obtain ⟨l,_,rfl⟩ := mem_image.mp hp
  have fee := card_insert_le x T
  exact draw_snoc (rich_draw (Middle.rich_reverse (cross i j l y hy)) (insert x T) (by omega)) (Ne.symm ne) fresh (W.tip i j l).symm

/-- Short cases of the two-path estimate, for the original clean power. -/
theorem few_short (a : Hubs h → ℕ) (hk : k = 2 ∨ k = 3) : Few (Alg.cleanPower (template a k) t) 2 := by
  classical
  apply few_of_rectangles (m := 1) (fun d hd hd' ↦ by omega)
  intro C
  let Q := liftSize a k t+1
  let d := (t+1)+3*Q+1
  let Z := Fintype.card (StarPos (Root a) (t+1))
  let M := Z+Z+1
  obtain ⟨s₀,force⟩ := grouped (Root a) (t+1) d M C
  let s := s₀+3*Q+2
  refine ⟨s,0,?_⟩
  intro n D G _ _ deg E
  obtain ⟨Y,W,⟨B⟩,cross⟩ := force (by dsimp [s]; omega : s₀ ≤ s) deg E
  obtain ⟨F,first⟩ := first_stars W Y hk (by dsimp [d]; omega) (Q := Q) (by dsimp [d]; omega) (by dsimp [s]; omega) cross
  let T := univ.image F.name
  have fee : T.card ≤ Z := card_image_le.trans_eq card_univ
  obtain ⟨U,second,away⟩ := B.stars (N := Root a) (b := t+1) (fun _ ↦ false) T (by change T.card + Z < M; dsimp [M]; omega)
  have apart (p q) : F.name p ≠ U.name q := fun he ↦ away q (he ▸ mem_image_of_mem _ (mem_univ p))
  let S := F.splice U color apart
  apply Frame.realize (Q := Q) _ (by omega) (Nat.lt_succ_self _)
  apply S.frame
  intro i i' hi hi' j j'
  change RichEnds G k Q (if color i then U.name _ else F.name (i,some j)) (if color i' then U.name (i',some j') else F.name _)
  rw [hi,hi']; exact first i j _ (B.ports (second i' j')) (apart _ _)

end Erdos571.Local.Pool
