import Submission.PathDefs
import Submission.ExtractFanEmbed

namespace E571
open Finset SimpleGraph Extracting
open scoped Classical

private theorem rich_trim {W : Type} {G : SimpleGraph W} {l M T : ℕ} {x y : W}
    (h : M ≤ T) (hr : Rich G l T x y) : Rich G l M x y := by
  obtain ⟨p,hp,ha⟩ := hr
  exact ⟨fun a => p (Fin.castLE h a), fun a => hp _, fun a b hn => ha _ _ ((Fin.castLE_injective h).ne hn)⟩

/-- A heavy rectangle of rich pairs yields distinct neighboring rows and a full
injectively embedded tree, every leaf rich to every selected row. -/
theorem extractFan (l b M m : ℕ) (hl : 2 ≤ l) : ∃ M' D₀ : ℕ,
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    D₀ ≤ D → (∀ w, G.degree w ≤ D) → ∀ v (Y : Finset W), Y.card ≤ D^(l-1) →
    D^l ≤ b * richPairs G l M' v Y → Fan G l M m := by
  let B := b+1
  let C := rectLoss B (m+1)
  let K := Nat.card (Node m l) + m + 2
  let T := M + l*K*C + 1
  refine ⟨T, 4*B*(m+1)+1,?_⟩
  intro W _ G _ D h₀ hD v Y hY hRich
  have hd : 0 < D := by omega
  have hpow : D * D^(l-1) = D^l := by rw [Nat.mul_comm,pow_sub_one_mul (by omega : l ≠ 0)]
  let X := G.neighborFinset v
  have hX : X.card ≤ D := hD v
  have hrect : D * D^(l-1) ≤ B * (((X ×ˢ Y).filter fun xy => Rich G l T xy.1 xy.2).card) := by
    have he : richPairs G l T v Y = (((X ×ˢ Y).filter fun xy => Rich G l T xy.1 xy.2).card) := by
      unfold richPairs; dsimp only [X]; congr!
    rw [hpow,← he]
    exact hRich.trans (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
  obtain ⟨rows,Z,hrows,_,hZ,hsize⟩ := common_rectangle X Y (Rich G l T) (m+1) hd
    (Nat.pow_pos hd) (by omega) hX hY hrect
  let x := rows 0
  let row (i : Fin m) := rows i.succ
  let A := insert v (univ.image row)
  have adj (i : Fin (m+1)) : G.Adj v (rows i) := (G.mem_neighborFinset ..).mp (hrows i)
  have hx : x ∉ A := by
    intro hm; rcases mem_insert.mp hm with he | hm
    · exact (adj 0).ne he.symm
    · obtain ⟨i,_,hi⟩ := mem_image.mp hm
      exact Fin.succ_ne_zero i (rows.injective hi)
  have cap : A.card + Nat.card (Node m l) < K := by
    have hi : (univ.image row).card ≤ m := by simpa using card_image_le (s := univ) (f := row)
    have hb := card_insert_le v (univ.image row)
    dsimp only [A,K]; omega
  have hlow := rich_ways G Z hl x (hZ 0)
  have live : Viable G Z K l x := by
    by_contra hn
    have hub := ways_of_not_viable G Z hD K l x hn
    have hw : ways G Z l x ≤ l*K*D^(l-1) := by
      apply Nat.le_of_mul_le_mul_left (c := D) _ hd
      refine hub.trans_eq ?_; rw [← hpow]; ac_rfl
    have hzpos : 0 < Z.card := by
      have hp : 0 < D^(l-1) := Nat.pow_pos hd
      by_contra! he; rw [show Z.card = 0 by omega,mul_zero] at hsize; omega
    have hle : T * Z.card ≤ (l*K*C) * Z.card := calc
      T * Z.card ≤ l*K*D^(l-1) := hlow.trans hw
      _ ≤ l*K*(C*Z.card) := Nat.mul_le_mul_left _ hsize
      _ = _ := by ac_rfl
    have := Nat.le_of_mul_le_mul_right hle hzpos
    dsimp only [T] at this; omega
  obtain ⟨g,_,ga,gedge,gleaf⟩ := embed_viable cap hx live
  have row_mem (i : Fin m) : row i ∈ A := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have hpair : Function.Injective (Sum.elim row g) := Sum.elim_injective.mpr
    ⟨rows.injective.comp (Fin.succ_injective m),g.injective,fun i u e => ga u (e ▸ row_mem i)⟩
  let f : Unit ⊕ (Fin m ⊕ Node m l) → W := Sum.elim (fun _ => v) (Sum.elim row g)
  have hi : Function.Injective f := by
    refine Sum.elim_injective.mpr ⟨fun a b _ => Subsingleton.elim a b,hpair,?_⟩
    intro _ ab; cases ab with
    | inl i => exact (adj i.succ).ne
    | inr u => exact fun (e : v = g u) => ga u (e ▸ (mem_insert_self v (univ.image row)))
  exact ⟨⟨f,hi⟩,fun i => adj i.succ,fun u i h => gedge u i h,
    fun i u hu => rich_trim (by dsimp only [T]; omega) (hZ i.succ (g u) (gleaf u hu))⟩

end E571
