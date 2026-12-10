import Submission.BranchInterfaces
import Submission.BranchDichotomyPruning

/-! The heavy-or-diffuse dichotomy for anchored subdivisions. In the absence
of an anchored embedding, pruning leaves enough paths with bounded subpath
loads. Pinning the two outer ends gives `Links`. -/

noncomputable section
namespace Erdos571.Branch

open Finset DichotomyAux

variable {V : Type} {G : SimpleGraph V}

/-- A lower bound at the `D^t` scale; the degree threshold absorbs both
rounding in `D/K` and the vertices lost while constructing a simple path. -/
private theorem long_mass [Fintype V] (ct : Counts) {K D t : ℕ} (hK : 0 < K)
    (hD : (2*t+1)*K ≤ D) (hnear : Near G K D) :
    Fintype.card V * D^t ≤ (2*K)^t * (paths G t).card := by
  let d := D / K
  have hd : ∀ x, d ≤ degree G x := fun x => Nat.div_le_of_le_mul (hnear.2 x)
  have hlarge : 2*t+1 ≤ d := (Nat.le_div_iff_mul_le hK).mpr hD
  have hscale : D ≤ 2*K*(d-t) := calc
    D ≤ K*(d+1) := (Nat.lt_mul_div_succ D hK).le
    _ ≤ K*(2*(d-t)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl
  calc
    _ ≤ Fintype.card V * (2*K*(d-t))^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hscale t)
    _ = (2*K)^t * (Fintype.card V * (d-t)^t) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (ct.lower G hd t)

/-- Pigeonhole over the two outer ends, cancelling a factor of `|V|`. -/
private theorem pin_ends [Fintype V] {t D T : ℕ} (A : Finset (Word V t))
    (hn : 0 < Fintype.card V) (hmass : Fintype.card V * D^t ≤ T*A.card) :
    ∃ a b, D^t ≤ T * Fintype.card V * (ends A a b).card := by
  classical
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨⟨a,b⟩, _, hmax⟩ := (univ : Finset (V × V)).exists_max_image
    (fun p => (ends A p.1 p.2).card) univ_nonempty
  have hcard : A.card ≤ (ends A a b).card * (univ : Finset (V × V)).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun w => (w 0, w (Fin.last t)))
      (fun _ _ => mem_univ _) _
    rintro ⟨x,y⟩ hxy
    apply (card_le_card ?_).trans (hmax (x,y) hxy)
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact mem_ends.mpr ⟨hw, congrArg Prod.fst he, congrArg Prod.snd he⟩
  rw [card_univ, Fintype.card_prod] at hcard
  refine ⟨a, b, Nat.le_of_mul_le_mul_left ?_ hn⟩
  calc
    Fintype.card V * D^t ≤ T*A.card := hmass
    _ ≤ T*((ends A a b).card * (Fintype.card V * Fintype.card V)) := Nat.mul_le_mul_left _ hcard
    _ = _ := by ac_rfl

open scoped Classical in
/-- In the two-ended fiber, the segment between the tips determines the
entire word, because only the prescribed outer vertices were omitted. -/
private theorem tip_load (F : Family G) (h : ℕ) (a b x y : V) :
    ((ends (F.words (h+3)) a b).filter (fun w => tipL w = x ∧ tipR w = y)).card ≤
      (ends (F.words (h+1)) x y).card := by
  let mid (w : Word V (h+3)) := subWord w 1 (h+1) (by omega)
  apply card_le_card_of_injOn mid
  · intro w hw
    obtain ⟨hw, hx, hy⟩ := mem_filter.mp hw
    refine mem_ends.mpr ⟨F.piece (mem_ends.mp hw).1 1 (h+1) (by omega), hx, ?_⟩
    calc mid w (Fin.last (h+1)) = tipR w := congrArg w (Fin.ext (show 1+(h+1) = h+2 by omega))
         _ = y := hy
  · intro u hu v hv he
    obtain ⟨_, hu0, hul⟩ := mem_ends.mp (mem_filter.mp hu).1
    obtain ⟨_, hv0, hvl⟩ := mem_ends.mp (mem_filter.mp hv).1
    funext i
    by_cases hi : i.val = 0
    · rw [show i = 0 from Fin.ext hi, hu0, hv0]
    by_cases hl : i.val = h+3
    · rw [show i = Fin.last (h+3) from Fin.ext hl, hul, hvl]
    let k : Fin (h+1+1) := ⟨i.val-1, by have := i.isLt; omega⟩
    have e : (⟨1+k.val, by have := k.isLt; omega⟩ : Fin (h+3+1)) = i :=
      Fin.ext (by dsimp [k]; omega)
    simpa only [mid, subWord, e] using congrFun he k

open scoped Classical in
/-- A pinned interior vertex splits the word into two segments, both of
length at most `h+1`. This bounds the load in the entire two-ended fiber. -/
private theorem inside_load (F : Family G) {h L : ℕ}
    (load : ∀ k ≤ h+1, ∀ x y, (ends (F.words k) x y).card ≤ L) (a b : V) (i : Fin h) (z : V) :
    ((ends (F.words (h+3)) a b).filter (fun w => inside w i = z)).card ≤ L*L := by
  let p := i.val+2
  let q := h+3-p
  have hi := i.isLt
  have hp : p ≤ h+1 := by dsimp [p]; omega
  have hq : q ≤ h+1 := by dsimp [q, p]; omega
  have hlen : p+q = h+3 := by dsimp [q]; omega
  apply (split_load F hlen _ a z b ?_).trans (Nat.mul_le_mul (load p hp a z) (load q hq z b))
  intro w hw
  obtain ⟨hw, hz⟩ := mem_filter.mp hw
  obtain ⟨hw, ha, hb⟩ := mem_ends.mp hw
  exact ⟨hw, ha, hz, hb⟩

private theorem links_of_family [Fintype V] (F : Family G) {h L D T : ℕ}
    (hn : 0 < Fintype.card V) (load : ∀ k ≤ h+1, ∀ x y, (ends (F.words k) x y).card ≤ L)
    (mass : Fintype.card V * D^(h+3) ≤ T*(F.words (h+3)).card) :
    Links G h (max T (max L (L*L))) D := by
  obtain ⟨a, b, hw⟩ := pin_ends (F.words (h+3)) hn mass
  refine ⟨a, b, ends (F.words (h+3)) a b, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hw, ha, hb⟩ := mem_ends.mp hw
    exact ⟨F.path hw, ha, hb⟩
  · intro x y
    exact (((tip_load F h a b x y).trans (load _ (le_refl _) x y)).trans (le_max_left ..)).trans
      (le_max_right ..)
  · intro i z
    exact ((inside_load F load a b i z).trans (le_max_right ..)).trans (le_max_right ..)
  · exact hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..)))

/-- Either there is a diffuse family of links or the anchored pattern occurs. -/
theorem dichotomy (ct : Counts) (reserv : ReservoirLaw) {P Q E : Type} (l : E → P) (r : E → Q)
    (h K : ℕ) (hK : 0 < K) (heavy : HeavyFor l r h) :
    ∃ B N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ),
      N < D → 0 < Fintype.card V → Near G K D → Links G h B D ∨ Anchored G l r h := by
  let t := h+3
  let C := (2*K)^t
  let J := h*(t+1)
  let T := (J+1)*C
  have hT : 0 < T := by dsimp [T,C]; positivity
  obtain ⟨L, N, build⟩ := hierarchy ct reserv l r heavy t T h (by dsimp [t]; omega) hT (le_refl _)
  refine ⟨max T (max L (L*L)), max N ((2*t+1)*K), ?_⟩
  intro V _ G D hD hn hnear
  by_cases ha : Anchored G l r h
  · exact Or.inr ha
  left
  obtain ⟨F, load, loss⟩ := build G D (by omega) hnear.1 hn ha
  have total := long_mass ct hK (t := t) (by omega) hnear
  have scale : (J+1)*(Fintype.card V * D^t) ≤ T*(F.words t).card + J*(Fintype.card V * D^t) := calc
    _ ≤ (J+1)*(C*(paths G t).card) := Nat.mul_le_mul_left _ total
    _ = T*(paths G t).card := (Nat.mul_assoc ..).symm
    _ ≤ _ := by simpa only [J, Nat.mul_assoc] using loss
  rw [Nat.succ_mul J] at scale
  exact links_of_family F hn load (by change Fintype.card V * D^t ≤ T*(F.words t).card; omega)

end Erdos571.Branch
