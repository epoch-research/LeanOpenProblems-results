import Submission.PathDefs
import Submission.LinkShape

namespace E571
namespace Linking
open SimpleGraph Finset
open scoped Classical
noncomputable section

/-- At a fixed pair of anchors the number of clean paths is bounded by a
constant times the extremal estimate on just `2*D` vertices. -/
theorem endpoint_bound (S : Shape) {k B D : ℕ} {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (upper : ∀ T : Shape, ¬ S.Mount T.graph T.color →
      (Fintype.card T.E : ℝ) ≤ C * (Fintype.card T.V : ℝ)^(1+x))
    {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hD : ∀ w, G.degree w ≤ D) (hf : ¬ S.Anchored k G)
    (a b : W) (s : Finset (Long W k))
    (hs : ∀ p ∈ s, IsPath G p ∧ p 0 = a ∧ p (Fin.last (k+3)) = b)
    (hpair : ∀ y : W × W, (s.filter (fun p => (left p,right p) = y)).card ≤ B)
    (hpin : ∀ (j : Fin k) y, (s.filter (fun p => inside p j = y)).card ≤ B) :
    (s.card : ℝ) ≤ (loss k B : ℝ) * (C * (2*(D:ℝ))^(1+x)) := by
  classical
  obtain ⟨R,hsub,hsz⟩ := select_reps s (fun p hp => (hs p hp).1.1) hpair hpin
  have hp := fun p (h : p ∈ R.paths) => hs p (hsub h)
  have hbound : (R.paths.card : ℝ) ≤ C * (2*(D:ℝ))^(1+x) := by
    rcases R.paths.eq_empty_or_nonempty with he | hn
    · rw [he, card_empty, Nat.cast_zero]; positivity
    let T := linkShape R
    have hcard : Fintype.card T.E = R.paths.card := Fintype.card_coe R.paths
    have horder : Fintype.card T.V ≤ 2*D := (link_order R G a b hp).trans (by
      have := hD a; have := hD b; omega)
    have ht := link_anchored R G a b hn hp
    have hle := upper T (fun hm => hf (lift_mount S T k G hm ht))
    rw [hcard] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast horder) (by linarith)) hC)
  exact (show (s.card : ℝ) ≤ (loss k B : ℝ) * R.paths.card by exact_mod_cast hsz).trans
    (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

/-- Sum the link estimate over the ordered endpoint pairs of the host. -/
theorem clean_count_bound (S : Shape) {k B D : ℕ} {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (upper : ∀ T : Shape, ¬ S.Mount T.graph T.color →
      (Fintype.card T.E : ℝ) ≤ C * (Fintype.card T.V : ℝ)^(1+x))
    {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hD : ∀ w, G.degree w ≤ D) (hf : ¬ S.Anchored k G)
    (A : Finset (Long W k)) (hA : ∀ p ∈ A, IsPath G p)
    (hpin : ∀ a b z, ∀ i : Fin (k+4), 1 < i.val → i.val < k+2 →
      (A.filter (fun p => p 0 = a ∧ p (Fin.last (k+3)) = b ∧ p i = z)).card ≤ B)
    (hpair : ∀ a b u v, (A.filter (fun p => p 0 = a ∧ p (Fin.last (k+3)) = b ∧ p 1 = u ∧
      p ⟨k+2,by omega⟩ = v)).card ≤ B) :
    (A.card : ℝ) ≤ (Fintype.card W : ℝ)^2 * ((loss k B : ℝ) * (C * (2*(D:ℝ))^(1+x))) := by
  classical
  let ends (p : Long W k) := (p 0, p (Fin.last (k+3)))
  let part (z : W × W) := A.filter (fun p => ends p = z)
  let H := (loss k B : ℝ) * (C * (2*(D:ℝ))^(1+x))
  have localBound (z : W × W) : ((part z).card : ℝ) ≤ H := by
    obtain ⟨a,b⟩ := z
    have mem {p} (hp : p ∈ part (a,b)) : p ∈ A ∧ p 0 = a ∧ p (Fin.last (k+3)) = b :=
      ⟨(mem_filter.mp hp).1, congrArg Prod.fst (mem_filter.mp hp).2, congrArg Prod.snd (mem_filter.mp hp).2⟩
    apply endpoint_bound S hx hC upper G hD hf a b (part (a,b))
      (fun p hp => ⟨hA p (mem hp).1, (mem hp).2⟩)
    · rintro ⟨u,v⟩
      refine le_trans (card_le_card ?_) (hpair a b u v)
      intro p hp
      obtain ⟨h,eq⟩ := mem_filter.mp hp
      obtain ⟨ha,h₁,h₂⟩ := mem h
      exact mem_filter.mpr ⟨ha,h₁,h₂,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · intro j y
      let i : Fin (k+4) := ⟨j.val+2,by have := j.isLt; omega⟩
      refine le_trans (card_le_card ?_) (hpin a b y i (by dsimp [i]; omega) (by dsimp [i]; have := j.isLt; omega))
      intro p hp
      obtain ⟨h,eq⟩ := mem_filter.mp hp
      obtain ⟨ha,h₁,h₂⟩ := mem h
      exact mem_filter.mpr ⟨ha,h₁,h₂,eq⟩
  have eq : A.card = ∑ z, (part z).card :=
    card_eq_sum_card_fiberwise (f := ends) (fun _ _ => mem_univ _)
  calc
    (A.card : ℝ) = ∑ z, ((part z).card : ℝ) := by exact_mod_cast eq
    _ ≤ ∑ _ : W × W, H := sum_le_sum fun z _ => localBound z
    _ = _ := by simp [H,sq]

/-- Cancel the positive factors `n` and `d^(1+x)` before taking the
positive real root. Here `k+3` counts all edges including the two short ones. -/
theorem degree_from_count {k : ℕ} {x M n d : ℝ} (hx' : x < 1) (hM : 0 ≤ M) (hn : 0 < n) (hd : 0 < d)
    (h : n * d^(k+3) ≤ n^2 * M * d^(1+x)) :
    d ≤ M^(((k:ℝ)+2-x)⁻¹) * n^(((k:ℝ)+2-x)⁻¹) := by
  let z := (k:ℝ)+2-x
  have hz : 0 < z := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have prod : d^z * d^(1+x) = d^(k+3) := by
    rw [← Real.rpow_add hd, show z + (1+x) = ((k+3 : ℕ) : ℝ) by dsimp [z]; push_cast; ring,
      Real.rpow_natCast]
  have hp : d^z ≤ M*n := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hd (1+x))
    apply le_of_mul_le_mul_left _ hn
    calc
      n * (d^z * d^(1+x)) = n * d^(k+3) := by rw [prod]
      _ ≤ _ := h
      _ = n * (M*n * d^(1+x)) := by ring
  have root := (Real.le_rpow_inv_iff_of_pos hd.le (mul_nonneg hM hn.le) hz).mpr hp
  rwa [Real.mul_rpow hM hn.le] at root

end
end Linking
open Linking in
/-- The two short links transfer a colored upper estimate on `S` to an
almost-regular degree estimate for its anchored subdivision. -/
theorem link_bound (S : Shape) (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (hU : S.Upper x) (hc : ∀ K, 1 ≤ K → CleanPaths S k K) :
    S.RegBound k (((k:ℝ)+2-x)⁻¹) := by
  classical
  obtain ⟨C,hC,hup⟩ := hU
  have upper (T : Shape) (hn : ¬ S.Mount T.graph T.color) :
      (Fintype.card T.E : ℝ) ≤ C * (Fintype.card T.V : ℝ)^(1+x) :=
    (Nat.cast_le.mpr (edges_le_graph T)).trans (hup T.V T.graph T.color (proper_graph T) hn)
  intro K hK
  obtain ⟨B,d₀,clean⟩ := hc K hK
  let M := (B:ℝ) * (loss k B : ℝ) * C * (2*(K:ℝ))^(1+x)
  let y := ((k:ℝ)+2-x)⁻¹
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M^y+1, max d₀ 1, add_pos_of_nonneg_of_pos (Real.rpow_nonneg hM _) zero_lt_one, ?_⟩
  intro W _ _ G _ d hd hdeg hf
  obtain ⟨A,hl,hA,hpin,hpair⟩ := clean W G d (by omega) hdeg hf
  have hpaths := clean_count_bound S hx hC.le upper G (fun w => (hdeg w).2) hf A hA hpin hpair
  have hcount : (Fintype.card W : ℝ) * (d:ℝ)^(k+3) ≤ (Fintype.card W : ℝ)^2 * M * (d:ℝ)^(1+x) := calc
    _ ≤ (B:ℝ) * A.card := by exact_mod_cast hl
    _ ≤ _ := mul_le_mul_of_nonneg_left hpaths (Nat.cast_nonneg B)
    _ = _ := by
      rw [Nat.cast_mul K d, ← mul_assoc (2:ℝ) K d,
        Real.mul_rpow (by positivity : 0 ≤ 2*(K:ℝ)) (Nat.cast_nonneg d)]
      dsimp only [M]; ring
  have hn : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  exact (degree_from_count hx' hM hn hd' hcount).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hn.le y))

end E571
