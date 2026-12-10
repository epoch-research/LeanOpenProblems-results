import Submission.PathCount

namespace Apex571.RichSmall
open Finset SimpleGraph
open scoped Classical

private def tail {W : Type} {r : ℕ} (p : Chain W (r+1)) : Chain W r := fun i => p i.succ

private theorem tail_eq_seg {W : Type} {r : ℕ} (p : Chain W (r+1)) :
    tail p = seg p 1 r (by omega) := by
  funext i
  exact congrArg p (Fin.ext (Nat.add_comm ..))

/-- Fix the second vertex in many rich, short-good reference paths. Count *distinct*
(near, far) incidences using the good fixed-end bound on the suffix. -/
theorem pivot_pairs {W : Type} [Fintype W] (G : SimpleGraph W) (r L D K F : ℕ)
    (ell : ℕ → ℕ) (hdeg : ∀ v, deg G v ≤ D)
    (hfiber : ∀ q w : W, ((goodPaths G r r ell).filter
      (fun p => p 0 = q ∧ p (Fin.last r) = w)).card ≤ F)
    (hbig : Fintype.card W * D^(r+1) < K *
      ((richPaths G (r+1) L) ∩ (goodPaths G (r+1) r ell)).card) :
    ∃ q : W, ∃ Y : Finset W, Y.card ≤ D^r ∧
      D * D^r < (K*F) * ∑ w ∈ Y,
        ((G.neighborFinset q).filter (fun x => Rich G (r+1) L x w)).card := by
  classical
  let s := (richPaths G (r+1) L) ∩ (goodPaths G (r+1) r ell)
  let second (p : Chain W (r+1)) := tail p 0
  let refs (q : W) := s.filter (fun p => second p = q)
  have hpivot : ∃ q, D^(r+1) < K * (refs q).card := by
    by_contra! hu
    apply hbig.not_ge
    have hs : s.card = ∑ q : W, (refs q).card := card_eq_sum_card_fiberwise
      (f := second) (s := s) (t := univ) (fun _ _ => mem_univ _)
    change K * s.card ≤ _
    rw [hs, mul_sum]
    exact (sum_le_sum (fun q _ => hu q)).trans_eq (by simp)
  obtain ⟨q, hq⟩ := hpivot
  let U := (paths G r).filter (fun p => p 0 = q)
  let Y := U.image (fun p => p (Fin.last r))
  refine ⟨q, Y, card_image_le.trans (paths_from_le G r D hdeg q), ?_⟩
  let X := G.neighborFinset q
  let opts (w : W) := X.filter (fun x => Rich G (r+1) L x w)
  let ends (p : Chain W (r+1)) : Σ _ : W, W := ⟨p (Fin.last (r+1)), p 0⟩
  have htail (p : Chain W (r+1)) (hp : p ∈ refs q) : tail p ∈ goodPaths G r r ell := by
    rw [tail_eq_seg]
    exact seg_good_mem (mem_inter.mp (mem_filter.mp hp).1).2 1 r (by omega)
  have hb : (refs q).card ≤ F * (Y.sigma opts).card := by
    apply card_le_mul_card_image_of_maps_to (f := ends)
    · intro p hp
      obtain ⟨hs, hsecond⟩ := mem_filter.mp hp
      obtain ⟨hrich, _⟩ := mem_inter.mp hs
      have hpath : IsPath G p := (mem_filter.mp (mem_filter.mp hrich).1).2
      apply mem_sigma.mpr
      exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp (htail p hp)).1, hsecond⟩ :
          tail p ∈ U), mem_filter.mpr ⟨(G.mem_neighborFinset q _).mpr
            (hsecond ▸ (hpath.2 (0 : Fin (r+1))).symm), (mem_filter.mp hrich).2⟩⟩
    · rintro ⟨w, x⟩ _
      refine le_trans ?_ (hfiber q w)
      apply card_le_card_of_injOn tail
      · intro p hp
        obtain ⟨hp', he⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨htail p hp', (mem_filter.mp hp').2, congrArg Sigma.fst he⟩
      · intro p hp p' hp' he
        have hends := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        have hhead : p 0 = p' 0 := congrArg (fun e : Σ _ : W, W => e.2) hends
        funext i
        exact Fin.cases hhead (congrFun he) i
  calc
    D * D^r = D^(r+1) := by rw [pow_succ, Nat.mul_comm]
    _ < K * (refs q).card := hq
    _ ≤ K * (F * (Y.sigma opts).card) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [card_sigma, Nat.mul_assoc]

end Apex571.RichSmall
