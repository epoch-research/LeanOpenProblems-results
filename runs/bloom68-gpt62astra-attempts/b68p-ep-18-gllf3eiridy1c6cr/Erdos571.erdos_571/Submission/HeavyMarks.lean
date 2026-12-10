import Submission.HeavyCommon
import Submission.WalkTools

namespace E571.HeavyTools
open Finset SimpleGraph
open scoped Classical

/-- All the admissible paths between given ordered endpoints. -/
noncomputable def between {V : Type} {j : ℕ} (A : Finset (Word V j)) (x y : V) :=
  A.filter (fun p => p 0 = x ∧ p (Fin.last j) = y)

/-- A heavy path through the chosen second vertex marks its endpoints. A marked
pair admits at most `D` such witnesses through this vertex, but at least `L`
admissible paths in total. -/
theorem marked_shores {V : Type} [Fintype V] (G : SimpleGraph V) {m t K E D d L : ℕ}
    (A : Finset (Word V (m+1))) (hp : Prepared G (m+1) D A) (hm : 0 < m) (hK : 0 < K)
    (hdeg : ∀ v, G.degree v ≤ K*d) (hd : 2*(2*(E*D)*K^m)*t < d)
    (hmany : Fintype.card V * d^(m+1) < E*(heavy A L).card) :
    ∃ (w : V) (I T : Finset V), I.card = t ∧ (∀ x ∈ I, G.Adj w x) ∧
      d^m ≤ commonCoeff (E*D) (K^m) K t * T.card ∧ Disjoint (insert w I) T ∧
      ∀ x ∈ I, ∀ y ∈ T, L ≤ (between A x y).card := by
  let sec (p : Word V (m+1)) := p (0 : Fin (m+1)).succ
  let stop (p : Word V (m+1)) := p (Fin.last (m+1))
  let tail (p : Word V (m+1)) : Word V m := fun i => p i.succ
  have hlen : 1+m ≤ m+1 := by omega
  have htail : (fun p : Word V (m+1) => piece p 1 m hlen) = tail := by
    funext p i; apply congrArg p; apply Fin.ext; simp [Nat.add_comm]
  have hsum := card_eq_sum_card_fiberwise (f := sec) (s := heavy A L) (t := univ)
    (fun _ _ => mem_univ _)
  have hmore : (∑ _w : V, d^(m+1)) < ∑ w : V, E*((heavy A L).filter (sec · = w)).card := by
    rw [← mul_sum, ← hsum]; simpa using hmany
  obtain ⟨w, _, hw⟩ := exists_lt_of_sum_lt hmore
  let H := (heavy A L).filter (sec · = w)
  change d^(m+1) < E*H.card at hw
  have inA {p : Word V (m+1)} (h : p ∈ H) : p ∈ A := (mem_filter.mp (mem_filter.mp h).1).1
  have second {p : Word V (m+1)} (h : p ∈ H) : sec p = w := (mem_filter.mp h).2
  let X := G.neighborFinset w
  let Y := H.image stop
  let R (x y : V) := ∃ p ∈ H, p 0 = x ∧ stop p = y
  have inX {p : Word V (m+1)} (h : p ∈ H) : p 0 ∈ X := by
    apply (G.mem_neighborFinset ..).mpr
    rw [← second h]; exact ((hp.1 p (inA h)).1 0).symm
  have hX : X.card ≤ K*d := hdeg w
  have hY : Y.card ≤ K^m*d^m := by
    let W := (walks G m).filter (fun q => q 0 = w)
    have hsub : Y ⊆ W.image (fun q => q (Fin.last m)) := by
      intro y hy; obtain ⟨p, h, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨tail p, mem_filter.mpr ⟨?_, second h⟩, rfl⟩
      have hqw : WalkWord G (piece p 1 m hlen) := walk_piece (hp.1 p (inA h)).1
      rw [show piece p 1 m hlen = tail p from congrFun htail p] at hqw
      simpa [walks] using hqw
    exact (card_le_card hsub).trans (card_image_le.trans ((walk_from_le G hdeg m w).trans_eq (mul_pow ..)))
  have hcount : H.card ≤ D * ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
    rw [card_eq_sum_card_fiberwise (f := stop) (s := H) (t := Y) (fun _ h => mem_image_of_mem _ h),
      mul_sum]
    refine sum_le_sum fun y _ => card_le_mul_card_image_of_maps_to (f := fun p => p 0) ?_ D ?_
    · intro p h; obtain ⟨h, he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨inX h, p, h, rfl, he⟩
    · intro x _
      have hsmall := hp.2 m 1 hm (by omega) hlen w y
      rw [htail] at hsmall
      refine le_trans (card_le_card_of_injOn tail ?_ ?_) hsmall
      · intro p h; obtain ⟨h, _⟩ := mem_filter.mp h; obtain ⟨h, he⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_image_of_mem _ (inA h), second h, he⟩
      · intro p h q h' he
        funext i; exact Fin.cases ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
          (fun a => congrFun he a) i
  have hden : d*d^m ≤ (E*D) * ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
    rw [Nat.mul_comm d _, ← pow_succ, Nat.mul_assoc E D]; exact hw.le.trans (Nat.mul_le_mul_left _ hcount)
  obtain ⟨I, T, hI, hc, hT, hsize, hR⟩ := common_choice X Y R (pow_pos hK m)
    (pow_pos (by omega : 0 < d) m) hd hX hY (by convert! hden using 1; congr!)
  refine ⟨w, I, T, hc, fun x hx => (G.mem_neighborFinset ..).mp (hI hx), hsize,
    disjoint_left.mpr ?_, ?_⟩
  · intro v hv hy
    rcases mem_insert.mp hv with rfl | hx
    · obtain ⟨p, h, he⟩ := mem_image.mp (hT hy)
      have hinj := (hp.1 p (inA h)).2
      have heq := congrArg Fin.val (hinj (he.trans (second h).symm))
      change m+1 = 1 at heq; omega
    · obtain ⟨p, h, h0, he⟩ := hR v hx v hy
      have hinj := (hp.1 p (inA h)).2
      have heq := congrArg Fin.val (hinj (h0.trans he.symm))
      change 0 = m+1 at heq; omega
  · intro x hx y hy
    obtain ⟨p, h, rfl, rfl⟩ := hR x hx y hy
    exact (mem_filter.mp (mem_filter.mp h).1).2

end E571.HeavyTools
