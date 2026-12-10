import Submission.HeavyCount

/-! The fixed-second-vertex count and the two small shores of the last-edge graph. -/
namespace T571.HeavyAux
open Finset SimpleGraph
open scoped Classical
variable {X : Type} [Fintype X] {G : SimpleGraph X}

noncomputable def reach (G : SimpleGraph X) (u : X) : ℕ → Finset X
  | 0 => {u}
  | n+1 => (reach G u n).biUnion (fun x ↦ G.neighborFinset x)

theorem card_reach {M : ℕ} (h : ∀ x, G.degree x ≤ M) (u : X) (n : ℕ) :
    (reach G u n).card ≤ M^n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [pow_succ]
    exact (card_biUnion_le_card_mul _ _ M (fun x _ ↦ (card_neighborFinset_eq_degree ..).le.trans
      (h x))).trans (Nat.mul_le_mul_right _ ih)

theorem in_reach {j : ℕ} {p : Seq X j} (hp : IsPath G p) (a n : ℕ) (ha : a+n ≤ j) :
    p ⟨a+n,by omega⟩ ∈ reach G (p ⟨a,by omega⟩) n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    apply mem_biUnion.mpr
    exact ⟨_,ih (by omega), (mem_neighborFinset ..).mpr (hp.2 ⟨a+n,by omega⟩)⟩

def Rich {j : ℕ} (P : Finset (Seq X j)) (B : ℕ) (x y : X) := B < (Fiber P x y).card

def denom (j K F A : ℕ) := 2 * (A*(F+1)*(K+1)^j)

/-- When the path estimate fails, there is a high minimum-degree pair, all of
whose second-shore vertices have a dense rich neighborhood among the neighbors of `w`. -/
theorem dense_pair [Nonempty X] {j K F A B d L : ℕ} (hj : 2 ≤ j) (hd : 0 < d)
    (hg : Almost G d K) (hB : 2*L*(denom j K F A)^2*(F+1) ≤ B)
    (P : Finset (Seq X j)) (hp : ∀ p ∈ P, IsPath G p) (hc : Caps P F)
    (hr : ∀ p ∈ P, Rich P B (p 0) (p (Fin.last j)))
    (hbig : Fintype.card X * d^j < A*P.card) :
    ∃ (w : X) (a b : Finset X), a.Nonempty ∧ b.Nonempty ∧
      (∀ x ∈ a, L < (row b G.Adj x).card) ∧ (∀ y ∈ b, L < (col a G.Adj y).card) ∧
      ∀ y ∈ b, (G.neighborFinset w).card ≤ denom j K F A *
        (col (G.neighborFinset w) (Rich P B) y).card := by
  classical
  cases j with
  | zero => omega
  | succ l =>
    let M := (K+1)*d
    have hM : 0 < M := Nat.mul_pos (by omega) hd
    have hmax (x : X) : G.degree x ≤ M := (hg x).2.trans (Nat.mul_le_mul_right d (by omega))
    let i : Fin (l+1+1) := ⟨1,by omega⟩
    let occ (w : X) := P.filter (fun p ↦ p i = w)
    obtain ⟨w,_,hw⟩ := univ.exists_max_image (fun w ↦ (occ w).card) univ_nonempty
    have hw' : P.card ≤ Fintype.card X * (occ w).card := by
      simpa only [card_univ] using count_cap (s := P) (t := univ) (fun p ↦ p i)
        (fun p _ ↦ mem_univ _) hw
    have hw'' : d^(l+1) < A*(occ w).card := Nat.lt_of_mul_lt_mul_left (hbig.trans_le (calc
      A*P.card ≤ A*(Fintype.card X*(occ w).card) := Nat.mul_le_mul_left _ hw'
      _ = Fintype.card X*(A*(occ w).card) := by ring))
    let S := G.neighborFinset w
    let Y := reach G w l
    let R := Rich P B
    have hS : S.card ≤ M := (card_neighborFinset_eq_degree ..).le.trans (hmax w)
    have hSp : 0 < S.card := hd.trans_le ((hg w).1.trans_eq (card_neighborFinset_eq_degree ..).symm)
    have hY : Y.card ≤ M^l := card_reach hmax ..
    have hlast (p : Seq X (l+1)) (h : p ∈ occ w) : p (Fin.last (l+1)) ∈ Y := by
      obtain ⟨hP,hi⟩ := mem_filter.mp h
      have he : (⟨1+l,by omega⟩ : Fin (l+1+1)) = Fin.last (l+1) := Fin.ext (by simp; omega)
      simpa only [Y,← hi,he] using in_reach (hp p hP) 1 l (by omega)
    have hfirst (p : Seq X (l+1)) (h : p ∈ occ w) : p 0 ∈ S := by
      obtain ⟨hP,hi⟩ := mem_filter.mp h
      apply (mem_neighborFinset ..).mpr
      exact hi ▸ ((hp p hP).2 0).symm
    have hocc : (occ w).card ≤ mass S Y R * F := by
      rw [card_eq_sum_card_fiberwise (f := fun p : Seq X (l+1) ↦ p (Fin.last (l+1))) hlast,
        mass, sum_mul]
      apply sum_le_sum
      intro y _
      apply count_cap (fun p ↦ p 0)
      · intro p h
        obtain ⟨hw,hy⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hfirst p hw,hy ▸ hr p (mem_filter.mp hw).1⟩
      · intro x _
        apply le_trans (card_le_card _) (hc x y w i (by change 1 ≠ 0; decide) (by change 1 < l+1; omega))
        intro p h
        obtain ⟨h,hx⟩ := mem_filter.mp h
        obtain ⟨h,hy⟩ := mem_filter.mp h
        obtain ⟨hP,hi⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hx,hy⟩,hi⟩
    let q := A*(F+1)*(K+1)^(l+1)
    let C := 2*q
    have hden : M*M^l ≤ q*mass S Y R := calc
      M*M^l = (K+1)^(l+1)*d^(l+1) := by rw [← mul_pow, pow_succ]; exact Nat.mul_comm ..
      _ ≤ (K+1)^(l+1)*(A*((mass S Y R)*F)) := Nat.mul_le_mul_left _
        (hw''.le.trans (Nat.mul_le_mul_left _ hocc))
      _ ≤ _ := by dsimp [q]; nlinarith only [Nat.zero_le ((K+1)^(l+1)*(A*mass S Y R))]
    let H := Y.filter (fun y ↦ M ≤ C*(col S R y).card)
    have hH : M^l ≤ C*H.card := retain Y _ hM hY (fun y _ ↦ (card_filter_le ..).trans hS) hden
    have hhi (y : X) (h : y ∈ H) : S.card ≤ C*(col S R y).card := hS.trans (mem_filter.mp h).2
    obtain ⟨x,_,hx⟩ := best_row S H R (card_pos.mp hSp) hhi
    let T := row H R x
    let U := reach G x l
    have hT : M^l ≤ C^2 * T.card := by
      exact (hH.trans (Nat.mul_le_mul_left _ hx)).trans_eq (by dsimp [T]; ring)
    have hTp : 0 < T.card := by
      by_contra! hh
      have hp := Nat.pow_pos hM (n := l)
      simp [Nat.eq_zero_of_le_zero hh] at hT
      omega
    have hU : U.card ≤ M^l := card_reach hmax ..
    have hTM : T.card ≤ M^l := (card_filter_le ..).trans ((card_filter_le ..).trans hY)
    have hdeg (y : X) (hy : y ∈ T) : 2*L*C^2 < (col U G.Adj y).card := by
      have hrich : B < (Fiber P x y).card := (mem_filter.mp hy).2
      let pi : Fin (l+1+1) := ⟨l,by omega⟩
      have hcount : (Fiber P x y).card ≤ (col U G.Adj y).card * F := by
        apply count_cap (fun p ↦ p pi)
        · intro p h
          obtain ⟨hp',h0,he⟩ := mem_filter.mp h
          have path := hp p hp'
          apply mem_filter.mpr
          constructor
          · simpa [U,← h0,pi] using in_reach path 0 l (by omega)
          · exact he ▸ path.2 (Fin.last l)
        · intro z _
          exact hc x y z pi (by dsimp [pi]; omega) (by dsimp [pi]; omega)
      apply Nat.lt_of_mul_lt_mul_right (a := F+1)
      exact ((hB.trans_lt hrich).trans_le hcount).trans_le (Nat.mul_le_mul_left _ (by omega))
    have hmass : L*(U.card+T.card) < mass U T G.Adj := calc
      _ ≤ L*(C^2*T.card+C^2*T.card) := Nat.mul_le_mul_left _ (Nat.add_le_add (hU.trans hT) (hTM.trans hT))
      _ = T.card*(2*L*C^2) := by ring
      _ < T.card*(2*L*C^2+1) := Nat.mul_lt_mul_of_pos_left (by omega) hTp
      _ ≤ _ := T.card_nsmul_le_sum (fun y ↦ (col U G.Adj y).card) (2*L*C^2+1) hdeg
    obtain ⟨a,_,b,hbt,H'⟩ := core U T G.Adj L hmass
    exact ⟨w,a,b,H'.1,H'.2.1,H'.2.2.1,H'.2.2.2,fun y hy ↦ hhi y (mem_filter.mp (hbt hy)).1⟩

end T571.HeavyAux
