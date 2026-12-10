import Submission.TidyPath

/-! Initial supply of long simple paths under a minimum degree assumption. -/

namespace E571.TidyProof
open Finset

variable {V : Type} (G : SimpleGraph V) [Fintype V]

open scoped Classical in
noncomputable def initial : System G where
  pool n := univ.filter fun p : Word V n ↦ Chain G p ∧ Function.Injective p
  valid := fun hp ↦ (mem_filter.mp hp).2
  sub := fun hp a j h ↦ mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp hp).2.1.piece a j h, inj_piece (mem_filter.mp hp).2.2 a j h⟩

@[simp] theorem mem_initial {n : ℕ} {p : Word V n} : p ∈ (initial G).pool n ↔
    Chain G p ∧ Function.Injective p := by classical simp [initial]

theorem initial_bound : (initial G).Bounded 1 1 := by
  intro j hj x y
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨-,hpx,hpy⟩ := ((initial G).mem_fiber).mp hp
  obtain ⟨-,hqx,hqy⟩ := ((initial G).mem_fiber).mp hq
  funext i
  by_cases h : i.val = 0
  · obtain rfl : i = 0 := Fin.ext h
    exact hpx.trans hqx.symm
  · obtain rfl : i = Fin.last j := Fin.ext (by have := i.isLt; change i.val = j; omega)
    exact hpy.trans hqy.symm

omit [Fintype V] in
private theorem chain_snoc {n : ℕ} (p : Word V n) (x : V) (hp : Chain G p)
    (hx : G.Adj (atPos p n le_rfl) x) : Chain G (Fin.snoc p x : Word V (n+1)) := by
  have prev (i) (hi : i ≤ n) : atPos (Fin.snoc p x : Word V (n+1)) i (by omega) = atPos p i hi :=
    @Fin.snoc_castSucc (n+1) (fun _ ↦ V) x p ⟨i,by omega⟩
  intro i hi
  by_cases h : i < n
  · simpa only [prev i h.le, prev (i+1) h] using hp i h
  · have hi' : i = n := by omega
    subst i
    rw [prev n le_rfl]
    change G.Adj _ ((Fin.snoc p x : Word V (n+1)) (Fin.last (n+1)))
    rwa [Fin.snoc_last]

theorem simple_lower [DecidableRel G.Adj] (n d : ℕ) (hd : ∀ x, d ≤ G.degree x) :
    Fintype.card V * (d-n)^n ≤ ((initial G).pool n).card := by
  classical
  let B := initial G
  have aux (i : ℕ) (hi : i ≤ n) : Fintype.card V * (d-n)^i ≤ (B.pool i).card := by
    induction i with
    | zero =>
      rw [pow_zero, Nat.mul_one, ← card_univ]
      apply card_le_card_of_injOn (fun x ↦ (fun _ ↦ x : Word V 0))
      · intro x _
        exact (mem_initial G).mpr ⟨fun i hi ↦ (by omega),fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
      · intro x _ y _ h; exact congrFun h 0
    | succ i ih =>
      let pre (q : Word V (i+1)) := piece q 0 i (by omega)
      have hpre (q) (hq : q ∈ B.pool (i+1)) : pre q ∈ B.pool i := B.sub hq 0 i (by omega)
      have hnum (p) (hp : p ∈ B.pool i) : d-n ≤ ((B.pool (i+1)).filter fun q ↦ pre q = p).card := by
        let N := G.neighborFinset (atPos p i le_rfl)
        let used := univ.image p
        have hused : used.card ≤ i+1 := card_image_le.trans (by simp)
        have hN : d ≤ N.card := (hd _).trans (G.card_neighborFinset_eq_degree _).ge
        have hfresh : d-n ≤ (N \ used).card := by have := card_le_card_sdiff_add_card (s := N) (t := used); omega
        apply hfresh.trans
        apply card_le_card_of_injOn (fun x ↦ (Fin.snoc p x : Word V (i+1))) _ (@Fin.snoc_right_injective (i+1) (fun _ ↦ V) p).injOn
        intro x hx
        obtain ⟨hxN,hxu⟩ := mem_sdiff.mp hx
        have hv := B.valid hp
        apply mem_filter.mpr
        constructor
        · exact (mem_initial G).mpr ⟨chain_snoc G p x hv.1 ((G.mem_neighborFinset _ _).mp hxN),
            Fin.snoc_injective_iff.mpr ⟨hv.2,fun ⟨a,ha⟩ ↦ hxu (ha ▸ mem_image_of_mem p (mem_univ a))⟩⟩
        · funext a
          simp only [pre,piece,atPos,Nat.zero_add]
          rw [show (⟨a.val,by have := a.isLt; omega⟩ : Fin (i+1+1)) = a.castSucc from Fin.ext rfl]
          exact @Fin.snoc_castSucc (i+1) (fun _ ↦ V) x p a
      calc
        Fintype.card V*(d-n)^(i+1) = (d-n)*(Fintype.card V*(d-n)^i) := by rw [pow_succ]; ring
        _ ≤ (d-n)*(B.pool i).card := Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ _ := mul_card_image_le_card_of_maps_to hpre _ hnum
  exact aux n le_rfl

theorem initial_many [DecidableRel G.Adj] (n d : ℕ) (hn : 2*n ≤ d) (hd : ∀ x, d ≤ G.degree x) :
    Fintype.card V*d^n ≤ 2^n*((initial G).pool n).card := by
  calc
    _ ≤ Fintype.card V*(2*(d-n))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) n)
    _ = 2^n*(Fintype.card V*(d-n)^n) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (simple_lower G n d hd)

end E571.TidyProof
