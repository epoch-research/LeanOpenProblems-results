import Submission.TidyHeavy
import Submission.TidyWalk
import Submission.TidyDRC

/-! Averaging at the second vertex, then applying transposed DRC to rich endpoint
pairs. The set on the right consists of actual endpoints of admissible suffixes. -/

namespace E571.TidyProof
open Finset

/-- A positive proportion of failing admissible paths yields a common rich
reservoir. Crucially `Q` is quantified *before* `M`. -/
theorem many_failing (K E L j s : ℕ) (hK : 0 < K) (hE : 0 < E) (hL : 0 < L) (hj : 2 ≤ j) :
    ∃ Q D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (B : System G) (M d : ℕ), D₀ ≤ d → 0 < Fintype.card V → (∀ v, G.degree v ≤ K*d) →
      B.Bounded (j-1) L → Fintype.card V * d^j ≤ E*(failing B j (threshold M j L)).card →
      Reservoir G j s Q M d := by
  classical
  obtain ⟨Q,D,hDRC⟩ := unequal_drc K (K^(j-1)) (E*L) s (by positivity) (by positivity)
  refine ⟨Q,max D 1,?_⟩
  intro V _ G _ B M d hd hm hdeg hb hfail
  have hdpos : 0 < d := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hm
  let bad := failing B j (threshold M j L)
  let snd (p : Word V j) := atPos p 1 (by omega)
  let fst (p : Word V j) := atPos p 0 (by omega)
  let lst (p : Word V j) := atPos p j le_rfl
  obtain ⟨v,-,hv⟩ := max_fiber bad univ snd univ_nonempty (fun _ _ ↦ mem_univ _)
  let S := bad.filter fun p ↦ snd p = v
  have hS : d^j ≤ E*S.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hm
    calc
      _ ≤ _ := hfail
      _ ≤ E * (univ.card*S.card) := Nat.mul_le_mul_left E hv
      _ = _ := by rw [card_univ]; ring
  let U := G.neighborFinset v
  let W := (B.pool (j-1)).filter fun q ↦ atPos q 0 (by omega) = v
  let Y := W.image fun q ↦ atPos q (j-1) le_rfl
  let rel := Rich G j M
  have hY : Y.card ≤ K^(j-1)*d^(j-1) := by
    rw [← mul_pow]
    apply card_image_le.trans <| le_trans _ (from_bound G hdeg (j-1) v)
    apply card_le_card
    intro q hq
    obtain ⟨h,hv'⟩ := mem_filter.mp hq
    exact (mem_fromSet G).mpr ⟨(B.valid h).1,hv'⟩
  let tail (p : Word V j) := piece p 1 (j-1) (by omega)
  have htail (p) (hp : p ∈ S) : tail p ∈ W := by
    obtain ⟨hp₀,hv'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨B.sub (mem_filter.mp hp₀).1 1 (j-1) (by omega),hv'⟩
  have hlast (p : Word V j) : atPos (tail p) (j-1) le_rfl = lst p := by
    simp [tail,at_piece,lst,Nat.add_sub_of_le (by omega : 1 ≤ j)]
  have hsY (p) (hp : p ∈ S) : lst p ∈ Y :=
    mem_image.mpr ⟨tail p,htail p hp,hlast p⟩
  have hinc (y) (_ : y ∈ Y) : (S.filter fun p ↦ lst p = y).card ≤ L*(U.filter fun x ↦ rel x y).card := by
    let S' := S.filter fun p ↦ lst p = y
    apply card_le_mul_card_image_of_maps_to (f := fst)
    · intro p hp
      obtain ⟨hpS,hy⟩ := mem_filter.mp hp
      obtain ⟨hpbad,hv'⟩ := mem_filter.mp hpS
      have hc := (B.valid (mem_filter.mp hpbad).1).1 0 (by omega : 0 < j)
      have hr := heavy_rich B (by omega : 0 < j) hb hpbad
      exact mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr (hv' ▸ hc.symm),hy ▸ hr⟩
    · intro x _
      apply le_trans _ (hb (j-1) le_rfl v y)
      apply card_le_card_of_injOn tail
      · intro p hp
        obtain ⟨hp',-⟩ := mem_filter.mp hp
        obtain ⟨hpS,hy⟩ := mem_filter.mp hp'
        obtain ⟨hw,hwv⟩ := mem_filter.mp (htail p hpS)
        exact (B.mem_fiber).mpr ⟨hw,hwv,(hlast p).trans hy⟩
      · intro p hp q hq he
        funext i
        by_cases h : i.val = 0
        · obtain rfl : i = 0 := Fin.ext h
          exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        · exact eq_at_of_piece (a := 1) (j := j-1) (by omega) he i (by omega) (by have := i.isLt; omega)
  have hsum : S.card ≤ L* ∑ y ∈ Y, (U.filter fun x ↦ rel x y).card := by
    rw [card_eq_sum_card_fiberwise hsY, mul_sum]
    exact sum_le_sum hinc
  have he : d*d^(j-1) ≤ (E*L)* ∑ y ∈ Y, (U.filter fun x ↦ rel x y).card := calc
    _ = d^j := by rw [← pow_succ', show j-1+1 = j by omega]
    _ ≤ _ := hS
    _ ≤ _ := Nat.mul_le_mul_left E hsum
    _ = _ := by ring
  obtain ⟨R,Z,hRU,hR,-,hc,hr⟩ := hDRC U Y rel d (d^(j-1)) (by omega) (by positivity)
    ((G.card_neighborFinset_eq_degree v).le.trans (hdeg v)) hY he
  refine ⟨v,R,Z,hR.ge,hc,disjoint_left.mpr (fun {x} hx hy ↦ (hr x hx x hy).1 rfl),
    fun x hx ↦ (G.mem_neighborFinset v x).mp (hRU hx),hr⟩

end E571.TidyProof
