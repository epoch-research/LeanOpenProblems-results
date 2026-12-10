import Submission.ScalarPacketRectangle
import Submission.ScalarPacketRanks
import Submission.ScalarKST
set_option autoImplicit false
noncomputable section
namespace Erdos104.ScalarPacketPower
open Finset Function ScalarPacketRanks
attribute [local instance low] Classical.propDecidable
variable {M : Type*} {E T : Finset M} {a b c : M → ℝ}
  {n K k t L J : ℕ} {rev : Bool} {P : ℂ → ℂ → ℂ → Prop}
private theorem marked_fiber {I : Type*} {u v : M → ℝ} (cap : PairCap T u v 2)
    (m : I → M) (hi : Injective m) (hm : ∀ i, m i ∈ T)
    (r : I → ℝ) (hr : ∀ i, u (m i) = r i) (y : ℝ) (hy : ∀ i, v (m i) = y) (x : ℂ) :
    Nat.card {i : I // (r i : ℂ) = x} ≤ 2 := by
  let S := T.filter fun e => u e = x.re ∧ v e = y
  let f (i : {i : I // (r i : ℂ) = x}) : S :=
    ⟨m i.val, mem_filter.mpr ⟨hm _, (hr _).trans (congrArg Complex.re i.property), hy _⟩⟩
  have hf : Injective f := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective f hf).trans (by simpa only [S, Nat.card_eq_fintype_card,
    Fintype.card_coe] using (cap x.re y))
theorem of_complete {h : Rows E T a b c n rev} {hL : 0 < L} (F : Family h L k hL)
    (ht : 0 < t) (row col : Fin t ↪ ℕ) (he : ∀ i j, (row i,col j) ∈ F.edges)
    (hab : PairCap T a b 2) (hac : PairCap T a c 2)
    (hP : ∀ e ∈ T, P (a e) (b e) (c e)) :
    ∃ R : Rectangle t k P, Nonempty (Realization T a b c R) := by
  let o : Fin t := ⟨0,ht⟩
  choose anc hedge hs using fun i j => F.realize_edge (he i j)
  let m (i j : Fin t) := F.slot (anc i j)
  let r (i j : Fin t) := a (anc i j).val
  let B (i : Fin t) := F.bDict (row i)
  let C' (j : Fin t) := F.cDict (col j)
  have hm (i j s) : m i j s ∈ T := (hs i j s).1
  have hr (i j s) : a (m i j s) = r i j := (hs i j s).2.1
  have hB (i j s) : b (m i j s) = B i s := (hs i j s).2.2.1
  have hC (i j s) : c (m i j s) = C' j s := (hs i j s).2.2.2
  have sepB (i i' s s') (eq : B i s = B i' s') : i = i' := by
    have hh := (F.separate (anc i o) (anc i' o) s s').1
      ((hB i o s).trans (eq.trans (hB i' o s').symm))
    rw [hedge i o, hedge i' o] at hh
    exact row.injective hh
  have sepC (j j' s s') (eq : C' j s = C' j' s') : j = j' := by
    have hh := (F.separate (anc o j) (anc o j') s s').2
      ((hC o j s).trans (eq.trans (hC o j' s').symm))
    rw [hedge o j, hedge o j'] at hh
    exact col.injective hh
  have pinCol (j : Fin t) : Injective fun i => m i j 0 := fun i i' e =>
    sepB i i' 0 0 ((hB i j 0).symm.trans ((congrArg b e).trans (hB i' j 0)))
  have pinRow (i : Fin t) : Injective fun j => m i j 0 := fun j j' e =>
    sepC j j' 0 0 ((hC i j 0).symm.trans ((congrArg c e).trans (hC i j' 0)))
  let R : Rectangle t k P := {
    b := fun i s => (B i s : ℂ)
    c := fun j s => (C' j s : ℂ)
    r := fun i j => (r i j : ℂ)
    b_packet := fun i => Complex.ofReal_injective.comp (F.dict_injective (he i o)).1
    c_packet := fun j => Complex.ofReal_injective.comp (F.dict_injective (he o j)).2
    b_separate := fun i i' s s' eq => sepB i i' s s' (Complex.ofReal_injective eq)
    c_separate := fun j j' s s' eq => sepC j j' s s' (Complex.ofReal_injective eq)
    r_col := fun j => marked_fiber hac _ (pinCol j) (fun i => hm i j 0) _
      (fun i => hr i j 0) _ (fun i => hC i j 0)
    r_row := fun i => marked_fiber hab _ (pinRow i) (fun j => hm i j 0) _
      (fun j => hr i j 0) _ (fun j => hB i j 0)
    onRel := fun i j s => by rw [← hr i j s, ← hB i j s, ← hC i j s]; exact hP _ (hm i j s) }
  exact ⟨R, ⟨⟨m, hm, fun i j => F.slot_injective (anc i j),
    fun i j s => congrArg Complex.ofReal (hr i j s), fun i j s => congrArg Complex.ofReal (hB i j s),
    fun i j s => congrArg Complex.ofReal (hC i j s)⟩⟩⟩
theorem rectangle_of_rows (h : Rows E T a b c n rev) (ht : 0 < t) (hJ : 0 < J) (hL : 0 < L)
    (hab : PairCap T a b 2) (hac : PairCap T a c 2) (hbc : PairCap T b c 2)
    (hP : ∀ e ∈ T, P (a e) (b e) (c e)) (hd : n^2 ≤ J*T.card)
    (hscale : 8*J*k ≤ L) (hbig : 4*J*k ≤ n)
    (hn : (4*(4*J*L^(2*(k+1)))*(t+1))^(t+2) ≤ n) :
    ∃ R : Rectangle t k P, Nonempty (Realization T a b c R) := by
  obtain ⟨F⟩ := h.extract L k hL
  let g := 4*J*L^(2*(k+1))
  have hpos : 0 < g := by dsimp [g]; positivity
  have hd' : n^2 ≤ g*F.edges.card := (F.dense_edges hd hscale hbig hbc).trans_eq (by dsimp [g]; ring)
  obtain ⟨S,_,V,_,hS,hV,hSV⟩ := ScalarKST.rectangle _ _ F.edges hpos ht (card_range n).le
    (card_range n).le F.edges_subset hd' hn
  let re := (Finset.equivFinOfCardEq hS).symm
  let ce := (Finset.equivFinOfCardEq hV).symm
  let row := re.toEmbedding.trans (Embedding.subtype _)
  let col := ce.toEmbedding.trans (Embedding.subtype _)
  exact of_complete F ht row col (fun i j => hSV (mem_product.mpr ⟨(re i).property,(ce j).property⟩))
    hab hac hP
def width (k K : ℕ) := 16*(k+1)*(K+1)
def B (k t : ℕ) := (32*(t+1)*(16*(k+1))^(2*(k+1)))^(t+2)
def p (k t : ℕ) := (2*(k+1)+1)*(t+2)
theorem threshold_eq (k t K : ℕ) :
    (4*(4*(2*(K+1))*(width k K)^(2*(k+1)))*(t+1))^(t+2) = B k t * (K+1)^p k t := by
  let e := 2*(k+1)
  have hh : 4*(4*(2*(K+1))*(width k K)^e)*(t+1) =
      (32*(t+1)*(16*(k+1))^e)*(K+1)^(e+1) := by
    rw [width, mul_pow, pow_succ (K+1) e]; ring
  rw [hh, mul_pow, ← pow_mul]
  rfl
theorem rectangle (ht : 0 < t) (hsub : T ⊆ E)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (ho : RowOrder T a b c rev) (hab : PairCap T a b 2) (hac : PairCap T a c 2)
    (hbc : PairCap T b c 2) (hP : ∀ e ∈ T, P (a e) (b e) (c e)) (hd : n^2 ≤ K*T.card)
    (hn : B k t * (K+1)^p k t ≤ n) :
    ∃ R : Rectangle t k P, Nonempty (Realization T a b c R) := by
  obtain ⟨U,hU,hi,hcard⟩ := faithful_subset T a b 2 hab
  have h : Rows E U a b c n rev := ⟨hU.trans hsub,ha,hb,hc,hi,ho.mono hU⟩
  let J := 2*(K+1)
  let L := width k K
  let g := 4*J*L^(2*(k+1))
  have hJ : 0 < J := by dsimp [J]; positivity
  have hL : 0 < L := by dsimp [L,width]; positivity
  have hd' : n^2 ≤ J*U.card := calc
    _ ≤ K*T.card := hd
    _ ≤ (K+1)*(2*U.card) := Nat.mul_le_mul (Nat.le_succ _) hcard
    _ = J*U.card := by dsimp [J]; ring
  have scale : 8*J*k ≤ L := calc
    _ ≤ 8*J*(k+1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
    _ = L := by dsimp [J,L,width]; ring
  have large : (4*g*(t+1))^(t+2) ≤ n := (threshold_eq k t K).le.trans hn
  have big : 4*J*k ≤ n := calc
    _ ≤ 8*J*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8))
    _ ≤ L := scale
    _ ≤ L^(2*(k+1)) := Nat.le_pow (by omega)
    _ ≤ g := Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*J)
    _ ≤ 4*g := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 4*g*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (4*g*(t+1))^(t+2) := Nat.le_pow (by omega)
    _ ≤ n := large
  obtain ⟨R,⟨W⟩⟩ := rectangle_of_rows h ht hJ hL (hab.mono hU) (hac.mono hU) (hbc.mono hU)
    (fun e he => hP e (hU he)) hd' scale big large
  exact ⟨R,⟨W.mono hU⟩⟩
theorem power_bound (ht : 0 < t) (exclude : ¬ Nonempty (Rectangle t k P)) (hsub : T ⊆ E)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (ho : RowOrder T a b c rev) (hab : PairCap T a b 2) (hac : PairCap T a c 2)
    (hbc : PairCap T b c 2) (hP : ∀ e ∈ T, P (a e) (b e) (c e)) (hd : n^2 ≤ K*T.card) :
    n ≤ B k t * (K+1)^p k t := by
  apply le_of_lt; apply lt_of_not_ge; intro hn
  obtain ⟨R,_⟩ := rectangle ht hsub ha hb hc ho hab hac hbc hP hd hn
  exact exclude ⟨R⟩
universe u
end Erdos104.ScalarPacketPower
