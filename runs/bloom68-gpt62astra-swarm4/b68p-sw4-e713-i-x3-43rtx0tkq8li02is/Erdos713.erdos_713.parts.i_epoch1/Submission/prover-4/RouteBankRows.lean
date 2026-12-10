import Submission.RouteBankBasic

/-! Double counting and repeated selection of common rows. -/
namespace Erdos713.Routing.BankProof
open Finset
set_option backward.isDefEq.respectTransparency false

/-- If the sum is large, linearly many entries carry a fixed fraction of the scale `T`. -/
private lemma popular {V : Type*} (X : Finset V) (f : V → ℕ) {d A E T : ℕ}
    (hA : 0 < A) (hT : 0 < T) (hX : X.card ≤ A*d) (hf : ∀ v ∈ X, f v ≤ T)
    (hs : d*T ≤ E * ∑ v ∈ X, f v) :
    ∃ Y ⊆ X, d ≤ (2*E)*Y.card ∧ ∀ v ∈ Y, T ≤ (2*A*E)*f v := by
  let g := 2*A*E
  let ok := fun v ↦ T ≤ g*f v
  let Y := X.filter ok
  refine ⟨Y, filter_subset .., ?_, fun v hv ↦ (mem_filter.mp hv).2⟩
  have h1 : g * ∑ v ∈ X, f v ≤ X.card*T + Y.card*(g*T) := calc
    _ = ∑ v ∈ X, g * f v := mul_sum ..
    _ ≤ ∑ v ∈ X, (T + if ok v then g*T else 0) := by
      apply sum_le_sum
      intro v hv
      by_cases h : ok v
      · rw [if_pos h]; exact (Nat.mul_le_mul_left _ (hf v hv)).trans (Nat.le_add_left ..)
      · rw [if_neg h, Nat.add_zero]; exact le_of_not_ge h
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [Y]
  have h2 : (A*(2*d))*T ≤ (A*(d + (2*E)*Y.card))*T := calc
    _ = (2*A)*(d*T) := by ring
    _ ≤ (2*A)*(E * ∑ v ∈ X, f v) := Nat.mul_le_mul_left _ hs
    _ = g * ∑ v ∈ X, f v := by dsimp [g]; ac_rfl
    _ ≤ _ := h1
    _ ≤ (A*d)*T + Y.card*(g*T) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) _
    _ = _ := by dsimp [g]; ring
  have := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right h2 hT) hA
  omega

/-- Denominators for the number of high-degree columns, their degrees, and the
fraction of a column pool retained in one extension. -/
def startDen (A B : ℕ) := 2*(A*B)
def degDen (A B : ℕ) := 2*A*(A*B)
def stepDen (A R : ℕ) := 2*A*(2*R)

namespace Env
variable {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ} (D : Env W m)

structure Bounds (A q d : ℕ) : Prop where
  Apos : 0 < A
  qpos : 0 < q
  large : q ≤ d
  size : D.N.card ≤ A*d
  cap : ∀ z ∉ D.T, q * (D.N ∩ Nbh D.H z).card ≤ d

noncomputable def degree (b : W) := (D.N.filter (fun a ↦ D.Rel a b)).card

lemma count_columns : D.Q.card = ∑ b ∈ D.N, D.degree b := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := D.N) (s := D.Q)
    (fun ⟨a,b⟩ h ↦ (D.rel_iff.mp h).1.2)]
  apply sum_congr rfl
  intro b _
  refine card_bij' (fun e _ ↦ e.1) (fun a _ ↦ (a,b)) ?_ ?_ ?_ ?_
  · rintro ⟨a,c⟩ he
    have hrel : D.Rel a c := (mem_filter.mp he).1
    have hcb : c = b := (mem_filter.mp he).2
    subst c
    exact mem_filter.mpr ⟨(D.rel_iff.mp hrel).1.1,hrel⟩
  · intro a ha; exact mem_filter.mpr ⟨(mem_filter.mp ha).2,rfl⟩
  · rintro ⟨a,c⟩ he; exact Prod.ext rfl (mem_filter.mp he).2.symm
  · intros; rfl

/-- Every surviving column has high overall degree and is clean on the current row set. -/
structure Pool (d R : ℕ) (S Y : Finset W) : Prop where
  live : Y.Nonempty
  rows : S ⊆ D.N
  cols : Y ⊆ D.N
  high : ∀ b ∈ Y, d ≤ R*D.degree b
  clean : ∀ b ∈ Y, D.Column S b

lemma initial_pool {A B q d : ℕ} (h : D.Bounds A q d) (he : d^2 ≤ B * D.Q.card) :
    ∃ Y, d ≤ startDen A B * Y.card ∧ D.Pool d (degDen A B) ∅ Y := by
  have hd := h.qpos.trans_le h.large
  have hs : d * (A*d) ≤ (A*B) * ∑ b ∈ D.N, D.degree b := calc
    _ = A*d^2 := by ring
    _ ≤ A*(B*D.Q.card) := Nat.mul_le_mul_left A he
    _ = _ := by rw [D.count_columns, mul_assoc]
  obtain ⟨Y,hYN,hY,hh⟩ := popular D.N D.degree h.Apos (Nat.mul_pos h.Apos hd) h.size
    (fun v _ ↦ (card_filter_le ..).trans h.size) hs
  refine ⟨Y,hY,⟨?_, empty_subset _,hYN,?_,fun b _ ↦ D.empty_column b⟩⟩
  · exact card_pos.mp (Nat.pos_of_mul_pos_left (hd.trans_le hY))
  · exact fun b hb ↦ (Nat.le_mul_of_pos_left d h.Apos).trans (hh b hb)

/-- Many choices of new row preserve a fixed positive fraction of the current pool. -/
lemma advance {A R d q : ℕ} {S Y : Finset W} (h : D.Bounds A q d) (st : D.Pool d R S Y)
    (hq : 2*(S.card*(m+1))*(2*R) ≤ q) :
    ∃ P ⊆ D.N, d ≤ (2*(2*R))*P.card ∧ ∀ a ∈ P, a ∉ S ∧
      ∃ U, Y.card ≤ stepDen A R * U.card ∧ D.Pool d R (insert a S) U := by
  let bad := fun b ↦ D.hazard (S.biUnion (fun v ↦ D.rowBlock v b))
  let r := fun a b ↦ D.Rel a b ∧ a ∉ bad b
  have hb (b : W) (hy : b ∈ Y) : d ≤ (2*R)*(D.N.bipartiteBelow r b).card := by
    have hf : D.N.bipartiteBelow r b = (D.N.filter (fun a ↦ D.Rel a b)) \ bad b := by
      ext; simp [bipartiteBelow,r,and_assoc]
    have hh : (2*R)*(bad b).card ≤ d := D.hazard_small h.qpos h.large h.cap _ _ <|
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Column.card_blocks D (st.clean b hy)))).trans hq
    have hD : D.degree b ≤ (D.N.bipartiteBelow r b).card + (bad b).card := by
      rw [hf]; exact card_le_card_sdiff_add_card
    have h' := (st.high b hy).trans (Nat.mul_le_mul_left R hD)
    nlinarith only [hh, h']
  have hs : d*Y.card ≤ (2*R)*∑ a ∈ D.N, (Y.bipartiteAbove r a).card := calc
    _ = ∑ _b ∈ Y, d := by simp [mul_comm]
    _ ≤ ∑ b ∈ Y, (2*R)*(D.N.bipartiteBelow r b).card := sum_le_sum hb
    _ = _ := by rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r]
  obtain ⟨P,hPN,hP,hh⟩ := popular D.N (fun a ↦ (Y.bipartiteAbove r a).card) h.Apos
    (card_pos.mpr st.live) h.size (fun a _ ↦ card_filter_le ..) hs
  refine ⟨P,hPN,hP,?_⟩
  intro a ha
  let U := Y.bipartiteAbove r a
  have hu : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr st.live).trans_le (hh a ha)))
  have hU {b : W} (hb : b ∈ U) : b ∈ Y ∧ a ∉ S ∧ D.Column (insert a S) b := by
    obtain ⟨hy, hab, hbad⟩ : b ∈ Y ∧ D.Rel a b ∧ a ∉ bad b := mem_filter.mp hb
    exact ⟨hy, Column.insert D (st.clean b hy) hab hbad⟩
  have ⟨b,hbU⟩ := hu
  exact ⟨(hU hbU).2.1,U,hh a ha,⟨hu,insert_subset (hPN ha) st.rows,
    fun _ hb ↦ st.cols (hU hb).1, fun b hb ↦ st.high b (hU hb).1,fun _ hb ↦ (hU hb).2.2⟩⟩

/-- Iterate at a pinned first row without changing the overall degree threshold. -/
lemma iterate {A R d q : ℕ} (h : D.Bounds A q d) (n : ℕ) {S Y : Finset W} (st : D.Pool d R S Y)
    (hq : 2*((S.card+n)*(m+1))*(2*R) ≤ q) :
    ∃ S' U, S ⊆ S' ∧ S'.card = S.card+n ∧ Y.card ≤ stepDen A R ^ n * U.card ∧ D.Pool d R S' U := by
  induction n generalizing S Y with
  | zero => exact ⟨S,Y,Subset.rfl,by simp,by simp,st⟩
  | succ n ih =>
    obtain ⟨P,-,hp,extP⟩ := D.advance h st (le_trans (by gcongr; omega) hq)
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((h.qpos.trans_le h.large).trans_le hp))
    obtain ⟨han,U,hu,st'⟩ := extP a ha
    have hins := card_insert_of_notMem han
    obtain ⟨S',U',hsub,hcard,hr,finalS⟩ := ih st' (by rwa [hins, Nat.add_right_comm, Nat.add_assoc])
    refine ⟨S',U',(subset_insert ..).trans hsub,by omega,?_,finalS⟩
    calc
      _ ≤ stepDen A R * U.card := hu
      _ ≤ stepDen A R * (stepDen A R ^ n * U'.card) := Nat.mul_le_mul_left _ hr
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Pin a popular first row, then select `n` more. Both the set of possible pins
and the final pool of clean columns are linear in `d`. -/
lemma many_pools {A B d q : ℕ} (h : D.Bounds A q d) (he : d^2 ≤ B * D.Q.card) (n : ℕ)
    (hq : 2*((1+n)*(m+1))*(2*degDen A B) ≤ q) :
    ∃ P ⊆ D.N, d ≤ (2*(2*degDen A B))*P.card ∧ ∀ p ∈ P, ∃ S U,
      p ∈ S ∧ S.card = 1+n ∧ d ≤ (startDen A B * stepDen A (degDen A B) ^ (n+1)) * U.card ∧
      D.Pool d (degDen A B) S U := by
  obtain ⟨Y,hY,st⟩ := D.initial_pool h he
  obtain ⟨P,hPN,hP,first⟩ := D.advance h st (by simp)
  refine ⟨P,hPN,hP,?_⟩
  intro p hp
  obtain ⟨-,Y₁,h₁,st₁⟩ := first p hp
  obtain ⟨S,U,hsub,hcard,hU,stU⟩ := D.iterate h n st₁ (by simpa using hq)
  refine ⟨S,U,hsub (mem_insert_self ..),by simpa using hcard,?_,stU⟩
  calc
    d ≤ startDen A B * Y.card := hY
    _ ≤ startDen A B * (stepDen A (degDen A B) * Y₁.card) := Nat.mul_le_mul_left _ h₁
    _ ≤ startDen A B * (stepDen A (degDen A B) * (stepDen A (degDen A B)^n * U.card)) := by gcongr
    _ = _ := by rw [pow_succ]; ac_rfl

end Env
end Erdos713.Routing.BankProof
