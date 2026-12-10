import Submission.UpperProjection
import Submission.UpperPurge
import Submission.UpperThreshold

/-! # The two-apex upper operation on an almost-regular host

The host needs no coloring: position separation is imposed only on a path subfamily,
and `Upper` is used on its bipartite projection, of size at most `2*K*d`.
-/
namespace E571
open Finset StringPath

open scoped Classical in
/-- Every sufficiently dense almost-regular host contains an injective two-apex
model with `l` new interior vertices per old edge. -/
theorem almost_model (S : Shape) (l : ℕ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1)
    (hU : Upper S e) (K : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∃ d0 : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      0 < Fintype.card V → d0 ≤ d → C * (Fintype.card V : ℝ) ^ (1/((l : ℝ)+2-e)) ≤ d →
      (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → Model S l G := by
  obtain ⟨H,hH,upper⟩ := hU
  obtain ⟨T,g,d₁,hT,hg,packed⟩ := many_packed S l K hK l le_rfl
  let A := T * (l+4)^(l+4) * (g*g+g)^(l+1)
  obtain ⟨C,hC,threshold⟩ := path_threshold l e he0 he1 K A hK H hH
  refine ⟨C,hC,max d₁ 1, ?_⟩
  intro V _ G d hn hd hCd hdeg
  have hdpos : 0 < d := by omega
  by_contra hm
  obtain ⟨P,hcount,hp,hpack⟩ := packed G d hn (by omega) hdeg hm
  obtain ⟨c,hseparated⟩ := PathSelect.separate P (fun p h => (hp p h).2)
  let Q := P.filter (fun p => ∀ i, c (p i) = i)
  have hQ : P.card ≤ (l+4)^(l+4)*Q.card := by
    simp only [Fintype.card_fin] at hseparated
    apply hseparated.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card
    intro p h; simpa only [Q, mem_filter] using h
  have hne : Q.Nonempty := by
    by_contra! hem; rw [hem,card_empty,Nat.mul_zero] at hQ
    have := Nat.mul_pos hn (pow_pos hdpos (l+3)); simp [Nat.eq_zero_of_le_zero hQ] at hcount; omega
  obtain ⟨U,hsize,hmodel,hedge⟩ := Light.light_projection l (K*d) g (fun v => (hdeg v).2) Q hne
    (fun p h => (hp p (mem_filter.1 h).1).1) (packed_mono (filter_subset ..) hpack) c (fun p h => (mem_filter.1 h).2)
  let n := Fintype.card V
  have hnumber : d^(l+3) ≤ n*A*U.graph.edgeFinset.card := Nat.le_of_mul_le_mul_left (c := n) (calc
    n*d^(l+3) ≤ T * P.card := hcount
    _ ≤ T * ((l+4)^(l+4) * Q.card) := Nat.mul_le_mul_left _ hQ
    _ ≤ T * ((l+4)^(l+4) * (n^2 * (g*g+g)^(l+1) * U.graph.edgeFinset.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hedge)
    _ = n * (n*A*U.graph.edgeFinset.card) := by dsimp [A]; ring) hn
  have hlarge := threshold n d U.graph.edgeFinset.card hn hdpos hCd hnumber
  have hsize' : (Fintype.card U.V : ℝ) ≤ (2*K*d : ℕ) := by exact_mod_cast (hsize.trans_eq (Nat.mul_assoc ..).symm)
  have hgt := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize' (by linarith : 0 ≤ 1+e)) hH.le).trans_lt hlarge
  exact hm (model_of_fits_shape S U l (upper U.graph U.side U.proper hgt) hmodel)

end E571
