import Submission.Trident.TrimCount
import Submission.Trident.PlaceA

/-!
# A high-weight reserve with only a *local* degree bound

A vertex in the eligible master neighborhood has degree at most `4*d`, where `d` is the
master degree. Other vertices can have arbitrarily large degrees. Retaining just the edges
touching the pool preserves common-neighbor lists between pool vertices, and makes the
local degree bound global in a subgraph of the original ordinary host.
-/

namespace Trident.Trim
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {r b p : ℕ}

/-- Keep edges with at least one endpoint in `S` (the complement becomes independent). -/
def touching (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem touching_le (G : SimpleGraph V) (S : Finset V) : touching G S ≤ G := fun _ _ h => h.1

theorem w_touching (G : SimpleGraph V) (S : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    w (touching G S) x y = w G x y := by
  unfold w
  congr 1
  ext; simp [touching,hx,hy]

open Classical in
theorem degree_touching_le (G : SimpleGraph V) (S : Finset V) (D : ℕ) (hs : S.card ≤ D)
    (hd : ∀ v ∈ S, G.degree v ≤ D) (v : V) : (touching G S).degree v ≤ D := by
  classical
  by_cases h : v ∈ S
  · exact ((touching G S).degree_le_of_le (touching_le G S)).trans (hd v h)
  · apply le_trans _ hs
    apply card_le_card (s := (touching G S).neighborFinset v)
    intro u hu
    exact ((((touching G S).mem_neighborFinset _ _).mp hu).2).resolve_left h

/-- A fixed codegree threshold depending only on the pattern. No cappedness needed. -/
def momentWeight (T : Fan r b p) : ℕ :=
  let f := Reserve.reserveFactor r 4
  let m := Fintype.card T.Vertex
  128*r + 16*f*m + 16*f + 2*m + 4

open Classical in
/-- In a free host the locally degree-controlled part of a master neighborhood cannot
have more than `d²/4` ordered pairs of weight at least `momentWeight T`. -/
theorem master_local_bound (T : Fan r b p) (G : SimpleGraph V) (hg : T.graph.Free G)
    (S : Finset V) (d : ℕ) (hs : S.card ≤ d) (hd : ∀ v ∈ S, G.degree v ≤ 4*d) :
    4 * (Reserve.relPairs (fun x y => momentWeight T ≤ w G x y) S S).card ≤ d^2 := by
  classical
  let B := momentWeight T
  let F := Reserve.reserveFactor r 4
  let m := Fintype.card T.Vertex
  have hBdef : B = 128*r + 16*F*m + 16*F + 2*m + 4 := rfl
  let R := fun x y => B ≤ w G x y
  let pairs := Reserve.relPairs R S S
  change 4*pairs.card ≤ d^2
  by_contra! h
  have hpc : pairs.card ≤ S.card^2 := by
    have hsub : pairs ⊆ S ×ˢ S := by
      intro a ha; simp only [pairs, Reserve.relPairs, mem_filter] at ha; exact ha.1
    simpa [pow_two] using card_le_card hsub
  have hdsmall : d ≤ 2*S.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      d^2 ≤ 4*pairs.card := h.le
      _ ≤ 4*S.card^2 := Nat.mul_le_mul_left _ hpc
      _ = (2*S.card)^2 := by ring
  obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (show 0 < pairs.card by omega)
  obtain ⟨⟨hxS,_⟩,hw⟩ : (x ∈ S ∧ y ∈ S) ∧ R x y := by
    simpa only [pairs, Reserve.relPairs, mem_filter, mem_product] using hxy
  have hBd : B ≤ 4*d := (hw.trans (w_le_degree G x y)).trans (hd x hxS)
  have hBs : B ≤ 8*S.card := by omega
  have hsdense : S.card^2 ≤ 4*pairs.card := (Nat.pow_le_pow_left hs 2).trans h.le
  obtain ⟨red,U,hrS,hUS,hscale,_,hweight⟩ := Reserve.common_reserve R Eq S r 4 1
    (fun _ => rfl) (fun e => e.symm) (by omega) hsdense
    (fun v hv => by simp [filter_eq,hv]) (by omega)
  change S.card ≤ F*U.card at hscale
  have hBu : B ≤ 8*(F*U.card) := hBs.trans (Nat.mul_le_mul_left 8 hscale)
  have hU : 2*m < U.card := by
    by_contra! hh
    have := hBu.trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left F hh))
    nlinarith only [this, hBdef]
  have hdU : 4*d ≤ 8*F*U.card := by rw [mul_assoc]; omega
  have hslack : 4*d < (B-m)*(U.card-m) := calc
    _ ≤ 8*F*(2*(U.card-m)) := hdU.trans (Nat.mul_le_mul_left _ (by omega))
    _ = (16*F)*(U.card-m) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  apply hg
  apply IsContained.mono_right _ (touching_le G S)
  apply (Place.placeA_copy T (touching G S) red U B (4*d)
    (degree_touching_le G S _ (by omega) hd) _ (by change 2*m+3 ≤ B; omega)
    (by change m < U.card; omega) hslack).contains
  intro i u hu
  rw [w_touching _ _ (hrS i) (hUS hu)]
  exact hweight i u hu

end Trident.Trim
