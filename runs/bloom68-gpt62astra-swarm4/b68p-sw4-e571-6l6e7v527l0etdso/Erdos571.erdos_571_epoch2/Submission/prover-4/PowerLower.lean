import Submission.Host

open SimpleGraph MvPolynomial
open Fintype (card)

namespace Erdos571.Lower
noncomputable section

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B]

/-- A graph on two copies of `𝔽_q^b`, with `q^(2b-a)` edges, avoiding a
large clean power of any prescribed rooted `b`-edge graph with `a` nonroots. -/
theorem Pattern.scale_lower [Nonempty A] (D : Pattern R A B) (hab : card A ≤ card B) :
    ∃ (p : ℕ), p.Prime ∧ ∃ t₀ n₀ : ℕ, ∀ t ≥ t₀, ∀ k : ℕ, 0 < k → n₀ < p^k →
      (p^k)^(2*card B - card A) ≤ extremalNumber (2 * (p^k)^card B) (D.power t) := by
  classical
  let b := card B
  let a := card A
  let H := Fin (b-a)
  let s := b * card R + 2
  let e := s * b
  let X := Pattern.V R A (Fin s)
  have hb : card (Coord A H) = b := by simp [Coord,H,b,a,Nat.add_sub_of_le hab]
  have hi : card (Input A H) = 2*b-a := by simp only [Input,Fintype.card_sum,hb,H,Fintype.card_fin]; dsimp [b,a]; omega
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (e*e+1)
  letI : Fact p.Prime := ⟨hprime⟩
  let F := ZMod p
  have hF : e * e < card F := by simp only [F,ZMod.card]; omega
  have hd : card (X × Coord A H) + 1 < card (Fin s) + card A * e := by
    simp only [X,Pattern.V,Fintype.card_prod,Fintype.card_sum,hb,Fintype.card_fin,e]
    dsimp [s]; ring_nf; omega
  obtain ⟨P,hP,hrel⟩ := host_relation hF hd
  obtain ⟨n,d,h⟩ := specialize_distinct P hP
  refine ⟨p,hprime,2*d^b+1,n,?_⟩
  intro t ht k hk hn
  let K := GaloisField p k
  letI : Fintype K := Fintype.ofFinite _
  have hK : card K = p^k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk.ne'
  obtain ⟨c,hc⟩ := h K (hK.symm ▸ hn)
  have hfree : (D.power t).Free (host c) := by
    rintro ⟨φ⟩
    let a₀ : A := Classical.arbitrary A
    let v : Fin t ↪ Point A H K :=
      ⟨fun i ↦ φ (.inr (i,a₀)), fun _ _ hij ↦ congrArg Prod.fst (Sum.inr.inj (φ.injective hij))⟩
    obtain ⟨j,hj⟩ := wide_coordinate v d (show 2*d^(card (Coord A H)) < card (Fin t) by simpa [hb] using ht)
    obtain ⟨x,hx,hxP⟩ := hc _ hj
    have hsel (i : Fin s) : ∃ v' : Fin t, (v v').2 j = x i := by simpa using hx i
    choose sel hsel using hsel
    let f : Fin s ↪ Fin t := ⟨sel, fun i i' hh ↦ x.injective ((hsel i).symm.trans (hh ▸ hsel i'))⟩
    let Vmap : X ↪ Point A H K := (Pattern.vertexMap f).trans φ.toEmbedding
    let ix : Fin e ≃ Fin s × B := Fintype.equivOfCardEq (by simp [e,b])
    let l (k : Fin e) : X := Pattern.petal (ix k).1 (D.left (ix k).2)
    let r (k : Fin e) : X := Pattern.petal (ix k).1 (D.right (ix k).2)
    have distinct : Function.Injective (fun i ↦ s(l i,r i)) := D.petalsEdge_inj.comp ix.injective
    have hedges (i : Fin e) : (host c).Adj (Vmap (l i)) (Vmap (r i)) := by
      apply φ.toHom.map_rel'
      simpa [l,r] using D.power_adj t (f (ix i).1) (ix i).2
    let read (i : Fin s) : X × Coord A H := (.inr (i,a₀), j)
    have hr (i : Fin s) : (Vmap (read i).1).2 (read i).2 = x i := hsel i
    exact hxP (by simpa only [hr] using hrel K c Vmap l r distinct hedges read)
  have he := host_extremal_le c hfree
  simpa [Nat.card_eq_fintype_card,hi,hK,Point,Fintype.card_fun,hb,b,a] using he

end
end Erdos571.Lower
