import Submission.QuadCarrier25
import Submission.PacketPeel17

/-! The output of the protected triple peeling theorem, on its own active
slot types. True coordinates are needed only in the parent family. -/

open scoped Classical EuclideanGeometry
open EuclideanGeometry Finset Function
namespace Erdos101.FinitePictures25
open WebPeel17
universe u v w

theorem Sparse.no_exact (h : Sparse) (κ : ℝ) (hκ : 0 < κ) : ∃N:ℕ,
    ∀ {R : Type u} {E : R → Type v} {P : (r:R) → Fin 4 → Type w}
      [∀r,Fintype (E r)] [∀r i,Fintype (P r i)] (D : Roots E P),
      Apart D → (∀ r p,D.fixed r ⟨(3:Fin 4),p⟩) → (∀ r p,D.target r ⟨(3:Fin 4),p⟩=0) →
      ∀(q : (r:R) → (i:Fin 4) → P r i → ℝ²) (S : R → Set ℝ²),
        (∀r,NonCollinearFor 5 (S r)) → (∀r i,Injective (q r i)) →
        (∀r e i,q r i (D.pt r i e)∈S r) → (∀r e,Injective (fun i => q r i (D.pt r i e))) →
        (∀r e,Collinear ℝ (Set.range fun i => q r i (D.pt r i e))) →
        ∀x:Node E, N≤x.marks.card → (∀i,κ*((labels D x i).card:ℝ)^2≤x.marks.card) →
          Exact D x → False := by
  classical
  obtain ⟨N,hN⟩ := h.no_quartet κ hκ
  refine ⟨N,?_⟩
  intro R E P _ _ D apart hfix hzero q S cap hq hm hd hl x hsize hcard X
  let r := x.root
  let v := atSlot D x
  let Q (i : Fin 4) (p:labels D x i) := q r i p
  let m (i : Fin 4) (p:labels D x i) := X.slope ⟨i,p⟩
  let b (i : Fin 4) (p:labels D x i) := X.offset ⟨i,p⟩
  have pair (i j : Fin 4) (hij:i≠j) : Injective fun e:x.marks => (v i e,v j e) := by
    intro e e' he
    apply Subtype.ext
    apply D.pair r i j hij
    exact congrArg (fun p : labels D x i × labels D x j => (p.1.val,p.2.val)) he
  have exact3 (p:labels D x 3) : m 3 p=0 := (X.exact_slope _ (hfix r _)).trans (hzero r _)
  apply hN v Q (S r) (by simpa using hsize) (by simpa using hcard) pair
    (fun i => (hq r i).comp Subtype.val_injective) (fun e => hd r e) (cap r)
    (fun e i => hm r e i) (fun e => hl r e) m b X.center 0 exact3
  · intro p p' hp; exact Subtype.ext (X.row_inj 3 p.prop p'.prop hp)
  · exact fun e i j hij => apart r _ _ hij _ (X.sector _) _ (X.sector _)
  · exact fun e i => X.onRow _ e rfl

end Erdos101.FinitePictures25


