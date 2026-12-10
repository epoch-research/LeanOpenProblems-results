import Submission.FreshFiber
import Submission.ScalarPacketRectangle
import Submission.RectanglePacketEnd
import Submission.FoldLimit
noncomputable section
open Filter Polynomial
open scoped PowerSeries
namespace Erdos104.RectangleGerm
open FreshFiber FoldLimit ScalarPacketPower
private lemma cell_eqn {I J : Type*} {u : Ultrafilter I} {v : Ultrafilter J}
    (π : J → I) (hπ : Tendsto π v.toFilter u.toFilter)
    [Algebra (Base u ℂ) (Base v ℂ)]
    (alg : ∀ x : I → ℂ, algebraMap (Base u ℂ) (Base v ℂ) (Germ.ofFun x) = Germ.ofFun (x ∘ π))
    {d : ℕ} {H : I → Tri ℂ} (hb : ∀ᶠ i in u, Bounded d (H i))
    (a b c : J → ℂ) (h : ∀ j, eval3 (RingHom.id ℂ) (a j) (b j) (c j) (H (π j)) = 0) :
    eval3 (algebraMap (Base u ℂ) (Base v ℂ)) (Germ.ofFun a) (Germ.ofFun b) (Germ.ofFun c)
      (limitPoly u d H) = 0 := by
  have hmap : (germMap v.toFilter (RingHom.id ℂ)).comp (reindex π hπ ℂ) =
      algebraMap (Base u ℂ) (Base v ℂ) := RingHom.ext fun x =>
    Germ.inductionOn x fun f => (alg f).symm
  have he := eval3_reindex u hb π hπ (RingHom.id ℂ) a b c
  rw [hmap] at he
  exact he.trans (Germ.coe_eq.mpr (.of_forall h))
theorem card_le {I : Type*} (u : Ultrafilter I) (n : I → ℕ) (d k : ℕ)
    (hg : Grows u (fun i => n i + 1)) (H : I → Tri ℂ)
    (D : ∀ i, Rectangle (n i + 1) k (fun a b c => eval3 (RingHom.id ℂ) a b c (H i) = 0))
    (hbnd : ∀ᶠ i in u, Bounded d (H i)) (hir : Irreducible (limitPoly u d H))
    (hC : 0 < (limitPoly u d H).natDegree)
    (hB : ∃ l, 0 < ((limitPoly u d H).coeff l).natDegree)
    {R : Type*} [Field R] [Algebra (Base u ℂ) R] [IsAlgClosed R]
    (A B C : R⟦X⟧) (flags : FoldFlags (limitPoly u d H) A B C) : k + 1 ≤ 2*d*d := by
  let N (i : I) := n i + 1
  let br : Option (Fin (k+1)) → (i : I) → Fin (N i) → ℂ
    | none, i, x => (D i).r x 0
    | some l, i, x => (D i).b x l
  let cr : Option (Fin (k+1)) → (i : I) → Fin (N i) → ℂ
    | none, i, y => (D i).r 0 y
    | some l, i, y => (D i).c y l
  have hb : ∀ t, HasBoundedFibers u (br t) := by
    intro t; cases t with
    | none => exact ⟨2, .of_forall (fun i => (D i).r_col 0)⟩
    | some l => exact .of_eventually_injective (.of_forall fun i => (D i).b_column l)
  have hc : ∀ t, HasBoundedFibers u (cr t) := by
    intro t; cases t with
    | none => exact ⟨2, .of_forall (fun i => (D i).r_row 0)⟩
    | some l => exact .of_eventually_injective (.of_forall fun i => (D i).c_column l)
  obtain ⟨w, v, hw, hv, _, _, hind⟩ := exists_fin_rectangle u N N br cr hg hg hb hc
  let := ((project ℂ hv).comp (project ℂ hw)).toAlgebra
  let π (t : Cell N N) := t.1.1
  have hπ : Tendsto π v.toFilter u.toFilter := (tendsto_of_map_eq hw).comp (tendsto_of_map_eq hv)
  have alg (x : I → ℂ) : algebraMap (Base u ℂ) (Base v ℂ) (Germ.ofFun x) =
      Germ.ofFun (x ∘ π) := rfl
  let val (f : Cell N N → ℂ) : Base v ℂ := Germ.ofFun f
  let b (i : Fin (k+1)) := val (fun t => (D t.1.1).b t.1.2 i)
  let c (i : Fin (k+1)) := val (fun t => (D t.1.1).c t.2 i)
  let r := val (fun t => (D t.1.1).r t.1.2 0)
  let s := val (fun t => (D t.1.1).r 0 t.2)
  let a := val (fun t => (D t.1.1).r t.1.2 t.2)
  let b₀ (i : Fin (k+1)) : Base u ℂ := Germ.ofFun (fun j => (D j).b 0 i)
  let c₀ (i : Fin (k+1)) : Base u ℂ := Germ.ofFun (fun j => (D j).c 0 i)
  have binj : Function.Injective b := by
    intro i j he
    have hh : ∀ᶠ (t : Cell N N) in v.toFilter, (D t.1.1).b t.1.2 i = (D t.1.1).b t.1.2 j := Germ.coe_eq.mp he
    obtain ⟨t,ht⟩ := hh.exists
    exact (D t.1.1).b_packet t.1.2 ht
  have emit := RectanglePacketEnd.packet_bound hir d hC hB (bounded_limitPoly u hbnd)
    a r s b c b₀ c₀
    (fun i => cell_eqn π hπ alg hbnd _ _ _ (fun t => (D t.1.1).onRel t.1.2 t.2 i))
    (fun i => cell_eqn π hπ alg hbnd _ _ _ (fun t => (D t.1.1).onRel t.1.2 0 i))
    (fun i => cell_eqn π hπ alg hbnd _ _ _ (fun t => (D t.1.1).onRel 0 t.2 i))
    ((hind none none).transcendental 0) ((hind none none).transcendental 1)
    (fun i => (hind (some i) none).transcendental 0) (fun i => (hind none (some i)).transcendental 1)
    binj 0 (hind (some 0) (some 0)) A B C flags
  simpa using emit
end Erdos104.RectangleGerm
