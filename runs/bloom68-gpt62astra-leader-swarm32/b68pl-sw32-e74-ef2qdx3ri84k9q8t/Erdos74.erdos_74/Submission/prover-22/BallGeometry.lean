import FormalConjecturesUtil

/-! A finite cover by balls in a graph without short odd loops is bipartite. -/

open SimpleGraph
namespace Erdos74
variable {α β : Type*}

private theorem lift_center_walk (K : SimpleGraph β) (H : SimpleGraph α)
    (image : β → α) (d : ℕ)
    (step : ∀ x y, K.Adj x y → ∃ p : H.Walk (image x) (image y), p.length ≤ d)
    {x y : β} (p : K.Walk x y) :
    ∃ q : H.Walk (image x) (image y), q.length ≤ d * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons he tail ih =>
    obtain ⟨q₁, h₁⟩ := step _ _ he
    obtain ⟨q₂, h₂⟩ := ih
    refine ⟨q₁.append q₂, ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem ballCover_roots (H : SimpleGraph α) (S : Set α) (C : Finset α) (r : ℕ)
    (near : ∀ v ∈ S, ∃ c ∈ C, ∃ p : H.Walk c v, p.length ≤ r) :
    ∃ root : S → α, (∀ u v : S, H.Adj u v → root u = root v) ∧
      ∀ u : S, ∃ p : H.Walk (root u) u, p.length ≤ (2*r+1)*C.card+r := by
  classical
  let K : SimpleGraph C := {
    Adj := fun x y ↦ x ≠ y ∧ ∃ p : H.Walk x.val y.val, p.length ≤ 2*r+1
    symm := ⟨by rintro x y ⟨hne,p,hlen⟩; exact ⟨hne.symm,p.reverse,by simpa⟩⟩
    loopless := ⟨by rintro x ⟨hne,_⟩; exact hne rfl⟩ }
  have cover : ∀ v : S, ∃ c : C, ∃ p : H.Walk c.val v.val, p.length ≤ r := by
    intro v
    obtain ⟨c,hC,p,hp⟩ := near _ v.prop
    exact ⟨⟨c,hC⟩,p,hp⟩
  choose center toV htoV using cover
  let comp : S → K.ConnectedComponent := fun v ↦ K.connectedComponentMk (center v)
  let rep (i : K.ConnectedComponent) : C := i.nonempty_supp.choose
  have hrep (i : K.ConnectedComponent) : K.connectedComponentMk (rep i) = i := i.nonempty_supp.choose_spec
  use fun v ↦ (rep (comp v)).val
  constructor
  · intro u v huv
    suffices h : comp u = comp v by rw [h]
    apply ConnectedComponent.sound
    by_cases h : center u = center v
    · rw [h]
    · apply Adj.reachable
      refine ⟨h, ((toV u).concat huv).append (toV v).reverse, ?_⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have := htoV u
      have := htoV v
      omega
  · intro u
    have hr : K.Reachable (rep (comp u)) (center u) := ConnectedComponent.exact (hrep (comp u))
    obtain ⟨p,hp⟩ := hr.exists_isPath
    obtain ⟨q,hq⟩ := lift_center_walk K H Subtype.val (2*r+1) (fun _ _ h ↦ h.2) p
    have hp' : p.length ≤ C.card := by simpa using hp.length_lt.le
    refine ⟨q.append (toV u), ?_⟩
    rw [Walk.length_append]
    exact Nat.add_le_add (hq.trans (Nat.mul_le_mul_left _ hp')) (htoV u)

theorem bipartite_of_ballCover (H : SimpleGraph α) (S : Set α) (C : Finset α)
    (r L : ℕ) (near : ∀ v ∈ S, ∃ c ∈ C, ∃ p : H.Walk c v, p.length ≤ r)
    (hodd : ∀ v (p : H.Walk v v), p.length ≤ L → ¬Odd p.length)
    (hL : 2*((2*r+1)*C.card+r)+1 ≤ L) : (H.induce S).IsBipartite := by
  classical
  obtain ⟨root,stable,short⟩ := ballCover_roots H S C r near
  choose P hP using short
  refine ⟨Coloring.mk (fun x ↦ ⟨(P x).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y h hcol
  have hxy : H.Adj x y := h
  have hroot := stable x y hxy
  let q := ((P x).concat hxy).append (((P y).reverse).copy rfl hroot.symm)
  have hq : q.length = (P x).length+1+(P y).length := by simp [q]
  have hpar : (P x).length % 2 = (P y).length % 2 := congrArg Fin.val hcol
  apply hodd (root x) q
  · have := hP x
    have := hP y
    omega
  · rw [hq,Nat.odd_iff]
    omega

end Erdos74
