import FormalConjecturesUtil

/-! Minimum rooted odd walk lengths and gluing colourings of their layers. -/

open SimpleGraph
namespace Erdos74
variable {V : Type*} {G : SimpleGraph V} {u v : V}
noncomputable def rootLevel (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact if h : ∃ n, ∃ p : G.Walk v v, Odd p.length ∧ p.length = n then Nat.find h else 0

theorem rootLevel_le_length (p : G.Walk v v) (hp : Odd p.length) : rootLevel G v ≤ p.length := by
  classical
  have h : ∃ n, ∃ q : G.Walk v v, Odd q.length ∧ q.length = n := ⟨_,p,hp,rfl⟩
  rw [rootLevel,dif_pos h]
  exact Nat.find_min' h ⟨p,hp,rfl⟩

theorem exists_loop_of_rootLevel_ne_zero (hv : rootLevel G v ≠ 0) :
    ∃ p : G.Walk v v, Odd p.length ∧ p.length = rootLevel G v := by
  classical
  unfold rootLevel at *
  split at hv
  · rename_i h; rw [dif_pos h]; exact Nat.find_spec h
  · contradiction

theorem rootLevel_eq_zero_iff : rootLevel G v = 0 ↔ ∀ p : G.Walk v v, ¬Odd p.length := by
  classical
  unfold rootLevel
  split
  · rename_i h
    obtain ⟨p, ho, hp⟩ := Nat.find_spec h
    constructor
    · intro hz
      rw [hz] at hp
      simp [hp] at ho
    · intro hall
      exact False.elim (hall p ho)
  · rename_i h
    exact ⟨fun _ p hp => h ⟨_,p,hp,rfl⟩, fun _ => rfl⟩
private theorem lift_across (h : G.Adj u v) (p : G.Walk v v) (ho : Odd p.length) :
    ∃ q : G.Walk u u, Odd q.length ∧ q.length = p.length+2 := by
  let q : G.Walk u u := (p.concat h.symm).cons h
  have hl : q.length = p.length+2 := by simp [q,Nat.add_assoc]
  refine ⟨q,?_,hl⟩
  obtain ⟨k,hk⟩ := ho
  exact ⟨k+1,by omega⟩
theorem rootLevel_le_of_adj (h : G.Adj u v) : rootLevel G u ≤ rootLevel G v + 2 := by
  by_cases hv : rootLevel G v = 0
  · have hu : rootLevel G u = 0 := by
      refine rootLevel_eq_zero_iff.mpr fun p hp => ?_
      obtain ⟨q,hq,-⟩ := lift_across h.symm p hp
      exact rootLevel_eq_zero_iff.mp hv q hq
    simp [hu]
  obtain ⟨p,hp,hl⟩ := exists_loop_of_rootLevel_ne_zero hv
  obtain ⟨q,hq,hql⟩ := lift_across h p hp
  simpa [hql,hl] using rootLevel_le_length q hq

private theorem small_bip {W : Type*} [Fintype W] (H : SimpleGraph W)
    (h : ∀ x (p : H.Walk x x), p.length < 2*Fintype.card W → ¬Odd p.length) : H.IsBipartite := by
  classical
  let root (x : W) : W := Quot.out (H.connectedComponentMk x)
  have hr (x : W) : H.Reachable (root x) x :=
    ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk x))
  use fun x => (⟨H.dist (root x) x % 2,Nat.mod_lt _ (by decide)⟩ : Fin 2)
  intro x y hxy hc
  have hroot : root x = root y := congrArg (fun c : H.ConnectedComponent => Quot.out c)
    (ConnectedComponent.connectedComponentMk_eq_of_adj hxy)
  have hval : H.dist (root x) x % 2 = H.dist (root y) y % 2 := congrArg Fin.val hc
  rw [← hroot] at hval
  obtain ⟨p,hp,hdistp⟩ := (hr x).exists_path_of_dist
  obtain ⟨q,hq,hdistq⟩ := ((hr x).trans hxy.reachable).exists_path_of_dist
  let l := (p.concat hxy).append q.reverse
  have hl : l.length = p.length+1+q.length := by simp [l]
  have := hp.length_lt
  have := hq.length_lt
  apply h (root x) l (by omega)
  exact Nat.odd_iff.mpr (by omega)

theorem bipartite_small_stratum (G : SimpleGraph V) (S : Set V) (C : Finset V) (r : ℕ)
    (hshort : ∀ v ∈ S, ∀ p : G.Walk v v, p.length < r → ¬Odd p.length)
    (hcard : 2 * C.card ≤ r) : (G.induce (S ∩ (C : Set V))).IsBipartite := by
  classical
  let T := S ∩ (C : Set V)
  have hT : T.Finite := C.finite_toSet.subset Set.inter_subset_right
  let : Fintype T := hT.fintype
  let j : T → C := fun x => ⟨x.1,x.2.2⟩
  have hj : Function.Injective j := fun x y hxy => Subtype.ext (congrArg (fun z : C => z.val) hxy)
  have hTC : Fintype.card T ≤ C.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j hj
  change (G.induce T).IsBipartite
  apply small_bip
  intro x p hp
  let q : G.Walk x.1 x.1 := p.map (Embedding.induce T).toHom
  have hq : q.length = p.length := Walk.length_map _ _
  have hp' : q.length < r := by rw [hq]; omega
  intro ho
  apply hshort x.1 x.2.1 q hp'
  rwa [hq]

theorem bipartite_of_no_odd_root (G : SimpleGraph V) (S : Set V)
    (h : ∀ v ∈ S, ∀ p : G.Walk v v, ¬Odd p.length) : (G.induce S).IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro v p
  let φ : G.induce S →g G := ⟨Subtype.val,fun hadj => hadj⟩
  exact Nat.not_odd_iff_even.mp (by simpa using h v.val v.property (p.map φ))

theorem colorable_of_layer_mod_three (G : SimpleGraph V)
    (lvl : V → ℕ) (k : ℕ) (hadj : ∀ {v w : V}, G.Adj v w → lvl v ≤ lvl w+2)
    (hcol : ∀ r : ℕ, (G.induce {v | lvl v = r}).Colorable k) : G.Colorable (3*k) := by
  classical
  let inner (r : ℕ) (v : V) (h : lvl v = r) : Fin k := (hcol r).some ⟨v,h⟩
  have inner_lift (r : ℕ) (v : V) (h : lvl v = r) : inner r v h = inner (lvl v) v rfl := by subst r; rfl
  let outer (v : V) : Fin 3 := ⟨lvl v % 3,Nat.mod_lt _ (by decide)⟩
  let c : V → Fin 3 × Fin k := fun v => (outer v,inner (lvl v) v rfl)
  let C : G.Coloring (Fin 3 × Fin k) := .mk c (by
    intro v w h e
    have e₁ : lvl v % 3 = lvl w % 3 := congrArg (fun p => (p.1 : Fin 3).val) e
    have h₁ := hadj h
    have h₂ := hadj h.symm
    have eqv : lvl v = lvl w := by omega
    have e₂ : inner (lvl v) v rfl = inner (lvl w) w rfl := congrArg Prod.snd e
    have ei : inner (lvl w) v eqv = inner (lvl v) v rfl := inner_lift _ _ eqv
    exact ((hcol (lvl w)).some.valid (v := ⟨v,eqv⟩) (w := ⟨w,rfl⟩) h) (ei.trans e₂))
  simpa using C.colorable
end Erdos74
