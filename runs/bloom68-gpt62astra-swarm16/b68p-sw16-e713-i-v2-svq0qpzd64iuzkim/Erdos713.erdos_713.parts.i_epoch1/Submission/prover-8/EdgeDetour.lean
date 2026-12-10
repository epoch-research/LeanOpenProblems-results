import FormalConjecturesUtil

/-! # Edges carried by squares under a single edge-detour obstruction

Replacing a marked edge by a three-edge detour gives an additive finite reduction
from the single forbidden graph to simultaneous avoidance of it and a 4-cycle.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.EdgeDetour

variable {V A : Type*}

/-- Delete the marked edge `p q` and insert two fresh vertices along a new path. -/
def replaceEdge (L : SimpleGraph A) (p q : A) : SimpleGraph (A ⊕ Bool) where
  Adj
    | .inl x,.inl y => L.Adj x y ∧ s(x,y) ≠ s(p,q)
    | .inl x, .inr false | .inr false, .inl x => x = p
    | .inl x, .inr true | .inr true, .inl x => x = q
    | .inr i, .inr j => i ≠ j
  symm.symm := by
    rintro (x|x) (y|y)
    · exact fun ⟨h,hn⟩ => ⟨h.symm,by simpa [Sym2.eq_swap] using hn⟩
    · cases y <;> exact id
    · cases x <;> exact id
    · cases x <;> cases y <;> exact Ne.symm
  loopless.irrefl := by
    rintro (x|x) h
    · exact h.1.ne rfl
    · cases x <;> exact h rfl

/-- Keep exactly the edges which lie on a simple square. -/
def carried (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧ u ≠ b ∧ v ≠ a
  symm.symm _ _ := fun ⟨h,a,b,hu,hm,hv,h₁,h₂⟩ => ⟨h.symm,b,a,hv.symm,hm.symm,hu.symm,h₂,h₁⟩
  loopless.irrefl _ h := h.1.ne rfl

/-- Keep active-active edges with a detour having inactive interior. -/
def mask (G : SimpleGraph V) (f : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u = true ∧ f v = true ∧ ∃ a b,
    f a = false ∧ f b = false ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v
  symm.symm _ _ := fun ⟨h,hu,hv,a,b,ha,hb,h₁,hm,h₂⟩ =>
    ⟨h.symm,hv,hu,b,a,hb,ha,h₂.symm,hm.symm,h₁.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

private theorem mask_free (G : SimpleGraph V) (L : SimpleGraph A) (p q : A)
    (f : V → Bool) (hpq : L.Adj p q) (hverts : ∀ x, ∃ y, L.Adj x y)
    (hf : (replaceEdge L p q).Free G) : L.Free (mask G f) := by
  rintro ⟨g⟩
  have act (x : A) : f (g x) = true := by
    obtain ⟨y,h⟩ := hverts x
    exact (g.toHom.map_rel' h).2.1
  obtain ⟨_,_,_,a,b,ha,hb,h₁,hm,h₂⟩ := g.toHom.map_rel' hpq
  let F : A ⊕ Bool → V := fun v => match v with
    | .inl x => g x | .inr false => a | .inr true => b
  apply hf
  refine ⟨⟨⟨F,?_⟩,?_⟩⟩
  · rintro (x|x) (y|y) h
    · exact (g.toHom.map_rel' h.1).1
    · cases y
      · change x = p at h; subst x; exact h₁
      · change x = q at h; subst x; exact h₂.symm
    · cases x
      · change y = p at h; subst y; exact h₁.symm
      · change y = q at h; subst y; exact h₂
    · cases x <;> cases y
      · exact False.elim (h rfl)
      · exact hm
      · exact hm.symm
      · exact False.elim (h rfl)
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (g.injective h)
    · exfalso; have h' := congrArg f h
      cases y <;> simp [F,act,ha,hb] at h'
    · exfalso; have h' := congrArg f h
      cases x <;> simp [F,act,ha,hb] at h'
    · cases x <;> cases y
      · rfl
      · exact False.elim (hm.ne h)
      · exact False.elim (hm.ne h.symm)
      · rfl

private theorem eq_pattern_card [Fintype V] (s : Finset V) (α : V → Bool) :
    2^s.card * (univ.filter (fun f : V → Bool => ∀ x ∈ s, f x = α x)).card =
      Fintype.card (V → Bool) := by
  classical
  let g (x : V) : Finset Bool := if x ∈ s then {α x} else univ
  have he : (univ.filter (fun f : V → Bool => ∀ x ∈ s, f x = α x)) = Fintype.piFinset g := by
    ext f
    simp only [mem_filter_univ,Fintype.mem_piFinset]
    constructor
    · intro h x; by_cases hx : x ∈ s <;> simp [g,hx,h]
    · intro h x hx; simpa [g,hx] using h x
  have ha : ∀ x, (g x).card = (if x ∈ s then 1 else 2) := by
    intro x; by_cases hx : x ∈ s <;> simp [g,hx]
  have hprod : ∏ x, (if x ∈ s then 1 else 2 : ℕ) = 2 ^ sᶜ.card := by
    simp [Finset.prod_ite]
    congr 1
    ext; simp
  have hs : s.card + sᶜ.card = Fintype.card V := by rw [card_compl]; exact Nat.add_sub_of_le (card_le_univ s)
  rw [he,Fintype.card_piFinset]; simp only [ha,hprod, ← pow_add, hs,Fintype.card_fun,Fintype.card_bool]

private theorem edge_masks [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ (carried G).edgeFinset) : Fintype.card (V → Bool) ≤
    16 * (univ.filter (fun f => e ∈ (mask G f).edgeFinset)).card := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    change _ ∈ (carried G).edgeFinset at he
    obtain ⟨huv,a,b,hua,hab,hbv,hub,hva⟩ := mem_edgeFinset.mp he
    let s : Finset V := {u,v,a,b}
    have hs : s.card = 4 := by
      simp [s,huv.ne, hua.ne, hub,hva,hbv.ne.symm,hab.ne]
    let α : V → Bool := fun x => decide (x=u ∨ x=v)
    have H (f : V → Bool) (h : ∀ x ∈ s, f x = α x) : s(u,v) ∈ (mask G f).edgeFinset := by
      apply mem_edgeFinset.mpr
      refine ⟨huv, ?_, ?_, a,b,?_,?_,hua,hab,hbv⟩
      · simpa [α] using h u (by simp [s])
      · simpa [α] using h v (by simp [s])
      · simpa [α,hua.ne.symm,hva.symm] using h a (by simp [s])
      · simpa [α,hub.symm,hbv.ne] using h b (by simp [s])
    rw [← eq_pattern_card s α,hs]
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, H f (mem_filter.mp hf).2⟩

/-- The square-supported edge budget of any detour-free host. -/
theorem carried_le [Fintype V] (G : SimpleGraph V) (L : SimpleGraph A) (p q : A)
    (hpq : L.Adj p q) (hverts : ∀ x, ∃ y, L.Adj x y)
    (hf : (replaceEdge L p q).Free G) :
    (carried G).edgeFinset.card ≤ 16 * extremalNumber (Fintype.card V) L := by
  classical
  let s := (carried G).edgeFinset
  let N := Fintype.card (V → Bool)
  have hb : s.card * N ≤ ∑ e ∈ s, 16 * (univ.filter (fun f => e ∈ (mask G f).edgeFinset)).card := by
    simpa [N] using sum_le_sum (fun e (h : e ∈ s) => edge_masks G e h)
  have he : (∑ e ∈ s, 16 * (univ.filter (fun f => e ∈ (mask G f).edgeFinset)).card) ≤
      16 * (N * extremalNumber (Fintype.card V) L) := by
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    simp only [card_filter, sum_comm (s:=s) (t:=univ)]
    have h (f : V → Bool) : (∑ e ∈ s, if e ∈ (mask G f).edgeFinset then 1 else 0) ≤
        extremalNumber (Fintype.card V) L := by
      rw [← card_filter]
      exact (card_le_card (fun e he => (mem_filter.mp he).2)).trans <|
        card_edgeFinset_le_extremalNumber (mask_free G L p q f hpq hverts hf)
    simpa [N] using sum_le_sum (fun f (_ : f ∈ univ) => h f)
  have hN : 0 < N := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left (c:=N) _ hN
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hb.trans he

/-- Removing the carried edges destroys every square, as a copy would carry each of its own edges. -/
theorem residual_free (G : SimpleGraph V) : (cycleGraph 4).Free (G \ carried G) := by
  rintro ⟨f⟩
  have e01 := f.toHom.map_rel' (show (cycleGraph 4).Adj 0 1 by decide)
  have e03 := f.toHom.map_rel' (show (cycleGraph 4).Adj 0 3 by decide)
  have e32 := f.toHom.map_rel' (show (cycleGraph 4).Adj 3 2 by decide)
  have e21 := f.toHom.map_rel' (show (cycleGraph 4).Adj 2 1 by decide)
  apply e01.2
  exact ⟨e01.1, f 3, f 2, e03.1, e32.1, e21.1,
    fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h),
    fun h => (by decide : (1 : Fin 4) ≠ 3) (f.injective h)⟩

/-- The ordinary `n`-vertex extremum with two forbidden graphs. -/
def pairEx {Y Z : Type*} (n : ℕ) (B : SimpleGraph Y) (C : SimpleGraph Z) : ℕ :=
  Finset.sup {G : SimpleGraph (Fin n) | B.Free G ∧ C.Free G} (#·.edgeFinset)

/-- Finite additive-error reduction from the edge-detour singleton to its square-free branch. -/
theorem extremalNumber_le_pair (n : ℕ) (L : SimpleGraph A) (p q : A)
    (hpq : L.Adj p q) (hverts : ∀ x, ∃ y, L.Adj x y) :
    extremalNumber n (replaceEdge L p q) ≤
      pairEx n (cycleGraph 4) (replaceEdge L p q) + 16 * extremalNumber n L := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff, Fintype.card_fin]
  intro G _ hG
  let D := G \ carried G
  have hd : (replaceEdge L p q).Free D := fun h => hG (h.trans (IsContained.of_le sdiff_le))
  have hle : D.edgeFinset.card ≤ pairEx n (cycleGraph 4) (replaceEdge L p q) := by
    unfold pairEx
    have hD : D ∈ univ.filter (fun J : SimpleGraph (Fin n) =>
        (cycleGraph 4).Free J ∧ (replaceEdge L p q).Free J) :=
      mem_filter.mpr ⟨mem_univ _,residual_free G,hd⟩
    convert! le_sup (f:=fun (J : SimpleGraph (Fin n)) => #J.edgeFinset) hD
  have hs : (carried G).edgeFinset ⊆ G.edgeFinset :=
    edgeFinset_subset_edgeFinset.mpr (fun _ _ h => h.1)
  have he := card_sdiff_add_card_eq_card hs
  rw [← edgeFinset_sdiff] at he
  have hc := carried_le G L p q hpq hverts hG
  rw [Fintype.card_fin] at hc
  change D.edgeFinset.card + _ = _ at he
  omega

end Erdos713.EdgeDetour
