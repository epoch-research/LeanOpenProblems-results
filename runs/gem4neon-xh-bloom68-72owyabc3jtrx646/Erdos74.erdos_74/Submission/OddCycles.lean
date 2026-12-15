import FormalConjecturesUtil

/-!
# Odd Walks, Signed Walks, Bipartiteness, and the Extension Lemma

This file establishes:
1. `HasNoShortOddWalk G D`: `G` has no closed walk of odd length `≤ D`.
2. `SignedWalk`: an abstract `Bool`-weighted walk structure with a pigeonhole shortening
   lemma (`exists_short_odd_signedWalk`) and a 2-coloring existence lemma
   (`exists_signed_coloring`).
3. `colorable_two_of_hasNoShortOddWalk`: a finite graph with no closed odd walk of length
   `≤ Fintype.card V` is 2-colorable (bipartite).
4. `not_colorable_two_of_odd_walk_subgraph`: any subgraph containing a closed odd walk is not
   2-colorable.
5. `colorable_four_of_deleteEdges_bipartite`: if `G \ E` is bipartite, all endpoints of `E`
   lie in `S`, and `G[S]` is 3-colorable, then `G` is 4-colorable.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- A graph `G` has no closed walk of odd length `≤ D`. -/
def HasNoShortOddWalk {V : Type u} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), Odd w.length → D < w.length

lemma HasNoShortOddWalk.mono_graph {V : Type u} {G₁ G₂ : SimpleGraph V} {D : ℕ}
    (hle : G₁ ≤ G₂) (h : HasNoShortOddWalk G₂ D) : HasNoShortOddWalk G₁ D := by
  intro v w hodd
  have hmap := h v (w.map (SimpleGraph.Hom.ofLE hle)) (by simpa using hodd)
  simpa using hmap

lemma HasNoShortOddWalk.mono_bound {V : Type u} {G : SimpleGraph V} {D₁ D₂ : ℕ}
    (hle : D₁ ≤ D₂) (h : HasNoShortOddWalk G D₂) : HasNoShortOddWalk G D₁ :=
  fun v w hodd => lt_of_le_of_lt hle (h v w hodd)

lemma HasNoShortOddWalk.induce {V : Type u} {G : SimpleGraph V} {D : ℕ} (S : Set V)
    (h : HasNoShortOddWalk G D) : HasNoShortOddWalk (G.induce S) D := by
  intro v w hodd
  have hlen : (w.map (SimpleGraph.Embedding.induce S).toHom).length = w.length :=
    SimpleGraph.Walk.length_map _ w
  have hmap := h v.1 (w.map (SimpleGraph.Embedding.induce S).toHom) (hlen.symm ▸ hodd)
  exact hlen ▸ hmap

/- ### Abstract Signed Walks -/

/-- A walk along a `Bool`-weighted relation `Step`. -/
inductive SignedWalk {α : Type u} (Step : α → α → Bool → Prop) : α → α → Type u
  | nil (u : α) : SignedWalk Step u u
  | cons {u x v : α} (b : Bool) : Step u x b → SignedWalk Step x v → SignedWalk Step u v

namespace SignedWalk

variable {α : Type u} {Step : α → α → Bool → Prop}

/-- Number of steps in a signed walk. -/
def length : ∀ {u v : α}, SignedWalk Step u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ w => w.length + 1

/-- XOR parity of edge weights along a signed walk. -/
def parity : ∀ {u v : α}, SignedWalk Step u v → Bool
  | _, _, .nil _ => false
  | _, _, .cons b _ w => xor b w.parity

/-- Concatenate two signed walks. -/
def append : ∀ {u v w : α},
    SignedWalk Step u v → SignedWalk Step v w → SignedWalk Step u w
  | _, _, _, .nil _, w₂ => w₂
  | _, _, _, .cons b h w₁, w₂ => .cons b h (w₁.append w₂)

@[simp]
lemma length_append : ∀ {u v w : α} (w₁ : SignedWalk Step u v) (w₂ : SignedWalk Step v w),
    (w₁.append w₂).length = w₁.length + w₂.length
  | _, _, _, .nil _, _ => by simp [append, length]
  | _, _, _, .cons _ _ w₁, w₂ => by
      simp [append, length, length_append w₁ w₂]
      omega

@[simp]
lemma parity_append : ∀ {u v w : α} (w₁ : SignedWalk Step u v) (w₂ : SignedWalk Step v w),
    (w₁.append w₂).parity = xor w₁.parity w₂.parity
  | _, _, _, .nil _, _ => by simp [append, parity]
  | _, _, _, .cons b _ w₁, w₂ => by
      simp [append, parity, parity_append w₁ w₂]

/-- Reverse a signed walk when `Step` is symmetric. -/
def reverse (hsym : ∀ a b c, Step a b c → Step b a c) :
    ∀ {u v : α}, SignedWalk Step u v → SignedWalk Step v u
  | _, _, .nil u => .nil u
  | _, _, .cons b h w => (w.reverse hsym).append (.cons b (hsym _ _ _ h) (.nil _))

@[simp]
lemma parity_reverse (hsym : ∀ a b c, Step a b c → Step b a c) :
    ∀ {u v : α} (w : SignedWalk Step u v), (w.reverse hsym).parity = w.parity
  | _, _, .nil _ => rfl
  | _, _, .cons b _ w => by
      simp [reverse, parity, parity_reverse hsym w, Bool.xor_comm]

/-- The `k`-th vertex along a signed walk (clamped at the end). -/
def vertexAt : ∀ {u v : α}, SignedWalk Step u v → ℕ → α
  | u, _, .nil _, _ => u
  | u, _, .cons _ _ _, 0 => u
  | _, _, .cons _ _ w, k + 1 => w.vertexAt k

/-- Splitting a signed walk at step `k ≤ w.length`. -/
lemma split_at : ∀ {u v : α} (w : SignedWalk Step u v) (k : ℕ),
    k ≤ w.length →
    ∃ (w₁ : SignedWalk Step u (w.vertexAt k)) (w₂ : SignedWalk Step (w.vertexAt k) v),
      w₁.length = k ∧
      w₂.length = w.length - k ∧
      xor w₁.parity w₂.parity = w.parity ∧
      ∀ j, j ≤ w₂.length → w₂.vertexAt j = w.vertexAt (k + j)
  | u, _, .nil _, k, hk => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact ⟨.nil u, .nil u, rfl, rfl, rfl, fun _ _ => rfl⟩
  | u, _, .cons b h w, 0, _ => by
      exact ⟨.nil u, .cons b h w, rfl, rfl, by simp [parity], fun j _ => by simp only [Nat.zero_add]; rfl⟩
  | _, _, .cons b h w, k + 1, hk => by
      have hk' : k ≤ w.length := Nat.le_of_succ_le_succ hk
      obtain ⟨w₁, w₂, hl₁, hl₂, hp, hv₂⟩ := split_at w k hk'
      refine ⟨.cons b h w₁, w₂, ?_, ?_, ?_, ?_⟩
      · change w₁.length + 1 = k + 1
        omega
      · change w₂.length = w.length + 1 - (k + 1)
        omega
      · change xor (xor b w₁.parity) w₂.parity = xor b w.parity
        rw [Bool.xor_assoc, hp]
      · intro j hj
        have hstep : w.vertexAt (k + j) = (SignedWalk.cons b h w).vertexAt (k + 1 + j) := by
          have : k + 1 + j = (k + j) + 1 := by omega
          rw [this]
          rfl
        exact (hv₂ j hj).trans hstep

/-- Pigeonhole shortening: on a finite type `α`, any closed signed walk of parity `true`
can be shortened to one of length at most `Fintype.card α`. -/
theorem exists_short_odd_signedWalk [Fintype α]
    (hex : ∃ (u : α) (w : SignedWalk Step u u), w.parity = true) :
    ∃ (u : α) (w : SignedWalk Step u u), w.parity = true ∧ w.length ≤ Fintype.card α := by
  classical
  have hNat : ∃ n : ℕ, ∃ (u : α) (w : SignedWalk Step u u), w.parity = true ∧ w.length = n := by
    obtain ⟨u, w, hp⟩ := hex
    exact ⟨w.length, u, w, hp, rfl⟩
  let n := Nat.find hNat
  obtain ⟨u, w, hwp, hwlen⟩ := Nat.find_spec hNat
  have hmin : ∀ m < n, ¬ ∃ (x : α) (w' : SignedWalk Step x x),
      w'.parity = true ∧ w'.length = m :=
    fun m hm => Nat.find_min hNat hm
  by_cases hle : n ≤ Fintype.card α
  · exact ⟨u, w, hwp, hwlen ▸ hle⟩
  · exfalso
    have hlt : Fintype.card α < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    let f : Fin n → α := fun i => w.vertexAt i.1
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hcases : i.1 < j.1 ∨ j.1 < i.1 := by
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact Or.inl h
      · exact absurd (Fin.ext h) hij
      · exact Or.inr h
    suffices hlt_pair : ∀ a b : Fin n, a.1 < b.1 → f a = f b → False by
      rcases hcases with h | h
      · exact hlt_pair i j h hfeq
      · exact hlt_pair j i h hfeq.symm
    intro a b hab hfab
    have ha_le : a.1 ≤ w.length := by omega
    obtain ⟨w₁, w_rest, hl₁, hl_rest, hp1, hv_rest⟩ := split_at w a.1 ha_le
    have hba_le : b.1 - a.1 ≤ w_rest.length := by omega
    obtain ⟨w₂, w₃, hl₂, hl₃, hp2, _⟩ := split_at w_rest (b.1 - a.1) hba_le
    have hv_eq : w_rest.vertexAt (b.1 - a.1) = w.vertexAt a.1 := by
      have h1 := hv_rest (b.1 - a.1) hba_le
      have h2 : a.1 + (b.1 - a.1) = b.1 := by omega
      rw [h2] at h1
      exact h1.trans hfab.symm
    have hpar : xor w₂.parity (xor w₁.parity w₃.parity) = true := by
      have h123 : xor w₁.parity (xor w₂.parity w₃.parity) = true := by
        rw [hp2, hp1, hwp]
      have hbool : ∀ x₁ x₂ x₃ : Bool, xor x₁ (xor x₂ x₃) = true → xor x₂ (xor x₁ x₃) = true := by
        decide
      exact hbool _ _ _ h123
    cases hp₂_val : w₂.parity
    · have hp13 : xor w₁.parity w₃.parity = true := by
        simpa [hp₂_val] using hpar
      let w₃' : SignedWalk Step (w.vertexAt a.1) u := hv_eq ▸ w₃
      let hcomb : SignedWalk Step u u := w₁.append w₃'
      have hw₃'_len : w₃'.length = w₃.length := by
        have hcast : ∀ {x y : α} (heq : x = y) (s : SignedWalk Step x u),
            (heq ▸ s).length = s.length := by rintro _ _ rfl _; rfl
        exact hcast hv_eq w₃
      have hw₃'_par : w₃'.parity = w₃.parity := by
        have hcast : ∀ {x y : α} (heq : x = y) (s : SignedWalk Step x u),
            (heq ▸ s).parity = s.parity := by rintro _ _ rfl _; rfl
        exact hcast hv_eq w₃
      have hcomb_len : hcomb.length = w₁.length + w₃.length := by
        dsimp only [hcomb]
        rw [length_append, hw₃'_len]
      have hcomb_par : hcomb.parity = true := by
        dsimp only [hcomb]
        rw [parity_append, hw₃'_par, hp13]
      have hlt_n : hcomb.length < n := by omega
      exact hmin hcomb.length hlt_n ⟨u, hcomb, hcomb_par, rfl⟩
    · have hcastEnd : ∀ {x y z : α} (heq : y = z) (s : SignedWalk Step x y),
          ∃ s' : SignedWalk Step x z, s'.length = s.length ∧ s'.parity = s.parity := by
        rintro _ _ _ rfl s; exact ⟨s, rfl, rfl⟩
      obtain ⟨w₂', hw₂'_len, hw₂'_par⟩ := hcastEnd hv_eq w₂
      have hw₂'_true : w₂'.parity = true := hw₂'_par.trans hp₂_val
      have hlt_n : w₂'.length < n := by omega
      exact hmin w₂'.length hlt_n ⟨w.vertexAt a.1, w₂', hw₂'_true, rfl⟩

/-- If `Step` is symmetric and has no closed signed walk of parity `true`, then there exists
a `Bool` potential `q` respecting every signed step. -/
theorem exists_signed_coloring
    (hsym : ∀ a b c, Step a b c → Step b a c)
    (hno : ∀ (u : α) (w : SignedWalk Step u u), w.parity ≠ true) :
    ∃ q : α → Bool, ∀ {u v : α} {b : Bool}, Step u v b → q v = xor (q u) b := by
  classical
  let R : α → α → Prop := fun u v => Nonempty (SignedWalk Step u v)
  have hEquiv : Equivalence R :=
    ⟨fun u => ⟨.nil u⟩,
     fun ⟨w⟩ => ⟨w.reverse hsym⟩,
     fun ⟨w₁⟩ ⟨w₂⟩ => ⟨w₁.append w₂⟩⟩
  let S : Setoid α := ⟨R, hEquiv⟩
  let rep : α → α := fun u => Quotient.out (Quotient.mk S u)
  have hrep_rel : ∀ u : α, R (rep u) u := fun u =>
    Quotient.exact (Quotient.out_eq (Quotient.mk S u))
  have hrep_eq : ∀ {u v : α}, R u v → rep u = rep v := by
    intro u v huv
    dsimp only [rep]
    rw [Quotient.sound huv]
  have huniq : ∀ {u v : α} (w₁ w₂ : SignedWalk Step u v), w₁.parity = w₂.parity := by
    intro u v w₁ w₂
    let hclosed := (w₁.reverse hsym).append w₂
    have hne : hclosed.parity ≠ true := hno v hclosed
    dsimp only [hclosed] at hne
    rw [parity_append, parity_reverse] at hne
    have hbool : ∀ a b : Bool, xor a b ≠ true → a = b := by decide
    exact hbool _ _ hne
  let q : α → Bool := fun u => (Classical.choice (hrep_rel u)).parity
  refine ⟨q, ?_⟩
  intro u v b hstep
  have huv : R u v := ⟨.cons b hstep (.nil v)⟩
  have hre : rep u = rep v := hrep_eq huv
  let wu : SignedWalk Step (rep u) u := Classical.choice (hrep_rel u)
  let wv : SignedWalk Step (rep v) v := Classical.choice (hrep_rel v)
  let wv' : SignedWalk Step (rep u) v := wu.append (.cons b hstep (.nil v))
  let wv_cast : SignedWalk Step (rep u) v := hre.symm ▸ wv
  have hpar_cast : wv_cast.parity = wv.parity := by
    have hcast : ∀ {x y : α} (heq : x = y) (s : SignedWalk Step x v),
        (heq ▸ s).parity = s.parity := by rintro _ _ rfl _; rfl
    exact hcast hre.symm wv
  have hEq := huniq wv_cast wv'
  rw [hpar_cast] at hEq
  dsimp only [q]
  rw [hEq]
  simp [wu, wv', parity]

end SignedWalk

/- ### Bipartiteness and Walk Parity -/

/-- Along any walk in `G`, a 2-coloring alternates at every step. -/
lemma coloring_two_walk_parity {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (w : G.Walk u v), (c u ≠ c v) ↔ Odd w.length
  | _, _, .nil => by simp
  | u, v, .cons (v := x) hadj w => by
      have ih := coloring_two_walk_parity c w
      have hux : c u ≠ c x := c.valid hadj
      have hfin : ∀ a b d : Fin 2, a ≠ b → ((a ≠ d) ↔ ¬ (b ≠ d)) := by decide
      rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one, ← ih]
      exact hfin (c u) (c x) (c v) hux

/-- A 2-coloring of a subgraph `H` alternates along any walk contained in `H`. -/
lemma walk_alternates_on_subgraph {V : Type u} {G : SimpleGraph V} {H : G.Subgraph}
    (c : H.coe.Coloring (Fin 2)) :
    ∀ {u v : V} (w : G.Walk u v)
      (hv : ∀ x ∈ w.support, x ∈ H.verts)
      (_he : ∀ e ∈ w.edges, e ∈ H.edgeSet),
      (c ⟨u, hv u w.start_mem_support⟩ ≠ c ⟨v, hv v w.end_mem_support⟩) ↔ Odd w.length
  | _, _, .nil, _, _ => by simp
  | u, v, .cons (v := x) _ w, hv, he => by
      have hv' : ∀ y ∈ w.support, y ∈ H.verts :=
        fun y hy => hv y (List.mem_cons_of_mem u hy)
      have he' : ∀ e ∈ w.edges, e ∈ H.edgeSet :=
        fun e he_mem => he e (List.mem_cons_of_mem s(u, x) he_mem)
      have ih := walk_alternates_on_subgraph c w hv' he'
      have hux_mem : s(u, x) ∈ H.edgeSet := he s(u, x) (by simp)
      have hux_adj : H.coe.Adj ⟨u, hv u (by simp)⟩ ⟨x, hv' x w.start_mem_support⟩ := hux_mem
      have hux : c ⟨u, hv u (by simp)⟩ ≠ c ⟨x, hv' x w.start_mem_support⟩ := c.valid hux_adj
      have hfin : ∀ a b d : Fin 2, a ≠ b → ((a ≠ d) ↔ ¬ (b ≠ d)) := by decide
      rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one, ← ih]
      exact hfin _ _ _ hux

/-- Any subgraph containing all vertices and edges of a closed odd walk is not 2-colorable. -/
theorem not_colorable_two_of_odd_walk_subgraph {V : Type u} {G : SimpleGraph V}
    {H : G.Subgraph} {v : V} (w : G.Walk v v) (hodd : Odd w.length)
    (hv : ∀ x ∈ w.support, x ∈ H.verts)
    (he : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    ¬ H.coe.Colorable 2 := by
  rintro ⟨c⟩
  have h := (walk_alternates_on_subgraph c w hv he).mpr hodd
  exact h rfl

/-- Converting a `Bool` signed walk along `G.Adj` into a `G.Walk`. -/
private def signedWalkToGraphWalk {V : Type u} {G : SimpleGraph V} :
    ∀ {u v : V}, SignedWalk (fun a b c => G.Adj a b ∧ c = true) u v → G.Walk u v
  | _, _, .nil _ => .nil
  | _, _, .cons _ h sw => .cons h.1 (signedWalkToGraphWalk sw)

private lemma signedWalkToGraphWalk_length {V : Type u} {G : SimpleGraph V} :
    ∀ {u v : V} (sw : SignedWalk (fun a b c => G.Adj a b ∧ c = true) u v),
      (signedWalkToGraphWalk sw).length = sw.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ sw => by
      simp [signedWalkToGraphWalk, SignedWalk.length, signedWalkToGraphWalk_length sw]

private lemma signedWalkToGraphWalk_parity {V : Type u} {G : SimpleGraph V} :
    ∀ {u v : V} (sw : SignedWalk (fun a b c => G.Adj a b ∧ c = true) u v),
      Odd (signedWalkToGraphWalk sw).length ↔ sw.parity = true
  | _, _, .nil _ => by simp [signedWalkToGraphWalk, SignedWalk.parity]
  | _, _, .cons b h sw => by
      have hb : b = true := h.2
      subst hb
      simp only [signedWalkToGraphWalk, SimpleGraph.Walk.length_cons, Nat.odd_add_one,
        signedWalkToGraphWalk_parity sw, SignedWalk.parity]
      cases sw.parity <;> simp

/-- A finite graph with no closed odd walk of length `≤ Fintype.card V` is bipartite (2-colorable). -/
theorem colorable_two_of_hasNoShortOddWalk {V : Type u} [Fintype V]
    {G : SimpleGraph V} (h : HasNoShortOddWalk G (Fintype.card V)) : G.Colorable 2 := by
  let Step : V → V → Bool → Prop := fun a b c => G.Adj a b ∧ c = true
  have hsym : ∀ a b c, Step a b c → Step b a c :=
    fun _ _ _ ⟨hadj, hc⟩ => ⟨hadj.symm, hc⟩
  have hno : ∀ (u : V) (sw : SignedWalk Step u u), sw.parity ≠ true := by
    intro u sw hpar
    obtain ⟨x, sw', hpar', hlen'⟩ :=
      SignedWalk.exists_short_odd_signedWalk (Step := Step) ⟨u, sw, hpar⟩
    let gw : G.Walk x x := signedWalkToGraphWalk sw'
    have hodd : Odd gw.length := (signedWalkToGraphWalk_parity sw').mpr hpar'
    have hlt : Fintype.card V < gw.length := h x gw hodd
    have heq : gw.length = sw'.length := signedWalkToGraphWalk_length sw'
    omega
  obtain ⟨q, hq⟩ := SignedWalk.exists_signed_coloring (Step := Step) hsym hno
  refine ⟨SimpleGraph.Coloring.mk (fun v => if q v then (1 : Fin 2) else 0) ?_⟩
  intro u v hadj
  have hdiff : q v = xor (q u) true := hq ⟨hadj, rfl⟩
  cases hqu : q u <;> simp [hdiff, hqu]

/- ### The Extension Lemma -/

private def extColor (bip : Fin 2) (col : Fin 3) : Fin 4 :=
  match col with
  | ⟨0, _⟩ => if bip = 0 then 0 else 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

private lemma extColor_ne_of_col_ne (b₁ b₂ : Fin 2) (c₁ c₂ : Fin 3) (h : c₁ ≠ c₂) :
    extColor b₁ c₁ ≠ extColor b₂ c₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all [extColor]

private lemma extColor_ne_bip (b₁ b₂ : Fin 2) (c₁ : Fin 3) (h : b₁ ≠ b₂) :
    extColor b₁ c₁ ≠ (if b₂ = 0 then (0 : Fin 4) else 1) := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> simp_all [extColor]

/-- Extension Lemma: if `G \ E` is 2-colorable, every edge in `E` has both endpoints in `S`,
and `G[S]` is 3-colorable, then `G` is 4-colorable. -/
theorem colorable_four_of_deleteEdges_bipartite {V : Type u} (G : SimpleGraph V)
    (E : Set (Sym2 V)) (hBip : (G.deleteEdges E).Colorable 2)
    (S : Set V) (hS : ∀ u v, s(u, v) ∈ E → u ∈ S ∧ v ∈ S)
    (hCol : (G.induce S).Colorable 3) : G.Colorable 4 := by
  classical
  obtain ⟨bip⟩ := hBip
  obtain ⟨col⟩ := hCol
  let C : V → Fin 4 := fun v =>
    if hv : v ∈ S then extColor (bip v) (col ⟨v, hv⟩)
    else if bip v = 0 then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk C ?_⟩
  intro u v huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [C, hu, hv, ↓reduceDIte]
    exact extColor_ne_of_col_ne _ _ _ _ (col.valid huv)
  · have hnotE : s(u, v) ∉ E := fun hmem => hv (hS u v hmem).2
    have hbipAdj : (G.deleteEdges E).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnotE⟩
    simp only [C, hu, hv, ↓reduceDIte]
    exact extColor_ne_bip _ _ _ (bip.valid hbipAdj)
  · have hnotE : s(u, v) ∉ E := fun hmem => hu (hS u v hmem).1
    have hbipAdj : (G.deleteEdges E).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnotE⟩
    simp only [C, hu, hv, ↓reduceDIte]
    exact (extColor_ne_bip _ _ _ (bip.valid hbipAdj).symm).symm
  · have hnotE : s(u, v) ∉ E := fun hmem => hu (hS u v hmem).1
    have hbipAdj : (G.deleteEdges E).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnotE⟩
    have hne : bip u ≠ bip v := bip.valid hbipAdj
    simp only [C, hu, hv, ↓reduceDIte]
    have hfin : ∀ a b : Fin 2, a ≠ b →
        (if a = 0 then (0 : Fin 4) else 1) ≠ (if b = 0 then 0 else 1) := by decide
    exact hfin (bip u) (bip v) hne

end Erdos74Proof
