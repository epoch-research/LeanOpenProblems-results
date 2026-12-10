import FormalConjecturesUtil

/-!
# An obstruction to arbitrarily slow growth of edge-deletion distance

Let `witness n` be the least `i` for which `n ≤ 2 ^ (16 * (i+2)^3)`. This tends to
infinity. Nevertheless, if every `n`-vertex induced subgraph can be made bipartite
by deleting at most `witness n` edges, the whole graph is 4-colorable.

* `localCut`: at each scale `L`, a bounded finite obstruction tree either disproves
  a local deletion bound, or there is a *single* set of deletions that works on
  every vertex set of size at most `L`.
* `ballAt_BP`: if all sufficiently small vertex sets are bipartite, so is a union
  of balls of bounded radius about a bounded number of centers.
* `layer_color_finite`: use the accumulated endpoints of the deletion sets as
  centers of expanding balls. The new layer at each stage is bipartite, and
  distinct adjacent layers have opposite parities.
-/

open SimpleGraph Filter

namespace Erdos74.Obstruction

universe u
variable {V : Type u}

def Good (G : SimpleGraph V) (s : Set V) (c : V → Fin 2) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → c x ≠ c y

def BP (G : SimpleGraph V) (s : Set V) : Prop := ∃ c, Good G s c

def SmallBP (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ L → BP G (X : Set V)

lemma BP.subset {G : SimpleGraph V} {s t : Set V} (h : BP G t) (hst : s ⊆ t) : BP G s :=
  h.imp fun _ hc _ _ hx hy he ↦ hc (hst hx) (hst hy) he

noncomputable def pairs (X : Finset V) : Finset (Sym2 V) := by
  classical exact (X ×ˢ X).image fun q ↦ s(q.1, q.2)

lemma mem_pairs {x y : V} {X : Finset V} (hx : x ∈ X) (hy : y ∈ X) : s(x,y) ∈ pairs X := by
  classical exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩

lemma card_pairs (X : Finset V) : (pairs X).card ≤ X.card * X.card := by
  classical simpa [pairs] using (Finset.card_image_le (f := fun q : V × V ↦ s(q.1,q.2)) (s := X ×ˢ X))

lemma card_biUnion_bound {ι α : Type*} [DecidableEq α] (s : Finset ι) (k : ℕ) (t : ι → Finset α)
    (hk : ∀ i ∈ s, (t i).card ≤ k) : (s.biUnion t).card ≤ s.card * k := by
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hk).trans_eq (by simp))

def certSize (L : ℕ) : ℕ → ℕ
| 0 => L
| k+1 => L + L * L * certSize L k

lemma notSmall_of_noCut (G : SimpleGraph V) (L k : ℕ)
    (h : ¬ ∃ E : Finset (Sym2 V), E.card ≤ k ∧ SmallBP (G.deleteEdges (E : Set _)) L) :
    ¬ SmallBP G L := by
  intro hs
  apply h
  exact ⟨∅, by simp, by simpa using hs⟩

/-- If no `k` deletions work simultaneously on all sets of size at most `L`,
there is a bounded-size vertex set that is not bipartite after *any* `k` deletions. -/
lemma certificate (G : SimpleGraph V) (L k : ℕ)
    (h : ¬ ∃ E : Finset (Sym2 V), E.card ≤ k ∧ SmallBP (G.deleteEdges (E : Set _)) L) :
    ∃ X : Finset V, X.card ≤ certSize L k ∧ ∀ E : Finset (Sym2 V), E.card ≤ k →
      ¬ BP (G.deleteEdges (E : Set _)) (X : Set V) := by
  classical
  induction k generalizing G with
  | zero =>
    have hn := notSmall_of_noCut G L 0 h
    unfold SmallBP at hn
    push Not at hn
    obtain ⟨X,hX,hbad⟩ := hn
    refine ⟨X,hX,fun E hE ↦ ?_⟩
    have : E = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [this] using hbad
  | succ k ih =>
    have hn := notSmall_of_noCut G L (k+1) h
    unfold SmallBP at hn
    push Not at hn
    obtain ⟨C,hC,hbad⟩ := hn
    -- A successful deletion set must contain a pair from `C`. Branch over these
    -- choices, spending one deletion to pass to each child graph.
    have child (e : pairs C) : ∃ X : Finset V, X.card ≤ certSize L k ∧
        ∀ D : Finset (Sym2 V), D.card ≤ k →
          ¬ BP ((G.deleteEdges {e.val}).deleteEdges (D : Set _)) (X : Set V) := by
      apply ih
      rintro ⟨D,hD,hd⟩
      apply h
      refine ⟨insert e.val D, (Finset.card_insert_le ..).trans (by omega), ?_⟩
      simpa [deleteEdges_deleteEdges] using hd
    choose T cT badT using child
    let U := (pairs C).attach.biUnion T
    have cU : U.card ≤ L * L * certSize L k := by
      calc
        U.card ≤ (pairs C).attach.card * certSize L k := card_biUnion_bound _ _ _ fun e _ ↦ cT e
        _ ≤ _ := by rw [Finset.card_attach]; gcongr; exact (card_pairs C).trans (Nat.mul_le_mul hC hC)
    refine ⟨C ∪ U, (Finset.card_union_le ..).trans (Nat.add_le_add hC cU), ?_⟩
    intro E hE hbu
    obtain ⟨c,hc⟩ := hbu
    have hit : ∃ e ∈ pairs C, e ∈ E := by
      by_contra! no
      apply hbad
      use c
      intro x y hx hy hxy
      apply hc (Finset.mem_union_left U hx) (Finset.mem_union_left U hy)
      exact deleteEdges_adj.mpr ⟨hxy, no _ (mem_pairs hx hy)⟩
    obtain ⟨e,hep,hee⟩ := hit
    let e' : pairs C := ⟨e,hep⟩
    apply badT e' (E.erase e) (by rw [Finset.card_erase_of_mem hee]; omega)
    have heq : (G.deleteEdges {e}).deleteEdges (↑(E.erase e)) = G.deleteEdges ↑E := by
      rw [deleteEdges_deleteEdges]
      congr 1
      ext q
      by_cases he : q = e <;> simp [he, hee]
    change BP ((G.deleteEdges {e}).deleteEdges (↑(E.erase e))) ↑(T e')
    rw [heq]
    apply BP.subset (s := (T e' : Set V)) (t := ((C ∪ U : Finset V) : Set V)) ⟨c,hc⟩
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e',Finset.mem_attach _ _, hv⟩)

lemma localCut (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ X : Finset V, X.card ≤ certSize L k → ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      BP (G.deleteEdges (E : Set _)) (X : Set V)) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧ SmallBP (G.deleteEdges (E : Set _)) L := by
  by_contra no
  obtain ⟨X,hX,hb⟩ := certificate G L k no
  obtain ⟨E,hE,he⟩ := h X hX
  exact hb E hE he

noncomputable def ends (E : Finset (Sym2 V)) : Finset V := by classical exact E.biUnion Sym2.toFinset

lemma mem_ends {E : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ E) : x ∈ ends E := by
  classical exact Finset.mem_biUnion.mpr ⟨s(x,y),h,by simp⟩

lemma card_ends (E : Finset (Sym2 V)) : (ends E).card ≤ E.card * 2 := by
  classical exact card_biUnion_bound E 2 _ (fun q _ ↦ by rw [Sym2.card_toFinset]; split <;> decide)

def ballAt (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {x | ∃ a ∈ S, ∃ p : G.Walk x a, p.length ≤ r}

lemma center_mem_ballAt (G : SimpleGraph V) {S : Finset V} {a : V} (h : a ∈ S) (r : ℕ) : a ∈ ballAt G S r :=
  ⟨a,h,.nil, Nat.zero_le _⟩

lemma next_ballAt {G : SimpleGraph V} {x y : V} {S T : Finset V} {r : ℕ} (h : x ∈ ballAt G S r)
    (hst : S ⊆ T) (he : G.Adj x y) : y ∈ ballAt G T (r+1) := by
  obtain ⟨a,ha,p,hp⟩ := h
  exact ⟨a,hst ha,Walk.cons he.symm p,by simpa using Nat.add_le_add_right hp 1⟩

/-- If all deleted edges have their endpoints among the centers, walks to the
centers can simply stop when they first reach an endpoint of a deleted edge. -/
lemma ballAt_cut {G : SimpleGraph V} {E : Finset (Sym2 V)} {S : Finset V}
    (hends : ends E ⊆ S) {r : ℕ} : ballAt G S r ⊆ ballAt (G.deleteEdges ↑E) S r := by
  intro x ⟨a,ha,p,hp⟩
  suffices h : ∃ b ∈ S, ∃ q : (G.deleteEdges ↑E).Walk x b, q.length ≤ p.length by
    obtain ⟨b,hb,q,hq⟩ := h
    exact ⟨b,hb,q,hq.trans hp⟩
  clear hp
  induction p with
  | nil => exact ⟨_,ha,.nil,le_rfl⟩
  | @cons x y a he p ih =>
    by_cases h : s(x,y) ∈ E
    · exact ⟨x,hends (mem_ends h),.nil, Nat.zero_le _⟩
    · obtain ⟨b,hb,q,hq⟩ := ih ha
      exact ⟨b,hb,.cons (deleteEdges_adj.mpr ⟨he,h⟩) q, by simpa using Nat.add_le_add_right hq 1⟩

def stepBit : ℕ → Fin 2
  | 0 => 0
  | n+1 => stepBit n + 1

lemma color_step : ∀ (a b : Fin 2), a ≠ b → a = b + 1 := by decide

lemma walk_color {G : SimpleGraph V} {c : V → Fin 2} {S : Set V} (hc : Good G S c)
    {x y : V} (p : G.Walk x y) (hm : ∀ v ∈ p.support, v ∈ S) : c x = c y + stepBit p.length := by
  induction p with
  | nil => simp [stepBit]
  | @cons x z y he p ih =>
    have hx := hm x (by simp)
    have hm' : ∀ v ∈ p.support, v ∈ S := fun v h ↦ hm v (by simp [h])
    have hz := hm' z p.start_mem_support
    rw [color_step _ _ (hc hx hz he), ih hm']
    simp [stepBit, add_assoc]

/-- A cover by balls centered at a finite set S is bipartite once all sufficiently small vertex
sets are bipartite. Bound certificates by trying all colorings of the centers. -/
lemma ballAt_BP (G : SimpleGraph V) (S : Finset V) (r L : ℕ)
    (hs : SmallBP G L) (hb : 2^S.card * (2 * (r+1)) ≤ L) : BP G (ballAt G S r) := by
  classical
  let B := ballAt G S r
  have pick (v : B) : ∃ a : S, ∃ p : G.Walk v.val a.val, p.length ≤ r := by
    obtain ⟨a,ha,p,hp⟩ := v.2
    exact ⟨⟨a,ha⟩,p,hp⟩
  choose root path len using pick
  let C := S → Fin 2
  let pred (q : C) (v : V) : Fin 2 := if hv : v ∈ B then q (root ⟨v,hv⟩) + stepBit (path ⟨v,hv⟩).length else 0
  by_contra no
  have bad (q : C) : ∃ x y : B, G.Adj x.val y.val ∧ pred q x.val = pred q y.val := by
    by_contra! hn
    apply no
    exact ⟨pred q, fun {x y} hx hy he ↦ hn ⟨x,hx⟩ ⟨y,hy⟩ he⟩
  choose x y adj eq using bad
  let T (q : C) := (path (x q)).support.toFinset ∪ (path (y q)).support.toFinset
  let X : Finset V := Finset.univ.biUnion T
  have ct (v : B) : (path v).support.toFinset.card ≤ r+1 :=
    (List.toFinset_card_le _).trans ((path v).length_support ▸ Nat.add_le_add_right (len v) 1)
  have hX : X.card ≤ L := by
    apply le_trans ?_ hb
    calc
      X.card ≤ (Finset.univ : Finset C).card * (2*(r+1)) :=
        card_biUnion_bound _ _ T fun q _ ↦ (Finset.card_union_le ..).trans (by have := ct (x q); have := ct (y q); omega)
      _ = _ := by simp [C]
  obtain ⟨c,hc⟩ := hs X hX
  let q : C := fun a ↦ c a.val
  have mx (v : V) (h : v ∈ (path (x q)).support) : v ∈ X :=
    Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_union_left _ (List.mem_toFinset.mpr h)⟩
  have my (v : V) (h : v ∈ (path (y q)).support) : v ∈ X :=
    Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_union_right _ (List.mem_toFinset.mpr h)⟩
  have same := eq q
  simp only [pred, dif_pos (x q).property, dif_pos (y q).property, q] at same
  exact hc (mx _ (path (x q)).start_mem_support) (my _ (path (y q)).start_mem_support) (adj q)
    ((walk_color hc _ mx).trans (same.trans (walk_color hc _ my).symm))

def sitesBound (i : ℕ) := (i+1) * (i*2) + i

def localSize (i : ℕ) := 2^(sitesBound (i+1)) * (2*((i+1)+1))

def limit (i : ℕ) := 2 ^ (16 * (i+2)^3)

lemma limit_self (i : ℕ) : i ≤ limit i := by
  apply i.lt_two_pow_self.le.trans
  apply Nat.pow_le_pow_right (by decide)
  ring_nf
  omega

lemma certSize_pow (L a k : ℕ) (h : L ≤ 2^a) : certSize L k ≤ 2^((2*a+1)*(k+1)) := by
  induction k with
  | zero => exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | succ k ih =>
    let A := 2*a + (2*a+1)*(k+1)
    have hu : L*L*certSize L k ≤ 2^A := by
      calc
        _ ≤ 2^a*2^a*2^((2*a+1)*(k+1)) := Nat.mul_le_mul (Nat.mul_le_mul h h) ih
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; dsimp [A]; ring
    have ha : a ≤ A := by dsimp [A]; omega
    calc
      certSize L (k+1) = L+L*L*certSize L k := rfl
      _ ≤ 2^A + 2^A := Nat.add_le_add (h.trans (Nat.pow_le_pow_right (by decide) ha)) hu
      _ = 2^(A+1) := by rw [pow_succ]; omega
      _ = _ := by congr 1; dsimp [A]; ring

lemma cert_le_limit (i : ℕ) : certSize (localSize i) i ≤ limit i := by
  let a := sitesBound (i+1)+2*((i+1)+1)
  have hl : localSize i ≤ 2^a := by
    dsimp [a,localSize]
    rw [pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  apply (certSize_pow _ a _ hl).trans
  apply Nat.pow_le_pow_right (by decide)
  dsimp [a,sitesBound]
  ring_nf
  omega

def witness (n : ℕ) := Nat.find (show ∃ i, n ≤ limit i from ⟨n,limit_self n⟩)

lemma witness_le {n i : ℕ} (h : n ≤ limit i) : witness n ≤ i := Nat.find_min' _ h

lemma le_limit_witness (n : ℕ) : n ≤ limit (witness n) :=
  Nat.find_spec (p := fun i ↦ n ≤ limit i) ⟨n,limit_self n⟩

lemma tends_witness : Tendsto witness atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨(Finset.range k).sup limit + 1, ?_⟩
  intro n hn
  by_contra! h
  have hle := Finset.le_sup (f := limit) (Finset.mem_range.mpr h)
  have := le_limit_witness n
  omega

lemma layer_color_finite (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hE : ∀ i, (E i).card ≤ i) (ht : ∀ i, SmallBP (G.deleteEdges ↑(E i)) (localSize i))
    (X : Finset V) : ∃ f : X → Fin 4, ∀ x y : X, G.Adj x.val y.val → f x ≠ f y := by
  classical
  -- Add `X` as centers once the budget is large enough; every vertex we have to
  -- color will then have a first layer, even if it is far from all deleted edges.
  let T (n : ℕ) := if X.card ≤ n then X else ∅
  have ct (n : ℕ) : (T n).card ≤ n := by by_cases h : X.card ≤ n <;> simp [T,h]
  have mt (n : ℕ) : T n ⊆ T (n+1) := by
    by_cases h : X.card ≤ n
    · simp [T, h, Nat.le_succ_of_le h]
    · simp [T,h]
  let S (n : ℕ) := (Finset.range (n+1)).biUnion (fun i ↦ ends (E i)) ∪ T n
  have cs (n : ℕ) : (S n).card ≤ sitesBound n := by
    refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ (ct n))
    apply (card_biUnion_bound _ (n*2) _ ?_).trans_eq (by simp)
    intro i hi
    exact (card_ends _).trans (Nat.mul_le_mul_right 2 ((hE i).trans (by simpa using hi)))
  have es (n : ℕ) : ends (E n) ⊆ S n := fun _ hv ↦ Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨n,by simp,hv⟩)
  have sm (n : ℕ) : S n ⊆ S (n+1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)),he⟩)
    · exact Finset.mem_union_right _ (mt n h)
  let B (n : ℕ) := ballAt G (S n) n
  let D (n : ℕ) : Set V := {v | v ∈ B n ∧ ∀ i < n, v ∉ B i}
  have good (n : ℕ) : BP G (D n) := by
    cases n with
    | zero =>
      have sz : S 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (cs 0))
      refine ⟨fun _ ↦ 0,fun {x y} hx _ _ ↦ ?_⟩
      obtain ⟨a,ha,-⟩ := hx.1
      simp [sz] at ha
    | succ n =>
      have hbnd : 2^(S (n+1)).card * (2*((n+1)+1)) ≤ localSize n := by
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (cs _))
      obtain ⟨c,hc⟩ := ballAt_BP _ (S (n+1)) (n+1) (localSize n) (ht n) hbnd
      have cover : B (n+1) ⊆ ballAt (G.deleteEdges ↑(E n)) (S (n+1)) (n+1) :=
        ballAt_cut (fun _ hx ↦ sm n (es n hx))
      refine ⟨c, fun {x y} hx hy he ↦ hc (cover hx.1) (cover hy.1) (deleteEdges_adj.mpr ⟨he,?_⟩)⟩
      intro h
      exact hx.2 n (Nat.lt_succ_self _) (center_mem_ballAt G (es n (mem_ends h)) n)
  -- An edge changes the first layer index by at most one. Two bits (the parity
  -- of the index and the bipartite color inside the layer) therefore suffice.
  choose col hcol using good
  have hit (v : X) : ∃ n, v.val ∈ B n :=
    ⟨X.card,center_mem_ballAt _ (Finset.mem_union_right _ (show v.val ∈ T X.card by simp [T])) _⟩
  let layer (v : X) := Nat.find (hit v)
  have layer_mem (v : X) : v.val ∈ D (layer v) := ⟨Nat.find_spec (hit v), fun _ ↦ Nat.find_min (hit v)⟩
  have near {v w : X} (he : G.Adj v.val w.val) : layer w ≤ layer v + 1 :=
    Nat.find_min' (hit w) (next_ballAt (layer_mem v).1 (sm _) he)
  let parity (n : ℕ) : Fin 2 := ⟨n%2,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun v ↦ finProdFinEquiv (parity (layer v), col (layer v) v.val), ?_⟩
  intro v w he hcolor
  have heq := finProdFinEquiv.injective hcolor
  have hmod : layer v % 2 = layer w % 2 := congrArg Fin.val (congrArg Prod.fst heq)
  have same : layer v = layer w := by have := near he; have := near he.symm; omega
  have hcol2 : col (layer v) v.val = col (layer w) w.val := congrArg Prod.snd heq
  exact hcol (layer v) (layer_mem v) (same ▸ layer_mem w) he (same ▸ hcol2)

lemma fourColor (G : SimpleGraph V)
    (hb : ∀ X : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ witness X.card ∧
      BP (G.deleteEdges (E : Set _)) (X : Set V)) : G.Colorable 4 := by
  classical
  have cuts (k : ℕ) : ∃ E : Finset (Sym2 V), E.card ≤ k ∧ SmallBP (G.deleteEdges (E : Set _)) (localSize k) := by
    apply localCut
    intro X hX
    obtain ⟨E,he,hb⟩ := hb X
    exact ⟨E,he.trans (witness_le (hX.trans (cert_le_limit k))),hb⟩
  choose E cE tE using cuts
  apply nonempty_hom_of_forall_finite_subgraph_hom (F := completeGraph (Fin 4))
  intro A hf
  apply Classical.choice
  obtain ⟨f,hh⟩ := layer_color_finite G E cE tE hf.toFinset
  exact ⟨Coloring.mk (fun v ↦ f ⟨v.val,hf.mem_toFinset.mpr v.property⟩) (fun he ↦ hh _ _ (A.adj_sub he))⟩

end Erdos74.Obstruction
