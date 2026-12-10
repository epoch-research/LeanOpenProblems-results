import FormalConjecturesUtil

/-! # Extraction of a compatible path-lift inside a two-apex window

Color-coding separates all coordinate roles of walks. Greedy packing removes
repeated middles of different lifted paths and multiple realizations of an
ordered pair of ports. The loss is bounded in terms of the length and the
allowed multiplicity of shorter subpaths only.
-/

open Fintype Finset Function SimpleGraph

namespace Erdos571.Window

/- ## Counting colorings with prescribed roles -/

open Classical in
private theorem card_colorings_le {V I : Type*} [Fintype V] [Fintype I]
    (f : I → V) (hf : Injective f) :
    Fintype.card (V → I) ≤ (Fintype.card I)^(Fintype.card I) *
      (univ.filter fun c : V → I => ∀ i, c (f i) = i).card := by
  classical
  let C := {c : V → I // ∀ i, c (f i) = i}
  let F (c : V → I) : (I → I) × C :=
    (c ∘ f, ⟨extend f id c, fun i => hf.extend_apply id c i⟩)
  have hFi : Injective F := by
    intro c c' h
    funext v
    by_cases h' : ∃ i, f i = v
    · obtain ⟨i, rfl⟩ := h'
      exact congrArg (fun z => (z : (I → I) × C).1 i) h
    · simpa [F, Function.extend_apply' _ _ _ h'] using
        congrArg (fun z => ((z : (I → I) × C).2.val v)) h
  simpa [C, Fintype.card_subtype] using Fintype.card_le_of_injective F hFi

open Classical in
/-- Canonically color the positions of a positive fraction of a family of
injective tuples. -/
theorem color_separate {V I P : Type*} [Fintype V] [Fintype I] [Nonempty I]
    (T : Finset P) (v : P → I → V) (h : ∀ t ∈ T, Injective (v t)) :
    ∃ c : V → I, T.card ≤ (Fintype.card I)^(Fintype.card I) *
      (T.filter fun t => ∀ i, c (v t i) = i).card := by
  classical
  let R (t : P) (c : V → I) := ∀ i, c (v t i) = i
  obtain ⟨c, hc, hmax⟩ := exists_max_image (univ : Finset (V → I))
    (fun z => (T.filter (R · z)).card) univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_right (c := Fintype.card (V → I)) ?_ Fintype.card_pos⟩
  calc
    _ = ∑ _ ∈ T, Fintype.card (V → I) := by simp
    _ ≤ ∑ t ∈ T, (Fintype.card I) ^ (Fintype.card I) * (univ.filter (R t)).card :=
      sum_le_sum fun t ht => card_colorings_le _ (h t ht)
    _ = (Fintype.card I) ^ (Fintype.card I) * ∑ z : V → I, (T.filter (R · z)).card := by
      rw [← mul_sum]
      congr 1
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ (Fintype.card I) ^ (Fintype.card I) * ∑ _ : V → I, (T.filter (R · c)).card := by
      exact Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = _ := by simp [R]; ring

/-- An inclusion-maximal family contains a representative for every element up
to its conflict neighborhood. -/
theorem exists_packed {P : Type*} (T : Finset P) (R : P → P → Prop)
    [DecidableRel R] {N : ℕ} (hrefl : ∀ p ∈ T, R p p)
    (hsymm : ∀ p ∈ T, ∀ q ∈ T, R p q → R q p)
    (hN : ∀ p ∈ T, (T.filter (R p)).card ≤ N) :
    ∃ S ⊆ T, (S : Set P).Pairwise (fun p q => ¬ R p q) ∧ T.card ≤ S.card * N := by
  classical
  let choices := T.powerset.filter fun S : Finset P => (S : Set P).Pairwise (fun p q => ¬R p q)
  obtain ⟨S, hS, hmax⟩ := exists_max_image choices card ⟨∅, by simp [choices]⟩
  have hST := mem_powerset.mp (mem_filter.mp hS).1
  have hSS := (mem_filter.mp hS).2
  refine ⟨S, hST, hSS, ?_⟩
  have hcov : T ⊆ S.biUnion (fun p => T.filter (R p)) := by
    intro q hq
    by_contra hn
    have hr (p : P) (hp : p ∈ S) : ¬R p q := fun hpq => hn <| mem_biUnion.mpr
      ⟨p, hp, mem_filter.mpr ⟨hq, hpq⟩⟩
    have hqS : q ∉ S := fun h => hr q h (hrefl q hq)
    have hchoice : insert q S ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq hST), ?_⟩
      rw [coe_insert, Set.pairwise_insert]
      exact ⟨hSS, fun p hp _ => ⟨fun h => hr p hp (hsymm q hq p (hST hp) h), hr p hp⟩⟩
    have hb := hmax (insert q S) hchoice
    simp [hqS] at hb
  exact (card_le_card hcov).trans <| card_biUnion_le_card_mul _ _ _ (fun p hp => hN p (hST hp))

/- ## Tuples for graph walks -/

variable {V : Type*}

abbrev Path (G : SimpleGraph V) (s : ℕ) (x y : V) :=
  {p : Fin (s+1) → V // p 0 = x ∧ p (Fin.last s) = y ∧
    ∀ i : Fin s, G.Adj (p i.castSucc) (p i.succ)}

/-- Natural-number indexing from `0` to the length, inclusive. -/
def atStep {G : SimpleGraph V} {d : ℕ} {a b : V} (p : Path G d a b)
    (i : ℕ) (h : i ≤ d) : V := p.val ⟨i, Nat.lt_succ_iff.mpr h⟩

@[simp] theorem atStep_zero {G : SimpleGraph V} {d : ℕ} {a b : V} (p : Path G d a b) :
    atStep p 0 (Nat.zero_le _) = a := p.property.1

@[simp] theorem atStep_last {G : SimpleGraph V} {d : ℕ} {a b : V} (p : Path G d a b) :
    atStep p d le_rfl = b := p.property.2.1

/-- Select any contiguous segment with prescribed endpoints. -/
def segment {G : SimpleGraph V} {d : ℕ} {a b : V} (p : Path G d a b)
    (i l : ℕ) (hil : i+l ≤ d) {x y : V}
    (hx : atStep p i (by omega) = x) (hy : atStep p (i+l) hil = y) : Path G l x y :=
  ⟨fun j => atStep p (i+j.val) (by omega), by simpa using hx,
   by simpa using hy, fun j => p.property.2.2 ⟨i+j.val, by omega⟩⟩

@[simp] theorem segment_val {G : SimpleGraph V} {d : ℕ} {a b : V} (p : Path G d a b)
    (i l : ℕ) (hil : i+l ≤ d) {x y : V} (hx hy) (j : Fin (l+1)) :
    (segment p i l hil (x := x) (y := y) hx hy).val j = atStep p (i+j.val) (by omega) := rfl

/-- First neighbor of the left apex. -/
def left {G : SimpleGraph V} {s : ℕ} {a b : V} (p : Path G (s+2) a b) : V := atStep p 1 (by omega)

/-- Last neighbor of the right apex. -/
def right {G : SimpleGraph V} {s : ℕ} {a b : V} (p : Path G (s+2) a b) : V := atStep p (1+s) (by omega)

def innerPath {G : SimpleGraph V} {s : ℕ} {a b : V} (p : Path G (s+2) a b) :
    Path G s (left p) (right p) := segment p 1 s (by omega) rfl rfl

open Classical in
/-- Multiplicity bound for all contiguous nonempty segments of length at most `s`. -/
def Light [Fintype V] {G : SimpleGraph V} {s : ℕ} {a b : V}
    (L : ℕ) (p : Path G (s+2) a b) : Prop :=
  ∀ i l (h : i+l ≤ s+2), 0 < l → l ≤ s →
    Fintype.card (Path G l (atStep p i (by omega)) (atStep p (i+l) h)) ≤ L

variable [Fintype V]

omit [Fintype V] in
private theorem ext_atStep {G : SimpleGraph V} {d : ℕ} {a b : V} {p q : Path G d a b}
    (h : ∀ i (hi : i ≤ d), atStep p i hi = atStep q i hi) : p = q := by
  apply Subtype.ext
  funext i
  exact h i.val (by omega)

open Classical in
private theorem fiber_inner_le {G : SimpleGraph V} {s : ℕ} {a b : V}
    (T : Finset (Path G (s+2) a b)) (L : ℕ)
    (p : Path G (s+2) a b) (hp : Light L p) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ s) :
    (T.filter fun q => atStep q i (by omega) = atStep p i (by omega)).card ≤ L^2 := by
  classical
  let w := atStep p i (by omega)
  let F := T.filter fun q => atStep q i (by omega) = w
  let k := s+2-i
  have hk : i+k = s+2 := by dsimp [k]; omega
  let u (q : F) : Path G i a w := segment q.val 0 i (by omega) (by simp)
    (by simpa using (mem_filter.mp q.property).2)
  let v (q : F) : Path G k w b := segment q.val i k hk.le ((mem_filter.mp q.property).2)
    (by simp [hk])
  have hinj : Injective fun q : F => (u q, v q) := by
    intro q q' hqq
    apply Subtype.ext
    apply ext_atStep
    intro j hj
    by_cases hji : j ≤ i
    · have he := congrArg (fun p : Path G i a w × Path G k w b => p.1.val ⟨j, by omega⟩) hqq
      simpa [u] using he
    · have hjj : i+(j-i)=j := by omega
      have he := congrArg (fun p : Path G i a w × Path G k w b => p.2.val ⟨j-i, by omega⟩) hqq
      simpa [v, hjj] using he
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_coe] at hcard
  have h1 : Fintype.card (Path G i a w) ≤ L := by
    simpa [w] using hp 0 i (by omega) (by omega) hi'
  have h2 : Fintype.card (Path G k w b) ≤ L := by
    simpa [w, hk] using hp i k hk.le (by omega) (by omega)
  exact hcard.trans (by simpa [pow_two] using Nat.mul_le_mul h1 h2)

open Classical in
private theorem fiber_ports_le {G : SimpleGraph V} {s : ℕ} (hs : 0 < s) {a b : V}
    (T : Finset (Path G (s+2) a b)) (L : ℕ) (p : Path G (s+2) a b) (hp : Light L p) :
    (T.filter fun q => left q = left p ∧ right q = right p).card ≤ L := by
  classical
  let F := T.filter fun q => left q = left p ∧ right q = right p
  let u (q : F) : Path G s (left p) (right p) := segment q.val 1 s (by omega)
    (mem_filter.mp q.property).2.1 (mem_filter.mp q.property).2.2
  have hinj : Injective u := by
    intro q q' hqq
    apply Subtype.ext
    apply ext_atStep
    intro j hj
    rcases Nat.eq_zero_or_pos j with h|h
    · simp [h]
    by_cases ht : j = s+2
    · subst j; simp
    · have hh : 1+(j-1)=j := by omega
      have he := congrArg (fun p : Path G s (left p) (right p) => p.val ⟨j-1, by omega⟩) hqq
      change atStep q.val (1+(j-1)) (by omega) = atStep q'.val (1+(j-1)) (by omega) at he
      simpa [hh] using he
  have hcard := Fintype.card_le_of_injective u hinj
  rw [Fintype.card_coe] at hcard
  refine hcard.trans ?_
  exact hp 1 s (by omega) hs le_rfl

/-- The combinatorial loss incurred by role coloring and packing. -/
def loss (s L : ℕ) : ℕ := (s+3)^(s+3) * (L + (s+3) * L^2)

/-- Compatibility data for a family of `s+2` walks from `a` to `b`. Their
middle `s`-edge subpaths represent distinct edges and can be used concurrently.
-/
structure Compatible {G : SimpleGraph V} {s : ℕ} {a b : V}
    (S : Finset (Path G (s+2) a b)) : Prop where
  role : ∀ p ∈ S, ∀ q ∈ S, ∀ i j : Fin (s+3), p.val i = q.val j → i = j
  portPair : Set.InjOn (fun p : Path G (s+2) a b => (left p, right p)) (S : Set _)
  middle : ∀ i (_hl : 2 ≤ i) (hr : i ≤ s),
    Set.InjOn (fun p : Path G (s+2) a b => atStep p i (by omega)) (S : Set _)

open Classical in
theorem extract {G : SimpleGraph V} {s : ℕ} (hs : 0 < s) {a b : V}
    (T : Finset (Path G (s+2) a b)) (L : ℕ)
    (hinj : ∀ p ∈ T, Injective p.val) (hlight : ∀ p ∈ T, Light L p) :
    ∃ S ⊆ T, Compatible S ∧ T.card ≤ loss s L * S.card := by
  classical
  obtain ⟨c, hc⟩ := color_separate T (fun p => p.val) hinj
  let W := T.filter fun p => ∀ i, c (p.val i) = i
  have hW : T.card ≤ (s+3)^(s+3) * W.card := by convert! hc using 1; rw [Fintype.card_fin]; congr 2; ext; simp [W]
  let pt (p : Path G (s+2) a b) := (left p, right p)
  let conflict (p q : Path G (s+2) a b) := pt p = pt q ∨
    ∃ i : Fin (s+3), 2 ≤ i.val ∧ i.val ≤ s ∧ p.val i = q.val i
  have hN (p : Path G (s+2) a b) (hpW : p ∈ W) :
      (W.filter (conflict p)).card ≤ L + (s+3)*L^2 := by
    have hpT := (mem_filter.mp hpW).1
    let E := W.filter fun q => left q = left p ∧ right q = right p
    let F (i : Fin (s+3)) := if 2 ≤ i.val ∧ i.val ≤ s then
      W.filter fun q => q.val i = p.val i else ∅
    have hEF : W.filter (conflict p) ⊆ E ∪ univ.biUnion F := by
      intro q hq
      obtain ⟨hqW, he | ⟨i, hil, hir, hi⟩⟩ := mem_filter.mp hq
      · exact mem_union_left _ (mem_filter.mpr ⟨hqW, Prod.mk.inj he.symm⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩)
        simpa [F, hil, hir, hi] using hqW
    have hF (i : Fin (s+3)) : (F i).card ≤ L^2 := by
      by_cases hh : 2 ≤ i.val ∧ i.val ≤ s
      · rw [show F i = W.filter (fun q => q.val i = p.val i) by simp [F,hh]]
        exact fiber_inner_le W L p (hlight _ hpT) i.val hh.1 hh.2
      · simp [F,hh]
    calc
      _ ≤ (E ∪ univ.biUnion F).card := card_le_card hEF
      _ ≤ E.card + (univ.biUnion F).card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add (fiber_ports_le hs W L p (hlight _ hpT)) (by
        simpa using card_biUnion_le_card_mul univ F (L^2) (fun i _ => hF i))
  obtain ⟨S, hSW, hS, hcard⟩ := exists_packed W conflict (fun p _ => Or.inl rfl)
    (fun p _ q _ h => h.elim (fun he => Or.inl he.symm)
      (fun ⟨i,hl,hr,hi⟩ => Or.inr ⟨i,hl,hr,hi.symm⟩)) hN
  refine ⟨S, hSW.trans (filter_subset ..), ?_, hW.trans ?_⟩
  · constructor
    · intro p hp q hq i j hij
      calc
        i = c (p.val i) := ((mem_filter.mp (hSW hp)).2 i).symm
        _ = c (q.val j) := congrArg c hij
        _ = j := (mem_filter.mp (hSW hq)).2 j
    · intro p hp q hq he
      exact Classical.byContradiction fun hn => hS hp hq hn (.inl he)
    · intro i hl hr p hp q hq he
      exact Classical.byContradiction fun hn => hS hp hq hn (.inr ⟨⟨i,by omega⟩,hl,hr,he⟩)
  · dsimp [loss]
    calc
      _ ≤ (s+3)^(s+3) * (S.card * (L+(s+3)*L^2)) := Nat.mul_le_mul_left _ hcard
      _ = _ := by ring

end Erdos571.Window
