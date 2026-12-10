import Submission.WirePolarity
import Submission.EdgeDetour

/-! # The seven-star-wire graph and its marked flag

The two endpoint stars each have a marked baseline leaf and seven numbered leaves;
all interior stars have a marked baseline leaf and three numbered leaves. Only the
endpoint stars are shared. A wire matches its four tracks at every interface.
-/

namespace Erdos713.WireGraph

open SimpleGraph WirePolarity
open scoped Sym2

/-- `none` is the center, `some none` the marked baseline, `some (some a)` leaf `a`. -/
abbrev Slot (m : ℕ) := Option (Option (Fin m))

/-- The index of the last interior layer, starting at zero. -/
def span (j : Fin 7) : ℕ := if j.val < 6 then 7993999 else 3997

/-- Six long wires with 7994000 interior layers, one with 3998. -/
abbrev numInternal (j : Fin 7) := span j + 1

abbrev V := (Bool × Slot 7) ⊕ (Σ j : Fin 7, Fin (numInternal j) × Slot 3)

def endpoint (b : Bool) (s : Slot 7) : V := .inl (b, s)

def inner (j : Fin 7) (i : Fin (numInternal j)) (s : Slot 3) : V := .inr ⟨j, i, s⟩

/-- Six secant selectors followed by the terminal selector `XYZ`. -/
def selector : Fin 7 → (Fin 3 ↪ Fin 7) := Fin.lastCases terminal secants

@[simp] theorem selector_castSucc (j : Fin 6) : selector j.castSucc = secants j :=
  Fin.lastCases_castSucc ..

@[simp] theorem selector_last : selector (Fin.last 6) = terminal := Fin.lastCases_last ..

/-- Lift the leaf selector, keeping the baseline. -/
def track (j : Fin 7) (a : Option (Fin 3)) : Option (Fin 7) := a.map (selector j)

/-- The five kinds of named oriented edges, before taking symmetric closure. -/
inductive Named : V → V → Prop where
  | endSpoke (b : Bool) (a : Option (Fin 7)) : Named (endpoint b none) (endpoint b (some a))
  | inSpoke (j : Fin 7) (i : Fin (numInternal j)) (a : Option (Fin 3)) :
      Named (inner j i none) (inner j i (some a))
  | enter (j : Fin 7) (a : Option (Fin 3)) :
      Named (endpoint false (some (track j a))) (inner j 0 (some a))
  | next (j : Fin 7) (i : Fin (span j)) (a : Option (Fin 3)) :
      Named (inner j i.castSucc (some a)) (inner j i.succ (some a))
  | exit (j : Fin 7) (a : Option (Fin 3)) :
      Named (inner j (Fin.last (span j)) (some a)) (endpoint true (some (track j a)))

/-- A layer parity, reversed for all leaves of its star. -/
def shade {m : ℕ} (i : ℕ) (s : Slot m) : Fin 2 :=
  ⟨(i + (if s.isSome then 1 else 0)) % 2, Nat.mod_lt _ (by decide)⟩

/-- Endpoint centers have colors zero and one. Interior layer `i` starts at distance `i+1`. -/
def color : V → Fin 2
  | .inl (b, s) => shade b.toNat s
  | .inr ⟨_, i, s⟩ => shade (i.val + 1) s

private theorem span_odd (j : Fin 7) : span j % 2 = 1 := by
  unfold span; split <;> decide

theorem Named.color_ne {u v : V} (h : Named u v) : color u ≠ color v := by
  intro he
  have he := congrArg Fin.val he
  cases h with
  | endSpoke => simp [endpoint, color, shade] at he; omega
  | inSpoke => simp [inner, color, shade] at he; omega
  | enter => simp [endpoint, inner, color, shade] at he
  | next => simp [inner, color, shade] at he; omega
  | exit j a => have := span_odd j; simp [endpoint, inner, color, shade] at he; omega

/-- The actual simple graph: exactly the star spokes and the consecutive matched links. -/
def L : SimpleGraph V where
  Adj u v := Named u v ∨ Named v u
  symm.symm _ _ := Or.symm
  loopless := ⟨fun _ h => (h.elim id id).color_ne rfl⟩

theorem Named.adj {u v : V} (h : Named u v) : L.Adj u v := Or.inl h

theorem color_ne {u v : V} (h : L.Adj u v) : color u ≠ color v :=
  h.elim Named.color_ne (fun e => e.color_ne.symm)

theorem bip_L : L.IsBipartite := ⟨Coloring.mk color color_ne⟩

/-- Endpoints of the last `Z` link on the short terminal wire. -/
def src : V := inner (Fin.last 6) (Fin.last (span (Fin.last 6))) (some (some 2))

def dst : V := endpoint true (some (track (Fin.last 6) (some 2)))

def e : Sym2 V := s(src, dst)

theorem src_adj_dst : L.Adj src dst := (Named.exit (Fin.last 6) (some 2)).adj

/-- Literal single-edge deletion, not deletion of an entire matching. -/
def del : SimpleGraph V := L.deleteEdges {e}

theorem del_adj {u v : V} : del.Adj u v ↔ L.Adj u v ∧ s(u,v) ≠ e := by
  simp [del]

theorem del_endSpoke (b : Bool) (a : Option (Fin 7)) :
    del.Adj (endpoint b none) (endpoint b (some a)) := by
  apply del_adj.mpr ⟨(Named.endSpoke b a).adj, ?_⟩
  simp [e, src, dst, endpoint, inner]

theorem del_inSpoke (j : Fin 7) (i : Fin (numInternal j)) (a : Option (Fin 3)) :
    del.Adj (inner j i none) (inner j i (some a)) := by
  apply del_adj.mpr ⟨(Named.inSpoke j i a).adj, ?_⟩
  simp [e, src, dst, endpoint, inner]

theorem del_enter (j : Fin 7) (a : Option (Fin 3)) :
    del.Adj (endpoint false (some (track j a))) (inner j 0 (some a)) := by
  apply del_adj.mpr ⟨(Named.enter j a).adj, ?_⟩
  simp [e, src, dst, endpoint, inner]

theorem del_next (j : Fin 7) (i : Fin (span j)) (a : Option (Fin 3)) :
    del.Adj (inner j i.castSucc (some a)) (inner j i.succ (some a)) := by
  apply del_adj.mpr ⟨(Named.next j i a).adj, ?_⟩
  simp [e, src, dst, endpoint, inner]

theorem del_exit (j : Fin 7) (a : Option (Fin 3)) (h : j ≠ Fin.last 6 ∨ a ≠ some 2) :
    del.Adj (inner j (Fin.last (span j)) (some a)) (endpoint true (some (track j a))) := by
  apply del_adj.mpr ⟨(Named.exit j a).adj, ?_⟩
  intro hh
  rcases Sym2.eq_iff.mp hh with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · have he := Sum.inr.inj h₁
    obtain rfl : j = Fin.last 6 := congrArg Sigma.fst he
    have hp := eq_of_heq (Sigma.mk.inj he).2
    have ha : a = some 2 := Option.some.inj (congrArg Prod.snd hp)
    exact h.elim (· rfl) (· ha)
  · cases h₁

/-- Every vertex already has a neighbor via a *retained spoke*. -/
theorem no_isolate_del (v : V) : ∃ w, del.Adj v w := by
  rcases v with ⟨b, _ | a⟩ | ⟨j, i, _ | a⟩
  · exact ⟨_, del_endSpoke b none⟩
  · exact ⟨_, (del_endSpoke b a).symm⟩
  · exact ⟨_, del_inSpoke j i none⟩
  · exact ⟨_, (del_inSpoke j i a).symm⟩

theorem no_isolate_L (v : V) : ∃ w, L.Adj v w :=
  (no_isolate_del v).imp (fun _ h => (del_adj.mp h).1)

/-- Count the layers symbolically, without enumerating the vertex type. -/
theorem card_V : Fintype.card V = 239840008 := by
  simp only [V, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  rw [Fin.sum_univ_castSucc]
  simp [numInternal, span]

open scoped Classical in
private theorem two_edges_of_fork {W : Type*} [Fintype W] {G : SimpleGraph W}
    {u v w : W} (hv : G.Adj u v) (hw : G.Adj u w) (hne : v ≠ w) : 2 ≤ G.edgeFinset.card := by
  classical
  have he : s(u,v) ≠ s(u,w) := fun e => (Sym2.eq_iff.mp e).elim (fun h => hne h.2) (fun h => hw.ne h.1)
  have sub : ({s(u,v), s(u,w)} : Finset (Sym2 W)) ⊆ G.edgeFinset := by
    intro e h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact mem_edgeFinset.mpr hv
    · exact (Finset.mem_singleton.mp h) ▸ mem_edgeFinset.mpr hw
  simpa [he] using Finset.card_le_card sub

open scoped Classical in
theorem two_edges_L : 2 ≤ L.edgeFinset.card :=
  two_edges_of_fork (Named.endSpoke false none).adj (Named.endSpoke false (some 0)).adj
    (by simp [endpoint])

/-- Construct a copy by assigning distinct roles and checking only the named directions. -/
def copyL {W : Type*} {G : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ {u v}, Named u v → G.Adj (f u) (f v)) : L.Copy G :=
  ⟨⟨f, fun h => h.elim hf (fun e => (hf e).symm)⟩, f.injective⟩

/-- Construct a copy of `del` from its named directions, excluding only `e`. -/
def copyDel {W : Type*} {G : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ {u v}, Named u v → s(u,v) ≠ e → G.Adj (f u) (f v)) : del.Copy G := by
  refine ⟨⟨f, ?_⟩, f.injective⟩
  intro u v h
  obtain ⟨h, he⟩ := del_adj.mp h
  rcases h with h | h
  · exact hf h he
  · exact (hf h ((Sym2.eq_swap ..) ▸ he)).symm

/- ## From literal graph edges to star transport -/

variable {K : Type*} [Field K]

private theorem endpoint_inj (b : Bool) : Function.Injective (endpoint b) :=
  fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

private theorem inner_inj (j : Fin 7) (i : Fin (numInternal j)) : Function.Injective (inner j i) :=
  fun _ _ h => congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)

/-- Construct a polarity star from its slot map, checking only its spoke flags. -/
private def realizedStar {m : ℕ} (g : Slot m → K × K) (hg : Function.Injective g)
    (h : ∀ t, Flag (g none) (g (some t))) : Star K (Fin m) where
  center := g none
  basePt := g (some none)
  pt a := g (some (some a))
  base_flag := h none
  star_flag a := h (some a)
  distinct _ _ e := Option.some.inj (Option.some.inj (hg e))
  nonbase _ e := by cases Option.some.inj (hg e)

open WirePolarity.Star

private theorem wire_trans {S T U : Star K (Fin 3)} (h : Wire S T) (g : Wire T U) : Wire S U := by
  induction g with
  | refl => exact h
  | snoc p s ih => exact ih.snoc s

/-- Any injective realization of the retained *actual graph* flags in characteristic two
forces the missing `src`–`dst` flag. The field need not be finite. -/
theorem flag_closure [CharP K 2] (f : V → K × K) (inj : Function.Injective f)
    (hf : ∀ {u v}, del.Adj u v → Flag (f u) (f v)) : Flag (f src) (f dst) := by
  let S (b : Bool) : Star K (Fin 7) := realizedStar (f ∘ endpoint b) (inj.comp (endpoint_inj b))
    (fun a => hf (del_endSpoke b a))
  let I (j : Fin 7) (i : Fin (numInternal j)) : Star K (Fin 3) :=
    realizedStar (f ∘ inner j i) (inj.comp (inner_inj j i)) (fun a => hf (del_inSpoke j i a))
  have firstStep (j : Fin 7) : Step ((S false).restrict (selector j)) (I j 0) :=
    ⟨hf (del_enter j none), fun a => hf (del_enter j (some a))⟩
  have midStep (j : Fin 7) (i : Fin (span j)) : Step (I j i.castSucc) (I j i.succ) :=
    ⟨hf (del_next j i none), fun a => hf (del_next j i (some a))⟩
  have prefixWire (j : Fin 7) : Wire ((S false).restrict (selector j)) (I j (Fin.last (span j))) :=
    wire_trans ((Wire.refl _).snoc (firstStep j)) (Wire.of_chain (I j) (midStep j))
  have fullWire (j : Fin 6) : Wire ((S false).restrict (secants j)) ((S true).restrict (secants j)) := by
    rw [← selector_castSucc j]
    have hj := Fin.castSucc_ne_last j
    exact (prefixWire j.castSucc).snoc ⟨hf (del_exit _ none (.inl hj)),
      fun a => hf (del_exit _ (some a) (.inl hj))⟩
  let z := Fin.last 6
  apply wire_quadrangle (S false) (S true) (I z (Fin.last (span z))) fullWire
  · simpa only [selector_last] using prefixWire (Fin.last 6)
  · exact hf (del_exit z none (.inr (by decide)))
  · exact hf (del_exit z (some 0) (.inr (by decide)))
  · exact hf (del_exit z (some 1) (.inr (by decide)))

/-- In the affine polarity, even allowing absolute-point loops, a closed four-flag
walk must repeat one of its two pairs of opposite vertices. -/
theorem flag_no_threepath {u v x y : K × K} (h : Flag u v) (h₁ : Flag u x)
    (h₂ : Flag x y) (h₃ : Flag y v) (huy : u ≠ y) (hxv : x ≠ v) : False := by
  have hu : u.1 ≠ y.1 := fun hh => huy (eq_of_flag_of_fst ((flag_comm ..).mp h)
    ((flag_comm ..).mp h₃) hh)
  have hx : x.1 ≠ v.1 := fun hh => hxv (eq_of_flag_of_fst h₁ h hh)
  have h₂ := (flag_comm ..).mp h₂
  have hz : (u.1 - y.1) * (x.1 - v.1) = 0 := by
    unfold WirePolarity.Flag at h h₁ h₂ h₃
    linear_combination h - h₁ + h₂ - h₃
  exact mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hx) hz

/-- The ordinary, loopless affine field polarity graph, not its bipartite double cover. -/
def polarity (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj u v := u ≠ v ∧ Flag u v
  symm.symm _ _ h := ⟨h.1.symm, (flag_comm ..).mp h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Graph-copy form of the redundant-flag conclusion, now including looplessness. -/
theorem closure [CharP K 2] (f : del.Copy (polarity K)) : (polarity K).Adj (f src) (f dst) :=
  ⟨f.injective.ne src_adj_dst.ne, flag_closure f f.injective (fun h => (f.toHom.map_adj h).2)⟩

/- The single length-three replacement. -/

abbrev HV := V ⊕ Bool

/-- Which old role attaches to each of the two fresh vertices. -/
def attach : Bool → V
  | false => src
  | true => dst

/-- `L` minus just `e`, together with `src -- inr false -- inr true -- dst`. -/
def H : SimpleGraph HV := EdgeDetour.replaceEdge L src dst

theorem H_eq_replaceEdge : H = EdgeDetour.replaceEdge L src dst := rfl

@[simp] theorem H_old {u v : V} : H.Adj (.inl u) (.inl v) ↔ del.Adj u v := del_adj.symm

@[simp] theorem H_old_new {u : V} {b : Bool} : H.Adj (.inl u) (.inr b) ↔ u = attach b := by
  cases b <;> rfl

@[simp] theorem H_new_old {u : V} {b : Bool} : H.Adj (.inr b) (.inl u) ↔ u = attach b := by
  cases b <;> rfl

@[simp] theorem H_new_new {a b : Bool} : H.Adj (.inr a) (.inr b) ↔ a ≠ b := by
  cases a <;> cases b <;> rfl

theorem H_first : H.Adj (.inl src) (.inr false) := rfl

theorem H_middle : H.Adj (.inr false) (.inr true) := Bool.false_ne_true

theorem H_last : H.Adj (.inr true) (.inl dst) := rfl

/-- Inclusion of all old roles after deleting precisely the marked edge. -/
def oldCopy : del.Copy H := ⟨⟨Sum.inl, fun h => H_old.mpr h⟩, Sum.inl_injective⟩

def colorH : HV → Fin 2
  | .inl v => color v
  | .inr b => color (attach (!b))

theorem bip_H : H.IsBipartite := by
  have hsd := color_ne src_adj_dst
  refine ⟨Coloring.mk colorH ?_⟩
  rintro (u | b) (v | c) h
  · exact color_ne (del_adj.mp (H_old.mp h)).1
  · have h := H_old_new.mp h
    subst u
    cases c <;> first | exact hsd | exact hsd.symm
  · have h := H_new_old.mp h
    subst v
    cases b <;> first | exact hsd | exact hsd.symm
  · have h := H_new_new.mp h
    cases b <;> cases c <;> first | exact (h rfl).elim | exact hsd | exact hsd.symm

theorem no_isolate_H (v : HV) : ∃ w, H.Adj v w := by
  rcases v with u | b
  · rcases no_isolate_del u with ⟨w, h⟩
    exact ⟨.inl w, H_old.mpr h⟩
  · exact ⟨.inl (attach b), H_new_old.mpr rfl⟩

open scoped Classical in
theorem two_edges_H : 2 ≤ H.edgeFinset.card :=
  two_edges_of_fork H_first.symm H_middle (by simp)

theorem card_HV : Fintype.card HV = 239840010 := by
  rw [Fintype.card_sum, card_V, Fintype.card_bool]

/-- Add two fresh ordinary labels and a three-edge detour to a copy of the deletion.
No restriction is placed on *extra* host edges. -/
def copyH {W : Type*} {G : SimpleGraph W} (f : del.Copy G) (x y : W)
    (hx : ∀ u, f u ≠ x) (hy : ∀ u, f u ≠ y)
    (h₁ : G.Adj (f src) x) (h₂ : G.Adj x y) (h₃ : G.Adj y (f dst)) : H.Copy G := by
  let new : Bool → W := fun b => if b then y else x
  let g : HV → W := Sum.elim f new
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rintro (u | b) (v | c) h
    · exact f.toHom.map_adj (H_old.mp h)
    · have h := H_old_new.mp h; subst u
      cases c <;> first | exact h₁ | exact h₃.symm
    · have h := H_new_old.mp h; subst v
      cases b <;> first | exact h₁.symm | exact h₃
    · have h := H_new_new.mp h
      cases b <;> cases c <;> first | exact (h rfl).elim | exact h₂ | exact h₂.symm
  · rintro (u | b) (v | c) h
    · exact congrArg Sum.inl (f.injective h)
    · cases c <;> first | exact (hx u h).elim | exact (hy u h).elim
    · cases b <;> first | exact (hx v h.symm).elim | exact (hy v h.symm).elim
    · cases b <;> cases c <;> first | rfl | exact (h₂.ne h).elim | exact (h₂.ne h.symm).elim

/-- The detoured wire graph has no (ordinary, not necessarily induced) copy in
any characteristic-two affine polarity. -/
theorem hfree (K : Type*) [Field K] [CharP K 2] : H.Free (polarity K) := by
  rintro ⟨f⟩
  have missing := closure (f.comp oldCopy)
  exact flag_no_threepath missing.2 (f.toHom.map_adj H_first).2 (f.toHom.map_adj H_middle).2
    (f.toHom.map_adj H_last).2
    (f.injective.ne (show (Sum.inl src : HV) ≠ .inr true by simp))
    (f.injective.ne (show (Sum.inr false : HV) ≠ .inl dst by simp))

open scoped Classical in
/-- Every abscissa other than one's own contributes a different neighbor. -/
theorem polarity_min_degree [Fintype K] (u : K × K) : Fintype.card K - 1 ≤ (polarity K).degree u := by
  classical
  let A := (↥({u.1}ᶜ : Set K))
  let g (t : A) : K × K := (t.val, u.1 * t.val - u.2)
  have hg (t : A) : (polarity K).Adj u (g t) := by
    refine ⟨fun h => t.property (congrArg Prod.fst h.symm), ?_⟩
    change u.2 + (u.1 * t.val - u.2) = u.1 * t.val
    ring
  let emb : A ↪ (polarity K).neighborSet u := {
    toFun := fun t => ⟨g t, hg t⟩
    inj' := fun _ _ h => Subtype.ext (congrArg (fun v : (polarity K).neighborSet u => v.val.1) h) }
  have h := Fintype.card_le_of_embedding emb
  dsimp [A] at h
  rw [Fintype.card_compl_set, @Fintype.card_unique ({u.1} : Set K), card_neighborSet_eq_degree] at h
  exact h

open scoped Classical in
theorem polarity_edges [Fintype K] : Fintype.card K ^ 2 * (Fintype.card K - 1) ≤
    2 * (polarity K).edgeFinset.card := by
  classical
  rw [← (polarity K).sum_degrees_eq_twice_card_edges]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (u : K × K) _ => polarity_min_degree u)
  simpa [sq] using h

/-- Lower bound for the actual forbidden graph at the square of any binary field order. -/
theorem lower_field [Fintype K] [CharP K 2] : Fintype.card K ^ 2 * (Fintype.card K - 1) ≤
    2 * extremalNumber (Fintype.card K ^ 2) H := by
  classical
  apply (polarity_edges (K := K)).trans (Nat.mul_le_mul_left 2 ?_)
  simpa [sq] using card_edgeFinset_le_extremalNumber (hfree K)

/-- Dyadic peak lower bound. The case `j=0` is the trivial zero bound. -/
theorem lower (j : ℕ) : let q := 2 ^ j; q ^ 2 * (q - 1) ≤ 2 * extremalNumber (q ^ 2) H := by
  dsimp only
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  let K := GaloisField 2 j
  let _ : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2 ^ j := (Nat.card_eq_fintype_card (α := K)).symm.trans <|
    GaloisField.card 2 j hj
  simpa only [hq] using lower_field (K := K)

/-- Relabel the witness onto the vertex type in the Erdős-713 statement. -/
noncomputable def HFin : SimpleGraph (Fin 239840010) := H.map (Fintype.equivFinOfCardEq card_HV)

noncomputable def HFinIso : H ≃g HFin := Iso.map (Fintype.equivFinOfCardEq card_HV) H

theorem bip_HFin : HFin.IsBipartite := Colorable.of_hom HFinIso.symm.toHom bip_H

open scoped Classical in
theorem two_edges_HFin : 2 ≤ HFin.edgeFinset.card := HFinIso.card_edgeFinset_eq ▸ two_edges_H

theorem ex_HFin (n : ℕ) : extremalNumber n HFin = extremalNumber n H :=
  extremalNumber_congr_right HFinIso.symm

end Erdos713.WireGraph
