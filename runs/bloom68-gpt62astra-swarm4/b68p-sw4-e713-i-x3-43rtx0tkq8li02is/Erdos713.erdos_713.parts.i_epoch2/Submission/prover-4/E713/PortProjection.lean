import Submission.E713.PortBinaryHigh

/-! # What a copy in four-fold fibres would project to

Above an actual flag in a linear graph, the two endpoint fibres together
have at most six free slots. But the two ends of each pin gadget have seven
internally disjoint three-paths: the six private paths and the one through
the hub and `a`. This forces each port origin into its hub fibre.
-/

namespace E713.Port
open SimpleGraph Finset

private theorem common_unique_port {V : Type*} [Fintype V] {U : SimpleGraph V}
    (lin : ∀ a b : V, a ≠ b → C U a b ≤ 1) {a b x y : V}
    (ne : a ≠ b) (ax : U.Adj a x) (bx : U.Adj b x) (ay : U.Adj a y) (by' : U.Adj b y) : x = y := by
  classical
  apply Finset.card_le_one_iff.mp (lin a b ne)
  · simpa [C] using And.intro ax bx
  · simpa [C] using And.intro ay by'

private theorem hits_end_port {V : Type*} [Fintype V] {U : SimpleGraph V}
    (lin : ∀ a b : V, a ≠ b → C U a b ≤ 1) {b x y c : V}
    (bc : U.Adj b c) (bx : U.Adj b x) (xy : U.Adj x y) (yc : U.Adj y c) : x = c ∨ y = b := by
  by_cases hxc : x = c
  · exact Or.inl hxc
  · exact Or.inr <| common_unique_port lin hxc xy yc.symm bx.symm bc.symm

private theorem few_spares {I W V : Type*} [Fintype I] (f : W → V × Fin 4)
    (hf : Function.Injective f) (xs : I → W) (hx : Function.Injective xs)
    (b : W) (hxb : ∀ i, xs i ≠ b) :
    ∀ [DecidablePred (fun i => (f (xs i)).1 = (f b).1)],
      (univ.filter (fun i => (f (xs i)).1 = (f b).1)).card ≤ 3 := by
  intro inst
  let S := univ.filter (fun i => (f (xs i)).1 = (f b).1)
  let T := (univ : Finset (Fin 4)).erase (f b).2
  have ξ {i} (hi : i ∈ S) : (f (xs i)).1 = (f b).1 := (mem_filter.mp hi).2
  have maps (i) (hi : i ∈ S) : (f (xs i)).2 ∈ T :=
    mem_erase.mpr ⟨fun e => hxb i (hf (Prod.ext (ξ hi) e)),mem_univ _⟩
  have inj : Set.InjOn (fun i => (f (xs i)).2) S := fun i hi j hj e =>
    hx (hf (Prod.ext ((ξ hi).trans (ξ hj).symm) e))
  have h := card_le_card_of_injOn (fun i => (f (xs i)).2) maps inj
  change S.card ≤ _
  simpa [T] using h

private def leftIn (f : Flag) : Option (Fin 6) → PortV
  | none => .hub f.val.1
  | some i => .pin f (.i i)
private def rightIn (f : Flag) : Option (Fin 6) → PortV
  | none => .pin f .a
  | some i => .pin f (.j i)

private theorem pin_nonflag {V : Type*} [Fintype V] {U : SimpleGraph V} (e : F.Copy (Blow4 U))
    (lin : ∀ a b : V, a ≠ b → C U a b ≤ 1) (f : Flag) :
    ¬ U.Adj (e (.pin f .b)).1 (e (.pin f .c)).1 := by
  classical
  intro bc
  let π (x : PortV) := (e x).1
  have step {x y : PortV} (h : PortArc x y) : U.Adj (π x) (π y) := e.toHom.map_rel h.adj
  have hit (i : Option (Fin 6)) : π (leftIn f i) = π (.pin f .c) ∨
        π (rightIn f i) = π (.pin f .b) := by
    apply hits_end_port lin bc
    · cases i with
      | none => exact (step (.hb f)).symm
      | some i => exact step (.bi f i)
    · cases i with
      | none => exact step (.ha f)
      | some i => exact step (.ij f i)
    · cases i with
      | none => exact step (.ac f)
      | some i => exact step (.jc f i)
  let S := univ.filter (fun i => π (leftIn f i) = π (.pin f .c))
  let T := univ.filter (fun i => π (rightIn f i) = π (.pin f .b))
  have hs : S.card ≤ 3 := few_spares (f := e) e.injective (leftIn f)
    (by intro i j eq; cases i <;> cases j <;> simp_all [leftIn]) (.pin f .c)
    (by intro i; cases i <;> simp [leftIn])
  have ht : T.card ≤ 3 := few_spares (f := e) e.injective (rightIn f)
    (by intro i j eq; cases i <;> cases j <;> simp_all [rightIn]) (.pin f .b)
    (by intro i; cases i <;> simp [rightIn])
  have covers : univ ⊆ S ∪ T := by
    intro i _
    rcases hit i with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc := (card_le_card covers).trans (card_union_le S T)
  simp only [card_univ, Fintype.card_option, Fintype.card_fin] at hc
  omega

/-- For each hub choose two distinct incident line names. -/
private def someRoot : Hub → Bool → Root
  | .H, false | .V, false | .S, false | .T, false => .l
  | .H, true | .A, false | .B, false => .r1
  | .V, true | .A, true | .C, true => .c1
  | .S, true => .u
  | .T, true => .v
  | .C, false | .D, false => .r2
  | .B, true | .D, true => .c2
private theorem flag_someRoot : ∀ h b, IsFlag h (someRoot h b) := by decide

private def pocket (h : Hub) : Option Bool → PortV
  | none => .hub h
  | some b => .pin ⟨(h,someRoot h b), flag_someRoot h b⟩ .z

private theorem pocket_inj : ∀ h k i j, pocket h i = pocket k j → h = k ∧ i = j := by decide

private theorem fibres_le {A W V : Type*} [Fintype A] (f : W → V × Fin 4) (fi : Function.Injective f)
    (g : A → W) (gi : Function.Injective g) (v : V) (hg : ∀ i, (f (g i)).1 = v) :
    Fintype.card A ≤ 4 := by
  simpa using Fintype.card_le_of_injective (fun i => (f (g i)).2) (fun i j e =>
    gi (fi (Prod.ext ((hg i).trans (hg j).symm) e)))

/-- Projecting a literal copy of the port graph into a linear base need not
preserve distinct line labels. It does preserve distinct hubs and cannot
identify *all* lines. These are just the hypotheses needed in characteristic two. -/
theorem four_slot_projection {V : Type*} [Fintype V] (U : SimpleGraph V)
    (lin : ∀ a b : V, a ≠ b → C U a b ≤ 1) (copy : F ⊑ Blow4 U) :
    ∃ (p : Hub → V) (r : Root → V), Function.Injective p ∧ (¬∀ L, r L = r .l) ∧
      ∀ h L, IsFlag h L → U.Adj (p h) (r L) := by
  classical
  obtain ⟨e⟩ := copy
  let π (x : PortV) := (e x).1
  have step {x y : PortV} (h : PortArc x y) : U.Adj (π x) (π y) := e.toHom.map_rel h.adj
  have origin (f : Flag) : π (.pin f .z) = π (.hub f.val.1) := by
    have ab : π (.pin f .a) ≠ π (.pin f .b) := by
      intro heq
      have h := step (.ac f)
      rw [heq] at h
      exact pin_nonflag e lin f h
    exact common_unique_port lin ab (step (.za f)).symm (step (.zb f)).symm
      (step (.ha f)).symm (step (.hb f)).symm
  have pockets (h i) : π (pocket h i) = π (.hub h) := by
    cases i with
    | none => rfl
    | some b => exact origin ⟨(h,someRoot h b), flag_someRoot h b⟩
  refine ⟨fun h => π (.hub h), fun L => π (.root L), ?_, ?_, ?_⟩
  · intro h k eq
    by_contra ne
    let g := Sum.elim (pocket h) (pocket k)
    have gi : Function.Injective g := Sum.elim_injective.mpr ⟨
      fun _ _ e => (pocket_inj _ _ _ _ e).2, fun _ _ e => (pocket_inj _ _ _ _ e).2,
      fun _ _ e => ne (pocket_inj _ _ _ _ e).1⟩
    have hh : ∀ i, π (g i) = π (.hub k) := by
      rintro (i|i)
      · exact (pockets h i).trans eq
      · exact pockets k i
    have hle := fibres_le (f := e) e.injective g gi _ hh
    simp at hle
  · intro h
    have hle := fibres_le (f := e) e.injective PortV.root (fun _ _ e => PortV.root.inj e) _ h
    have hcard : Fintype.card Root = 7 := by decide
    omega
  · intro h L hf
    let f : Flag := ⟨(h,L),hf⟩
    have hz := (step (.rz f)).symm
    rw [origin f] at hz
    exact hz

/-- Binary peak graphs avoid the single ordinary forbidden graph. -/
theorem F_free_binary (Q : Type*) [Field Q] [Fintype Q] [CharP Q 2] : F.Free (Blow4 (binaryU Q)) :=
  binary_free_of_projection F (four_slot_projection (binaryU Q) binaryU_linear)

theorem F_free_binaryHigh (k : ℕ) : F.Free (binaryHigh k) := by
  let : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  exact F_free_binary _

open Filter in
theorem F_frequently_high {c : ℝ} (hc : c < 1) :
    ∃ᶠ n : ℕ in atTop, c < (extremalNumber n F : ℝ)/(n : ℝ)^(3/2:ℝ) :=
  binary_frequently_extremal_gt (fun k _ => F_free_binaryHigh k) hc

end E713.Port
