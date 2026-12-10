import Submission.CoronaUpperBasic

/-!
# Ordinary whole-target selected cleaning

Every proper fixed core state has an ordinary P2 or an admissible ordinary
component. The selected predicate includes homomorphism support and the
prescribed orientation, so physical full-core packing contradicts only
absence of that oriented power. No unoriented auxiliary freeness is used.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree RootedGraph RootedPacking TreeCut
variable {A B V I : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- All private roots are fixed; exactly the unassigned core positions move. -/
def WholeUnknown (W : Finset (A ⊕ B)) : C.TargetVertex → Prop
  | .inl _ => False
  | .inr u => u ∉ W

def WholeNoFork (W : Finset (A ⊕ B)) : Prop :=
  ∀ m, C.WholeUnknown W m → ∀ x z,
    ¬C.WholeUnknown W x → ¬C.WholeUnknown W z →
    C.target.Adj m x → C.target.Adj m z → x = z

theorem whole_fork_or (W : Finset (A ⊕ B)) :
    (∃ e : Copy CommonNeighbor.P2 C.target,
      C.WholeUnknown W (e none) ∧ ¬C.WholeUnknown W (e (some false)) ∧
        ¬C.WholeUnknown W (e (some true))) ∨ C.WholeNoFork W := by
  by_cases h : C.WholeNoFork W
  · exact Or.inr h
  · simp only [WholeNoFork, not_forall] at h
    obtain ⟨m,hm,x,z,hx,hz,hmx,hmz,hxz⟩ := h
    exact Or.inl ⟨forkCopy m x z hmx hmz hxz,hm,hx,hz⟩

/-- A boundary vertex of an unknown component is assigned. -/
lemma whole_component_boundary {W N : Finset (A ⊕ B)}
    (hN : UnknownComponent C.graph univ W N) {u v : A ⊕ B}
    (hu : u ∈ N) (hv : v ∉ N) (huv : C.graph.Adj u v) : v ∈ W := by
  by_contra hw
  exact hv (hN.closed _ hu _ (mem_univ _) hw huv)

/-- No P2 forces A-closure and the one-exit condition at each unknown B. -/
theorem whole_component_admissible {W N : Finset (A ⊕ B)} (hW : W.Nonempty)
    (hn : C.WholeNoFork W) (hN : UnknownComponent C.graph univ W N) : C.Admissible N := by
  refine ⟨?_,hN.connected,?_,?_⟩
  · intro he
    obtain ⟨w,hw⟩ := hW
    exact Finset.disjoint_left.mp hN.disjoint (he ▸ mem_univ w) hw
  · intro a ha b hab
    apply hN.closed _ ha _ (mem_univ _)
    · intro hb
      have he := hn (.inr (.inl a)) (hN.unknown ha).2 (.inl a) (.inr (.inr b))
        not_false (fun h => h hb) (show C.target.Adj (.inr (.inl a)) (.inl a) from rfl) hab
      cases he
    · exact hab
  · intro b hb a a' ha ha' hab ha'b
    have hw := C.whole_component_boundary hN hb ha hab.symm
    have hw' := C.whole_component_boundary hN hb ha' ha'b.symm
    have he := hn (.inr (.inr b)) (hN.unknown hb).2 (.inr (.inl a)) (.inr (.inl a'))
      (fun h => h hw) (fun h => h hw') hab.symm ha'b.symm
    exact Sum.inl_injective (Sum.inr_injective he)

/-- Actual ordinary outputs are constant on the full proper-state fibre. -/
theorem whole_component_roots_fixed {W N : Finset (A ⊕ B)}
    (hN : UnknownComponent C.graph univ W N) (r : C.Root N) :
    ¬C.WholeUnknown W (C.patternVertex N (.inl r)) := by
  cases r with
  | inl p =>
    obtain ⟨b,hb,hab⟩ := p.property.2
    exact fun h => h (C.whole_component_boundary hN hb p.property.1 hab.symm)
  | inr a => exact not_false

/-- Every proper state is covered, including arbitrary asymmetric branching. -/
theorem whole_state_dichotomy (W : Finset (A ⊕ B)) (hW : W.Nonempty) (hWp : W ≠ univ) :
    (∃ e : Copy CommonNeighbor.P2 C.target,
      C.WholeUnknown W (e none) ∧ ¬C.WholeUnknown W (e (some false)) ∧
        ¬C.WholeUnknown W (e (some true))) ∨
    ∃ N, UnknownComponent C.graph univ W N ∧ C.Admissible N := by
  rcases C.whole_fork_or W with h | hn
  · exact Or.inl h
  · obtain ⟨u,hu⟩ : ∃ u : A ⊕ B, u ∉ W := by
      by_contra hh
      exact hWp (Finset.eq_univ_iff_forall.mpr (fun u => Classical.not_not.mp (fun hu => hh ⟨u,hu⟩)))
    obtain ⟨N,_,hN⟩ := exists_unknownComponent_through C.graph univ W u (mem_univ _) hu
    exact Or.inr ⟨N,hN,C.whole_component_admissible hW hn hN⟩

abbrev WholeOrdinary := {N : Finset (A ⊕ B) // C.Admissible N}
instance wholeOrdinaryFintype : Fintype C.WholeOrdinary := inferInstanceAs (Fintype {N // C.Admissible N})

def wholeLabel (j : C.WholeOrdinary) : C.Label := ⟨j,Fold.ordinary⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Supported and prescribed-orientation selected maps, not arbitrary functions. -/
structure WholeSelected (side : V → Bool) (q ℓ : ℕ) (φ : C.TargetVertex → V) : Prop where
  hom : IsHom G C.target φ
  injective : Function.Injective φ
  oriented : ∀ v, side (φ v) = C.color v
  ordinary : ∀ j : C.WholeOrdinary,
    ¬Ample (C.pattern j.val) G (fun r => φ (C.patternVertex j.val (.inl r))) q
  paths : ∀ e : Copy CommonNeighbor.P2 C.target,
    ¬CommonNeighbor.Heavy G ℓ (φ (e (some false))) (φ (e (some true)))

/-- A physical light test for every selected proper state. -/
theorem whole_selected_state_test (side : V → Bool) (q ℓ : ℕ) (hq : 0 < q) (hℓ : 0 < ℓ)
    (W : Finset (A ⊕ B)) (hW : W.Nonempty) (hWp : W ≠ univ)
    (φ : I → C.TargetVertex → V) (hsel : ∀ i, C.WholeSelected G side q ℓ (φ i))
    (hfix : ∀ i j v, ¬C.WholeUnknown W v → φ i v = φ j v) :
    ∃ N : Finset (A ⊕ B), Disjoint N W ∧
      ¬HasPacking (fun i => Set.range (fun u : N => φ i (.inr u.val))) (max q ℓ) := by
  rcases C.whole_state_dichotomy W hW hWp with hP | hN
  · obtain ⟨e,hm,hx,hz⟩ := hP
    obtain ⟨u,hu,hw⟩ : ∃ u : A ⊕ B, e none = .inr u ∧ u ∉ W := by
      cases he : e none with
      | inl a => simp only [he, WholeUnknown] at hm
      | inr u => exact ⟨u,rfl,by simpa only [he,WholeUnknown] using hm⟩
    refine ⟨{u},Finset.disjoint_singleton_left.mpr hw,?_⟩
    intro hh
    have hp : HasPacking (fun i => ({φ i (e none)} : Set V)) ℓ := by
      apply packing_mono_support (hh.mono (Nat.le_max_right q ℓ))
      intro i w hw
      exact ⟨⟨u,mem_singleton_self _⟩,by simpa only [hu] using hw.symm⟩
    obtain ⟨cs,hcs⟩ := hp
    let i₀ := cs ⟨0,hℓ⟩
    have hne : φ i₀ (e (some false)) ≠ φ i₀ (e (some true)) := by
      intro he
      cases e.injective ((hsel i₀).injective he)
    have hsmall : CommonNeighbor.codegree G (φ i₀ (e (some false))) (φ i₀ (e (some true))) < ℓ := by
      by_contra hh
      exact (hsel i₀).paths e ⟨hne,Nat.le_of_not_gt hh⟩
    apply no_common_neighbor_packing G (φ i₀ (e (some false))) (φ i₀ (e (some true)))
      (fun i => φ i (e none)) ?_ ℓ hsmall ⟨cs,hcs⟩
    intro i
    rw [← hfix i i₀ _ hx, ← hfix i i₀ _ hz]
    exact ⟨(hsel i).hom (e.toHom.map_rel (by simp [CommonNeighbor.P2])),
      (hsel i).hom (e.toHom.map_rel (by simp [CommonNeighbor.P2]))⟩
  · obtain ⟨N,hN,hNa⟩ := hN
    refine ⟨N,hN.disjoint,?_⟩
    intro hh
    obtain ⟨cs,hcs⟩ := hh.mono (Nat.le_max_left q ℓ)
    let i₀ := cs ⟨0,hq⟩
    apply (hsel i₀).ordinary ⟨N,hNa⟩
    let copies (j : Fin q) : Copy (C.pattern N) G :=
      (⟨⟨φ (cs j),fun {_ _} h => (hsel (cs j)).hom h⟩,(hsel (cs j)).injective⟩ : Copy C.target G).comp
        (C.patternCopy N)
    refine ⟨copies,?_,hcs⟩
    intro j r
    exact hfix (cs j) i₀ _ (C.whole_component_roots_fixed hN r)

/-- A full physical packing is forbidden by PRESCRIBED oriented absence. -/
theorem whole_no_full_packing (side : V → Bool) (q ℓ t : ℕ) (ht : 0 < t)
    (hfree : ¬C.OrientedPower G side t)
    (φ : I → C.TargetVertex → V) (hsel : ∀ i, C.WholeSelected G side q ℓ (φ i))
    (hroot : ∀ i j a, φ i (.inl a) = φ j (.inl a)) :
    ¬HasPacking (fun i => Set.range (fun u : A ⊕ B => φ i (.inr u))) t := by
  rintro ⟨cs,hcs⟩
  let i₀ := cs ⟨0,ht⟩
  let copies (j : Fin t) : Copy C.target G :=
    ⟨⟨φ (cs j),fun {_ _} h => (hsel (cs j)).hom h⟩,(hsel (cs j)).injective⟩
  let w : A → V := fun a => φ i₀ (.inl a)
  let e := glueCopy w ((hsel i₀).injective.comp Sum.inl_injective) copies
    (fun j a => hroot (cs j) i₀ a) hcs
  apply hfree
  refine ⟨e,?_⟩
  rintro (a | ⟨j,u⟩)
  · exact (hsel i₀).oriented (.inl a)
  · exact (hsel (cs j)).oriented (.inr u)

/-- Whole-target selected completion counting, with all proper tests proved. -/
theorem whole_family_bound (side : V → Bool) (q ℓ t : ℕ) (ht : 0 < t) (hq : 0 < q) (hℓ : 0 < ℓ)
    (hfree : ¬C.OrientedPower G side t) (F : Finset (C.TargetVertex → V))
    (hF : ∀ φ ∈ F, C.WholeSelected G side q ℓ φ)
    (hroot : ∀ φ ∈ F, ∀ ψ ∈ F, ∀ a, φ (.inl a) = ψ (.inl a)) :
    F.card ≤ fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) := by
  let x : (C.TargetVertex → V) → (A ⊕ B) → V := fun φ u => φ (.inr u)
  apply selected_completion_bound F x t (max q ℓ)
  · intro φ hφ ψ hψ he
    funext v
    cases v with
    | inl a => exact hroot φ hφ ψ hψ a
    | inr u => exact congrFun he u
  · exact C.whole_no_full_packing G side q ℓ t ht hfree (fun φ : F => φ.val)
      (fun φ => hF φ.val φ.property) (fun φ ψ a => hroot φ.val φ.property ψ.val ψ.property a)
  · intro W z hW hWp
    let F' := fibre F x W z
    have hmem (φ : F') : φ.val ∈ F := (mem_fibre _ _ _ _ _).mp φ.property |>.1
    apply C.whole_selected_state_test G side q ℓ hq hℓ W hW hWp (fun φ : F' => φ.val)
      (fun φ => hF φ.val (hmem φ))
    intro φ ψ v hv
    cases v with
    | inl a => exact hroot φ.val (hmem φ) ψ.val (hmem ψ) a
    | inr u =>
      have hu : u ∈ W := Classical.not_not.mp hv
      exact ((mem_fibre _ _ _ _ _).mp φ.property).2 u hu |>.trans
        (((mem_fibre _ _ _ _ _).mp ψ.property).2 u hu).symm

end Erdos571.CoronaFrontier.Core
