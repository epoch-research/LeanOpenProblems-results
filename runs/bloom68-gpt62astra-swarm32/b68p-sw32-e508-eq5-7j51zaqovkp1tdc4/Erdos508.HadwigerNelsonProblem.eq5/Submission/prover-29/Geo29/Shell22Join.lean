import Submission.Geo29.Join20
import Submission.Geo29.NoSquare9
import Submission.Geo29.Adapter5
import Submission.Geo29.ArmEnd28
import Submission.Geo29.SelectTip22
import Submission.Geo29.ShellLens10

/-! # The five-hue shell join

All graphs are on the five hue names, with inactive names isolated. `arms` keeps
an edge exactly when its edge domain has a non-singleton component at the
center; no path-connectedness or local connectedness of that domain is assumed.
-/
namespace Shell22Join
open Set Filter Topology Function SimpleGraph
noncomputable section

variable (C : Shell20.Cover (Fin 5))

theorem lens : Select22.LensBound := fun _ hd h1 A per gap cross i =>
  ShellLens10.interior_empty hd h1 ⟨A, per, gap, cross⟩ i

/-- The intrinsic selector uses right multiplication, Shell20 left multiplication. -/
theorem select_sat {p : ℂ} {i : Fin 5} (hp : C.Sat p i) : Select22.Sat (C.K i) p := by
  apply Select22.sat_of_image isClosed_closure p hp.1
  change (fun u : Circle => u * Shell20.ζ) '' C.H p i = interior (C.H p i)ᶜ
  simpa only [mul_comm Shell20.ζ] using hp.2

/-- Separation is for two centers saturated for the *same* named hue. -/
theorem sat_separated {i : Fin 5} {p q : ℂ} (hp : C.Sat p i) (hq : C.Sat q i) (hne : p ≠ q) :
    1 ≤ dist p q := le_of_not_gt fun h => hne (Select22.separated lens
      (Select22.tip_closure (C.opn i) (C.ind i)) (select_sat C hp) (select_sat C hq) h).symm

theorem sat_isolated (p : ℂ) (i : Fin 5) (hp : C.Sat p i) : ∀ᶠ q in 𝓝 p, C.Sat q i → q = p :=
  (Select22.isolated lens (Select22.tip_closure (C.opn i) (C.ind i)) (select_sat C hp)).mono
    fun _ hi hq => hi (select_sat C hq)

theorem dense_union : Dense (⋃ i, C.O i) := by
  intro p
  obtain ⟨i, hi⟩ := C.cov p
  exact closure_mono (subset_iUnion C.O i) hi

/-- In particular, `.active_connected p` and `.ball_sdiff_preconnected p r`
are available from the dense independent disjoint open hues alone. -/
theorem pure (hdis : Pairwise (Disjoint on C.O)) : Topo5.Pure C.O := by
  have hT : IsTotallyDisconnected (Topo5.T C.O) :=
    (Junction28.closed_TD_highMultiplicity C.O C.opn (dense_union C) C.ind).2
  exact Topo5.of_cover C.O C.opn C.cov hdis C.ind fun a b c hab hac hbc U hU =>
    hT U (fun _ hx => ⟨a,b,c,hab,hac,hbc,(hU hx).1.1,(hU hx).1.2,(hU hx).2⟩)

theorem rank5 (hdis : Pairwise (Disjoint on C.O)) (p : ℂ) (hp : C.I p = Finset.univ) :
    (C.Γ p).IsAcyclic := by
  have D := pure C hdis
  apply C.Γ_rank5 (C.locus_eq ▸ D.triple_td) hdis p hp
  intro r _; rw [← C.locus_eq]; exact D.ball_sdiff_preconnected p r

/-- The rank-four input of the pure topology adapter; proved below from `Cover.no_square`. -/
def NoSquare4 : Prop := ∀ p, (C.I p).card = 4 → ¬Forest22.Sq (C.Γ p)

/-- Nonforest here refers to the whole limiting-exact-dyad graph, not its arm subgraph. -/
theorem cyclic_regular (hdis : Pairwise (Disjoint on C.O)) (h4 : NoSquare4 C) :
    IsClosed (Forest22.cyclic C.Γ) ∧ IsDiscrete (Forest22.cyclic C.Γ) := by
  apply Topo5.cyclic_regular C.O (fun i p => C.Sat p i) (rank5 C hdis) h4 _ (sat_isolated C)
  rintro p ⟨a,b,c,hab,hbc,hca⟩
  exact C.Γ_sat (C.locus_eq ▸ (pure C hdis).triple_td) hab hbc hca

theorem finite_cyclic (hdis : Pairwise (Disjoint on C.O)) (h4 : NoSquare4 C) {Q : Set ℂ}
    (hQ : IsCompact Q) : (Q ∩ Forest22.cyclic C.Γ).Finite := by
  obtain ⟨hc, hd⟩ := cyclic_regular C hdis h4
  exact Forest22.finite_cyclic_on_compact _ hc hd hQ

/-- The actual (global, untruncated) edge domain. -/
abbrev domain (a b : Fin 5) : Set ℂ := {x | (C.Γ x).Adj a b}

/-- Positive extent of the center component. -/
def Arm (p : ℂ) (a b : Fin 5) : Prop := ∃ q ∈ connectedComponentIn (domain C a b) p, q ≠ p

private theorem arm_sub {p : ℂ} {a b : Fin 5} (h : Arm C p a b) : (C.Γ p).Adj a b := by
  obtain ⟨q,hq,_⟩ := h
  have he := connectedComponentIn_nonempty_iff.mp
    (show (connectedComponentIn (domain C a b) p).Nonempty from ⟨q,hq⟩)
  exact he

/-- The graph of all genuine arm edges. -/
def arms (p : ℂ) : SimpleGraph (Fin 5) where
  Adj := Arm C p
  symm := ⟨fun a b h => by
    have e : domain C b a = domain C a b := ext fun x => (C.Γ x).adj_comm b a
    simpa only [Arm, e] using h⟩
  loopless := ⟨fun _ h => (arm_sub C h).ne rfl⟩

private theorem arm_nontrivial {p : ℂ} {a b : Fin 5} (h : Arm C p a b) :
    (connectedComponentIn (domain C a b) p).Nontrivial :=
  ArmEnd28.nontrivial_of_not_cut fun hs => let ⟨_,hq,hne⟩ := h; hne (hs hq)

theorem no_arm_triangle (p : ℂ) : ¬Forest22.Tri (arms C p) := by
  rintro ⟨a,b,c,hab,hbc,hca⟩
  exact ArmEnd28.no_component_triangle C.O C.opn (dense_union C) C.ind id (domain C)
    (fun _ _ _ e => Dyad5.gamma_active (fun _ => isClosed_closure) e)
    hab.ne hca.ne.symm hbc.ne (arm_nontrivial C hab) (arm_nontrivial C hbc) (arm_nontrivial C hca)

theorem arm_forest (hdis : Pairwise (Disjoint on C.O)) (h4 : NoSquare4 C) (p : ℂ) :
    (arms C p).IsAcyclic :=
  Forest22.armForest (C.Γ p) (arms C p) (fun {_ _} h => arm_sub C h) (C.I p)
    (fun {_ _} h => Topo5.endpoint_active h) (rank5 C hdis p)
    (fun hn sq => h4 p (Topo5.rank4_of_square hn sq) sq) (no_arm_triangle C p)

/-- Joined conclusion, with no assumed topology, TT exclusions, full-rank forest,
selector dynamics, or arm-triangle exclusion. -/
theorem shell_join (hdis : Pairwise (Disjoint on C.O)) (h4 : NoSquare4 C) :
    IsClosed (Forest22.cyclic C.Γ) ∧ IsDiscrete (Forest22.cyclic C.Γ) ∧
      ∀ p, (arms C p).IsAcyclic :=
  ⟨(cyclic_regular C hdis h4).1, (cyclic_regular C hdis h4).2, arm_forest C hdis h4⟩

/-- The dense-open-family input, in the notation of the pure topology layer. -/
theorem of_dense_open (O : Fin 5 → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hdis : Pairwise (Disjoint on O)) (hind : Topo5.Independent O)
    (h4 : ∀ p, (Topo5.I O p).card = 4 → ¬Forest22.Sq (Topo5.Gamma O p)) :
    let C : Shell20.Cover (Fin 5) := ⟨O, ho, hind, Topo5.covers_of_dense hd⟩
    IsClosed (Forest22.cyclic (Topo5.Gamma O)) ∧ IsDiscrete (Forest22.cyclic (Topo5.Gamma O)) ∧
      ∀ p, (arms C p).IsAcyclic :=
  shell_join ⟨O, ho, hind, Topo5.covers_of_dense hd⟩ hdis h4

/-- The rank-four matching and single-diagonal exclusions in `NoSquare9`, on
p5's actual limiting-dyad graph. Neither total disconnectedness nor TT is an input. -/
theorem no_square_nonfull {p : ℂ} (hp : C.I p ≠ Finset.univ) : ¬Forest22.Sq (C.Γ p) := by
  have hT : IsTotallyDisconnected (Topo5.T C.O) :=
    (Junction28.closed_TD_highMultiplicity C.O C.opn (dense_union C) C.ind).2
  rintro ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩
  exact C.no_square (C.locus_eq ▸ hT) (C.dyad_TT p) (fun e => Topo5.endpoint_active e)
    hp hab hbc hcd hda hac hbd

theorem noSquare4 : NoSquare4 C := fun p hc => no_square_nonfull C (p := p) fun e => by
  simp [e] at hc

/-- No geometric hypotheses beyond the disjoint independent open cover. -/
theorem closed_discrete_arm_forest (hdis : Pairwise (Disjoint on C.O)) :
    IsClosed (Forest22.cyclic C.Γ) ∧ IsDiscrete (Forest22.cyclic C.Γ) ∧
      ∀ p, (arms C p).IsAcyclic :=
  shell_join C hdis (noSquare4 C)

/-- Family-level entry point: open, dense union, pairwise disjoint, unit-independent. -/
theorem dense_open (O : Fin 5 → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hdis : Pairwise (Disjoint on O)) (hind : Topo5.Independent O) :
    let C : Shell20.Cover (Fin 5) := ⟨O, ho, hind, Topo5.covers_of_dense hd⟩
    IsClosed (Forest22.cyclic (Topo5.Gamma O)) ∧ IsDiscrete (Forest22.cyclic (Topo5.Gamma O)) ∧
      ∀ p, (arms C p).IsAcyclic :=
  closed_discrete_arm_forest ⟨O, ho, hind, Topo5.covers_of_dense hd⟩ hdis

end
end Shell22Join
#print axioms Shell22Join.select_sat
#print axioms Shell22Join.sat_separated
#print axioms Shell22Join.pure
#print axioms Shell22Join.rank5
#print axioms Shell22Join.no_arm_triangle
#print axioms Shell22Join.of_dense_open
#print axioms Shell22Join.noSquare4
#print axioms Shell22Join.closed_discrete_arm_forest
#print axioms Shell22Join.dense_open
