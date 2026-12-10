import Submission.Proof.MateGateStatic

/-! # The reflection exclusion bill needs no common sign

A jet consists of the actual pin/site velocities at one numerical placement.
The proof uses zero radial rates on bars and nonzero radial rates on site
pairs; it neither constructs trajectories nor makes up replacement velocities.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack MateGate Audit104 Audit104.VelocityReflect
open scoped Classical ComplexConjugate

/-- Definitionally the nonstationarity condition on numerical Cartesian velocities. -/
def RadialNe (v : ℂ → ℂ) (S : Finset ℂ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((v x-v y)*conj (x-y)).re ≠ 0

/-- A jet is independent of the choice of pivot or ordering of the marks. -/
structure Jet (T : MesoPack.Table) where
  pinVel : ℂ → ℂ
  siteVel : ℂ → ℂ
  radial : RadialNe siteVel T.sites
  tangent : ∀ h ∈ T.sites, ∀ i, ((pinVel (T.w h i)-siteVel h)*conj (T.w h i-h)).re=0

variable {T : MesoPack.Table}

theorem Jet.bar (J : Jet T) {z p : ℂ} (hz : z ∈ T.sites) (hp : p ∈ T.key z) : Bar z (J.siteVel z) p (J.pinVel p) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact ⟨(dist_eq_norm ..).symm.trans ((dist_comm ..).trans (T.incident z hz i)),J.tangent z hz i⟩

theorem witnessed (T : MesoPack.Table) : Witnessed T.pins T.sites := fun z hz ↦
  ⟨T.w z 0,T.pin_mem z hz 0,T.w z 1,T.pin_mem z hz 1,(T.distinct z hz).ne (by decide),T.incident z hz 0,T.incident z hz 1⟩

/-- The rigid test forces radial *zero*. The other two tests do not read the
velocity at all. In particular a contracting pair is just as useful here. -/
theorem test_card_radial (e : Test) {P S : Finset ℂ} {v : ℂ → ℂ} (hw : Witnessed P S) (hn : RadialNe v S) :
    (S.filter (fun z ↦ e.Bad z (v z))).card ≤ 1+e.width*(P.card*2) := by
  cases e with
  | none =>
    rw [filter_false_of_mem (p := fun z ↦ Test.none.Bad z (v z)) (fun _ _ ↦ id)]; simp
  | rigid A B E =>
    apply le_trans _ (Nat.le_add_right ..); apply card_le_one_iff.mpr
    intro x y hx hy; by_contra ne
    exact hn x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne (rigid_radial (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  | poles b bs =>
    have sub : S.filter (fun s ↦ (Test.poles b bs).Bad s (v s)) ⊆ {b} ∪ bs.biUnion (fun u ↦ S.filter (PoleCircle b u)) := by
      rintro z hz; obtain ⟨hs,rfl|⟨u,hu,he⟩⟩ := mem_filter.mp hz
      · simp
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hs,he⟩⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (by simp)
      (card_biUnion_le_card_mul _ _ _ fun u _ ↦ poleCircle_card hw b u)))

/-- All vertical and full-component exclusions are evaluated with `v`. -/
theorem unsafe_card_radial {D : ℕ} (W : Wall D) {P S : Finset ℂ} {v : ℂ → ℂ} (hw : Witnessed P S) (hn : RadialNe v S) :
    (S.filter (fun z ↦ ¬ W.Safe z (v z))).card ≤ D*(P.card*2)+D*(1+D*(P.card*2)) := by
  let V := W.parts.vertical.biUnion fun b ↦ S.filter (fun s ↦ dist s b = 1)
  let U := W.parts.curves.biUnion fun G ↦ S.filter (fun s ↦ (W.test G).Bad s (v s))
  have hV : V.card ≤ D*(P.card*2) := (card_biUnion_le_card_mul _ _ _ (fun b _ ↦ circle_card hw b 1)).trans
    (Nat.mul_le_mul_right _ W.num_vertical)
  have hU : U.card ≤ D*(1+D*(P.card*2)) := (card_biUnion_le_card_mul _ _ _ (fun G hg ↦
    (test_card_radial (W.test G) hw hn).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (W.test_spec G hg).1) 1))).trans
      (Nat.mul_le_mul_right _ W.num_curves)
  refine (card_le_card (t := V ∪ U) ?_).trans ((card_union_le ..).trans (Nat.add_le_add hV hU))
  rintro s hs; obtain ⟨hs,bad⟩ := mem_filter.mp hs; by_contra outside
  exact bad ⟨fun b hb hd ↦ outside (mem_union_left _ (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hs,hd⟩⟩)),
    fun G hg he ↦ outside (mem_union_right _ (mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨hs,he⟩⟩))⟩

/-- One common discard set for every pivot, block scale, and ordering of the
three physical marks. -/
def excluded {D : ℕ} (J : Jet T) (U W : Wall D) := T.sites ∩ (PairRoots.diameterSites T.pins ∪
  (T.sites.filter (fun s ↦ ¬ U.Safe s (J.siteVel s)) ∪ T.sites.filter (fun s ↦ ¬ W.Safe s (J.siteVel s))))

theorem exclusion_bill {D : ℕ} (J : Jet T) (U W : Wall D) :
    excluded J U W ⊆ T.sites ∧ ∃ d : ℕ, d^2 ≤ 3*T.pins.card^3 ∧
      (excluded J U W).card ≤ d + 2*D*(1+(D+1)*(T.pins.card*2)) := by
  let H := PairRoots.diameterSites T.pins
  let B (V : Wall D) := T.sites.filter (fun s ↦ ¬ V.Safe s (J.siteVel s))
  have budget (V : Wall D) := unsafe_card_radial V (witnessed T) J.radial
  refine ⟨inter_subset_left,H.card,PairRoots.diameterSites_sq_le _,?_⟩
  calc
    _ ≤ (H ∪ (B U ∪ B W)).card := card_le_card inter_subset_right
    _ ≤ H.card + ((B U).card + (B W).card) := (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
    _ ≤ _ := by dsimp only [B]; nlinarith only [budget U,budget W]

/-- Every survivor satisfies the fixed continuum relation with its *true*
pivot velocity and actual center velocity. -/
theorem survives {D : ℕ} (J : Jet T) (M : Layout T) (U W : Wall D) {z : ℂ} (hz : z ∈ T.sites) (hn : z ∉ excluded J U W)
    (onU : value U.eqn (M.left z) (J.pinVel (M.left z))=0) (onW : value W.eqn (M.right z) (J.pinVel (M.right z))=0) :
    Rel U W (M.pivot z) (J.pinVel (M.pivot z)) (M.left z) (M.right z) := by
  have no : z ∉ PairRoots.diameterSites T.pins ∧ U.Safe z (J.siteVel z) ∧ W.Safe z (J.siteVel z) := by
    simpa only [excluded,mem_inter,hz,true_and,mem_union,not_or,mem_filter,not_not] using hn
  have oc := J.bar hz (p := M.pivot z) (by rw [M.key_eq z hz]; simp)
  have oa := J.bar hz (p := M.left z) (by rw [M.key_eq z hz]; simp)
  have ob := J.bar hz (p := M.right z) (by rw [M.key_eq z hz]; simp)
  obtain ⟨hp,hx,hy⟩ := M.labels z hz; obtain ⟨px,py,_⟩ := M.distinct z hz
  have tx : Trans z (M.pivot z) (M.left z) := by by_contra h; exact no.1 (diameter_of_not_trans hp hx px oc.1 h)
  have ty : Trans z (M.pivot z) (M.right z) := by by_contra h; exact no.1 (diameter_of_not_trans hp hy py oc.1 h)
  exact ⟨z,J.siteVel z,oc,no.2.1,no.2.2,⟨tx,_,U.hit_of_safe no.2.1 oa onU,oa⟩,ty,_,W.hit_of_safe no.2.2 ob onW,ob⟩

end
end StaticPayoff
