import Submission.SplitApexForcingPaths

/-! # Consequences of one literal rich family: physical packings and last edges -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta RootedPacking Rich
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A finite whole-support packing avoids any strictly smaller vertex ledger. -/
theorem finite_packing_avoids {I : Type*} (C : Finset I) (f : I → Finset V)
    (hd : ∀ i ∈ C, ∀ k ∈ C, i ≠ k → Disjoint (f i) (f k))
    (Z : Finset V) (hZ : Z.card < C.card) :
    ∃ i ∈ C, Disjoint (f i) Z := by
  let e := C.equivFin.symm
  have hp : Pairwise (fun i k : Fin C.card => Disjoint
      (f (e i).val : Set V) (f (e k).val : Set V)) := by
    intro i k hik
    apply Finset.disjoint_coe.mpr
    exact hd _ (e i).property _ (e k).property (fun he => hik (e.injective (Subtype.ext he)))
  obtain ⟨i,hi⟩ := exists_disjoint_of_card_lt _ hp Z hZ
  exact ⟨(e i).val,(e i).property,Finset.disjoint_coe.mp hi⟩

end Erdos571.SplitApex.Forcing

namespace Erdos571.SplitApex.Rich.RichFamily
open Finset SimpleGraph OrientedTheta RootedPacking Forcing
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F : ℕ → ℕ} {a Δ R S A d : ℕ}
variable (H : RichFamily G F a Δ R S A d)

def X : Finset V := H.paths.image Path.first
def Y : Finset V := H.paths.image Path.last

def previous (p : Path G (a+1)) : V := p ⟨a,by omega⟩

def leftNeighbors (y : V) : Finset V :=
  (H.paths.filter (fun p => p.last = y)).image (previous (G := G) (a := a))

def lastNeighbors (x : V) : Finset V :=
  (H.paths.filter (fun p => previous p = x)).image Path.last

theorem X_colour (x : V) (hx : x ∈ H.X) : H.colour x = 0 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact H.roles p hp 0

theorem Y_colour (y : V) (hy : y ∈ H.Y) : H.colour y = Fin.last (a+1) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact H.roles p hp (Fin.last (a+1))

theorem X_adj (x : V) (hx : x ∈ H.X) : G.Adj H.reference x := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact H.first_adj p hp

theorem X_card (hmax : ∀ v, G.degree v ≤ Δ) : H.X.card ≤ Δ := by
  apply (card_le_card (show H.X ⊆ G.neighborFinset H.reference from ?_)).trans
    ((G.card_neighborFinset_eq_degree _).le.trans (hmax _))
  intro x hx
  exact (G.mem_neighborFinset _ _).mpr (H.X_adj x hx)

theorem rightNeighbors_subset (y : V) : rightNeighbors G H.paths y ⊆ H.X := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩

theorem reference_not_X : H.reference ∉ H.X := by
  intro h
  exact (H.X_adj _ h).ne rfl

theorem reference_not_Y : H.reference ∉ H.Y := by
  intro h
  obtain ⟨p,hp,he⟩ := mem_image.mp h
  exact H.avoids p hp (he ▸ p.apply_mem_support _)

theorem nonzero_not_X {x : V} (hx : H.colour x ≠ 0) : x ∉ H.X :=
  fun h => hx (H.X_colour x h)

theorem right_degree (y : V) (hy : y ∈ H.Y) : d ≤ A*(rightNeighbors G H.paths y).card := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact H.right_large p hp

theorem replace (p : Path G (a+1)) (hp : p ∈ H.paths) (Z : Finset V) (hZ : Z.card < S) :
    ∃ q ∈ H.paths, q.first = p.first ∧ q.last = p.last ∧ Disjoint q.interior Z := by
  obtain ⟨q,hq,hqZ⟩ := finite_packing_avoids (pairFibre G H.paths (p.first,p.last)) Path.interior
    (fun r hr t ht hrt => H.pair_packed r (mem_filter.mp hr).1 t (mem_filter.mp ht).1
      ((mem_filter.mp hr).2.1.trans (mem_filter.mp ht).2.1.symm)
      ((mem_filter.mp hr).2.2.trans (mem_filter.mp ht).2.2.symm) hrt)
    Z (hZ.trans_le (H.pair_large p hp))
  exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2.1,(mem_filter.mp hq).2.2,hqZ⟩

theorem previous_mem_interior (ha : 0 < a) (p : Path G (a+1)) : previous p ∈ p.interior := by
  apply (Path.mem_interior _ _).mpr
  refine ⟨⟨⟨a,by omega⟩,rfl⟩,?_,?_⟩
  · intro he
    have hh := congrArg Fin.val (p.injective he)
    change a = 0 at hh
    omega
  · intro he
    have hh := congrArg Fin.val (p.injective he)
    change a = a+1 at hh
    omega

/-- Both sides of the ACTUAL used last-edge relation have the requisite
minimum degree, derived from pair packing and literal penultimate prefixes. -/
theorem leftNeighbors_large (ha : 0 < a) (y : V) (hy : y ∈ H.Y) :
    S ≤ (H.leftNeighbors y).card := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  have hm : Set.MapsTo (previous (G := G) (a := a))
      (pairFibre G H.paths (p.first,p.last) : Set _) (H.leftNeighbors p.last : Set _) := by
    intro q hq
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩,rfl⟩
  have hi : Set.InjOn (previous (G := G) (a := a)) (pairFibre G H.paths (p.first,p.last) : Set _) := by
    intro q hq r hr he
    by_contra hqr
    have hd := H.pair_packed q (mem_filter.mp hq).1 r (mem_filter.mp hr).1
      ((mem_filter.mp hq).2.1.trans (mem_filter.mp hr).2.1.symm)
      ((mem_filter.mp hq).2.2.trans (mem_filter.mp hr).2.2.symm) hqr
    exact Finset.disjoint_left.mp hd (previous_mem_interior ha q)
      (he.symm ▸ previous_mem_interior ha r)
  exact (H.pair_large p hp).trans (card_le_card_of_injOn _ hm hi)

theorem lastNeighbors_large (p : Path G (a+1)) (hp : p ∈ H.paths) :
    R ≤ (H.lastNeighbors (previous p)).card := by
  let C := prefixFibre G H.paths a (by omega) (p.subpath a 0 (by omega))
  have hm : Set.MapsTo (fun q : Path G (a+1) => q.last) (C : Set _) (H.lastNeighbors (previous p) : Set _) := by
    intro q hq
    have hq' := mem_filter.mp hq
    have he := congrArg Path.last hq'.2
    have hh : previous q = previous p := by simpa only [Path.subpath_last,Nat.zero_add,previous] using he
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq'.1,hh⟩,rfl⟩
  have hi : Set.InjOn (fun q : Path G (a+1) => q.last) (C : Set _) := by
    intro q hq r hr he
    apply Path.prefix_last_injective a
    exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) he
  have hc : R ≤ C.card := by
    have hh := H.prefix_large ⟨a,by omega⟩ p hp
    simpa only [Nat.sub_self,pow_zero,mul_one] using hh
  exact hc.trans (card_le_card_of_injOn _ hm hi)

theorem mem_leftNeighbors (x y : V) (hx : x ∈ H.leftNeighbors y) :
    G.Adj x y ∧ H.colour x = ⟨a,by omega⟩ ∧
      ∃ p ∈ H.paths, previous p = x := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hpy⟩ := mem_filter.mp hp
  refine ⟨?_,H.roles p hp ⟨a,by omega⟩,p,hp,rfl⟩
  rw [←hpy]
  exact p.toHom.map_rel (show (pathGraph (a+2)).Adj ⟨a,by omega⟩ (Fin.last (a+1)) by
    rw [pathGraph_adj]; exact Or.inl rfl)

theorem mem_lastNeighbors (x y : V) (hy : y ∈ H.lastNeighbors x) :
    G.Adj x y ∧ y ∈ H.Y := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hp,hpx⟩ := mem_filter.mp hp
  refine ⟨?_,mem_image.mpr ⟨p,hp,rfl⟩⟩
  rw [←hpx]
  exact p.toHom.map_rel (show (pathGraph (a+2)).Adj ⟨a,by omega⟩ (Fin.last (a+1)) by
    rw [pathGraph_adj]; exact Or.inl rfl)

/-- From a supported literal prefix, many distinct actual physical children
are available. Includes the terminal child layer `r=a+1`. -/
theorem children_large (hΔ : 0 < Δ) (hmax : ∀ v, G.degree v ≤ Δ)
    (r : ℕ) (hr : 1 ≤ r) (hrj : r ≤ a+1) (p : Path G (a+1)) (hp : p ∈ H.paths) :
    R ≤ ((prefixFibre G H.paths (r-1) (by omega) (p.subpath (r-1) 0 (by omega))).image
      (fun q => q ⟨r,by omega⟩)).card := by
  let C := prefixFibre G H.paths (r-1) (by omega) (p.subpath (r-1) 0 (by omega))
  let P := C.image (fun q => q ⟨r,by omega⟩)
  have hc : R*Δ^(a+1-r) ≤ C.card := by
    have hh := H.prefix_large ⟨r-1,by omega⟩ p hp
    simpa only [show a-(r-1) = a+1-r by omega] using hh
  have hu : C.card ≤ P.card*Δ^(a+1-r) := by
    apply card_le_mul_fibres C P (fun q => q ⟨r,by omega⟩) _
      (fun q hq => mem_image.mpr ⟨q,hq,rfl⟩)
    intro x hx
    obtain ⟨q,hq,hqx⟩ := mem_image.mp hx
    have hsub : C.filter (fun t => t ⟨r,by omega⟩ = x) ⊆
        H.paths.filter (fun t => t.subpath r 0 (by omega) = q.subpath r 0 (by omega)) := by
      intro t ht
      obtain ⟨htC,htx⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨(mem_filter.mp htC).1,?_⟩
      apply Copy.ext
      intro i
      by_cases hi : i.val = r
      · simpa only [Path.subpath_apply,Nat.zero_add,hi] using htx.trans hqx.symm
      · have hh := congrArg (fun s : Path G (r-1) => s ⟨i.val,by have := i.isLt; omega⟩)
          ((mem_filter.mp htC).2.trans (mem_filter.mp hq).2.symm)
        simpa only [Path.subpath_apply,Nat.zero_add] using hh
    exact (card_le_card hsub).trans (restriction_fibre_le G Δ hmax (a+1) r 0 (by omega) H.paths _)
  exact (Nat.mul_le_mul_right_iff (pow_pos hΔ (a+1-r))).mp (hc.trans hu)

end Erdos571.SplitApex.Rich.RichFamily
