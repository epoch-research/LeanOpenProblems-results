import FormalConjecturesUtil
import Submission.RootedGraph

/-!
# Physical packings of rooted graph copies

A rooted copy is an injective graph homomorphism with prescribed values on `R`.
`Ample F G w t` means that `t` such copies share the root map `w` and have
pairwise disjoint **sets of nonroot images**. Disjointness is physical: images
of different nonroot roles in different copies must also be distinct.

The power equivalence uses independent roots. For `t = 0`, ampleness is
vacuous, whereas a copy of the zero-petal power still requires an injective
root map. The statements below keep this distinction explicit.

The packing and counting lemmas are purely combinatorial. In particular,
no independence or disjointness between different root fibres is assumed.
-/

namespace Erdos571.RootedPacking

open SimpleGraph

universe uR uU uV uP uI

variable {R : Type uR} {U : Type uU} {V : Type uV} {P : Type uP}
variable {F : SimpleGraph (R ⊕ U)} {G : SimpleGraph V} {w : R → V}

/-- A copy has the prescribed labelled root images. -/
def HasRoots (f : Copy F G) (w : R → V) : Prop :=
  ∀ r, f (.inl r) = w r

/-- Rooted copies are copies, not necessarily induced embeddings. -/
abbrev RootedCopy (F : SimpleGraph (R ⊕ U)) (G : SimpleGraph V) (w : R → V) :=
  {f : Copy F G // HasRoots f w}

/-- The root map of a copy. -/
def rootMap (f : Copy F G) : R → V := fun r => f (.inl r)

theorem rootMap_injective (f : Copy F G) : Function.Injective (rootMap f) :=
  f.injective.comp Sum.inl_injective

theorem HasRoots.injective {f : Copy F G} (hf : HasRoots f w) :
    Function.Injective w := by
  intro r s h
  exact Sum.inl_injective (f.injective ((hf r).trans (h.trans (hf s).symm)))

/-- The physical set of vertices used by the nonroots of a copy. -/
def nonrootImage (f : Copy F G) : Set V :=
  Set.range (fun u : U => f (.inr u))

@[simp] theorem mem_nonrootImage (f : Copy F G) (v : V) :
    v ∈ nonrootImage f ↔ ∃ u : U, f (.inr u) = v := Iff.rfl

/-- Internal disjointness compares all pairs of nonroot roles, not just equal roles. -/
def InternallyDisjoint (c : P → Copy F G) : Prop :=
  Pairwise (fun i j => Disjoint (nonrootImage (c i)) (nonrootImage (c j)))

theorem internallyDisjoint_iff (c : P → Copy F G) :
    InternallyDisjoint c ↔
      ∀ i j, i ≠ j → ∀ u v : U, c i (.inr u) ≠ c j (.inr v) := by
  constructor
  · intro h i j hij u v huv
    exact Set.disjoint_left.mp (h hij) ⟨u, rfl⟩ ⟨v, huv.symm⟩
  · intro h i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    exact h i j hij u v hv.symm

/-- Nonroots of a rooted copy never hit any of its prescribed roots. -/
theorem nonrootImage_disjoint_roots {f : Copy F G} (hf : HasRoots f w) :
    Disjoint (nonrootImage f) (Set.range w) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨r, hr⟩
  have h : (Sum.inl r : R ⊕ U) = .inr u :=
    f.injective ((hf r).trans hr)
  cases h

/-- `t` copies with common labelled roots and pairwise physically disjoint interiors.
No injectivity of `w` is built into this definition; at `t = 0` it is vacuous. -/
def Ample (F : SimpleGraph (R ⊕ U)) (G : SimpleGraph V) (w : R → V) (t : ℕ) : Prop :=
  ∃ c : Fin t → Copy F G, (∀ i, HasRoots (c i) w) ∧ InternallyDisjoint c

/-- A copy of the rooted power whose root map is exactly `w`. -/
def HasRootedPower (F : SimpleGraph (R ⊕ U)) (G : SimpleGraph V)
    (w : R → V) (t : ℕ) : Prop :=
  ∃ f : Copy (RootedGraph.power F (Fin t)) G, HasRoots f w

@[simp] theorem ample_zero (F : SimpleGraph (R ⊕ U)) (G : SimpleGraph V)
    (w : R → V) : Ample F G w 0 := by
  refine ⟨Fin.elim0, ?_, ?_⟩
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0

theorem Ample.root_injective {t : ℕ} (h : Ample F G w t) (ht : 0 < t) :
    Function.Injective w := by
  obtain ⟨c, hc, _⟩ := h
  exact (hc ⟨0, ht⟩).injective

/-- Restrict a physical packing to fewer petals. -/
theorem Ample.mono {s t : ℕ} (h : Ample F G w t) (hst : s ≤ t) :
    Ample F G w s := by
  obtain ⟨c, hc, hd⟩ := h
  refine ⟨fun i => c (Fin.castLE hst i), fun i => hc _, ?_⟩
  intro i j hij
  exact hd (fun h => hij (Fin.castLE_injective hst h))

/-- Glue physically disjoint copies along their roots. Root independence is not
needed in this direction, because `power` omits root-root edges. -/
def glueCopy (w : R → V) (hw : Function.Injective w) (c : P → Copy F G)
    (hc : ∀ i, HasRoots (c i) w) (hd : InternallyDisjoint c) :
    Copy (RootedGraph.power F P) G where
  toHom := {
    toFun := Sum.elim w (fun p : P × U => c p.1 (.inr p.2))
    map_rel' := by
      rintro (r | ⟨i, u⟩) (s | ⟨j, v⟩) h
      · exact h.elim
      · change G.Adj (w r) (c j (.inr v))
        rw [← hc j r]
        exact (c j).toHom.map_rel' h
      · change G.Adj (c i (.inr u)) (w s)
        rw [← hc i s]
        exact (c i).toHom.map_rel' h
      · obtain ⟨rfl, h⟩ := h
        exact (c i).toHom.map_rel' h }
  injective' := by
    rintro (r | ⟨i, u⟩) (s | ⟨j, v⟩) h
    · exact congrArg Sum.inl (hw h)
    · have he : (Sum.inl r : R ⊕ U) = .inr v :=
        (c j).injective ((hc j r).trans h)
      cases he
    · have he : (Sum.inr u : R ⊕ U) = .inl s :=
        (c i).injective (h.trans (hc i s).symm)
      cases he
    · by_cases hij : i = j
      · subst j
        have huv : u = v := Sum.inr_injective ((c i).injective h)
        subst v
        rfl
      · exact ((internallyDisjoint_iff c).mp hd i j hij u v h).elim

@[simp] theorem glueCopy_root (hw : Function.Injective w) (c : P → Copy F G)
    (hc : ∀ i, HasRoots (c i) w) (hd : InternallyDisjoint c) (r : R) :
    glueCopy w hw c hc hd (.inl r) = w r := rfl

@[simp] theorem glueCopy_nonroot (hw : Function.Injective w) (c : P → Copy F G)
    (hc : ∀ i, HasRoots (c i) w) (hd : InternallyDisjoint c) (i : P) (u : U) :
    glueCopy w hw c hc hd (.inr (i, u)) = c i (.inr u) := rfl

/-- The petals of an injective copy of a power are physically internally disjoint. -/
theorem powerPetals_internallyDisjoint (hF : RootedGraph.RootsIndependent F)
    (f : Copy (RootedGraph.power F P) G) :
    InternallyDisjoint (fun i => f.comp (RootedGraph.petalCopy F hF i)) := by
  apply (internallyDisjoint_iff _).mpr
  intro i j hij u v h
  change f (.inr (i, u)) = f (.inr (j, v)) at h
  exact hij (congrArg Prod.fst (Sum.inr_injective (f.injective h)))

theorem Ample.hasRootedPower {t : ℕ} (h : Ample F G w t)
    (hw : Function.Injective w) : HasRootedPower F G w t := by
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨glueCopy w hw c hc hd, fun _ => rfl⟩

theorem HasRootedPower.ample {t : ℕ} (h : HasRootedPower F G w t)
    (hF : RootedGraph.RootsIndependent F) : Ample F G w t := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => f.comp (RootedGraph.petalCopy F hF i), ?_,
    powerPetals_internallyDisjoint hF f⟩
  intro i r
  exact hf r

/-- The fixed-root equivalence is valid even at zero, provided the roots inject. -/
theorem ample_iff_rootedPower (hF : RootedGraph.RootsIndependent F)
    (hw : Function.Injective w) (t : ℕ) :
    Ample F G w t ↔ HasRootedPower F G w t :=
  ⟨fun h => h.hasRootedPower hw, fun h => h.ample hF⟩

/-- With at least one petal, ampleness itself forces root injectivity. -/
theorem ample_iff_rootedPower_of_pos (hF : RootedGraph.RootsIndependent F)
    {t : ℕ} (ht : 0 < t) : Ample F G w t ↔ HasRootedPower F G w t :=
  ⟨fun h => h.hasRootedPower (h.root_injective ht), fun h => h.ample hF⟩

/-- The zero-petal power is an edgeless graph on the roots. -/
@[simp] theorem rootedPower_zero_iff :
    HasRootedPower F G w 0 ↔ Function.Injective w := by
  constructor
  · rintro ⟨f, hf⟩
    exact hf.injective
  · intro hw
    exact (ample_zero F G w).hasRootedPower hw

/-- An unrooted power copy induces an injective root map, including when `t = 0`. -/
theorem isContained_power_iff (hF : RootedGraph.RootsIndependent F) (t : ℕ) :
    (RootedGraph.power F (Fin t)).IsContained G ↔
      ∃ w : R → V, Function.Injective w ∧ Ample F G w t := by
  constructor
  · rintro ⟨f⟩
    refine ⟨rootMap f, rootMap_injective f, ?_⟩
    exact (show HasRootedPower F G (rootMap f) t from ⟨f, fun _ => rfl⟩).ample hF
  · rintro ⟨w, hw, h⟩
    obtain ⟨f, _⟩ := h.hasRootedPower hw
    exact ⟨f⟩

/-- No power is equivalent to no ample injective root map, for every `t`. -/
theorem not_isContained_power_iff (hF : RootedGraph.RootsIndependent F) (t : ℕ) :
    ¬ (RootedGraph.power F (Fin t)).IsContained G ↔
      ∀ w : R → V, Function.Injective w → ¬ Ample F G w t := by
  rw [isContained_power_iff hF t]
  simp only [not_exists, not_and]

/-- At positive `t` one may quantify over all root maps without a qualifier. -/
theorem isContained_power_iff_of_pos (hF : RootedGraph.RootsIndependent F)
    {t : ℕ} (ht : 0 < t) :
    (RootedGraph.power F (Fin t)).IsContained G ↔ ∃ w : R → V, Ample F G w t := by
  rw [isContained_power_iff hF t]
  exact ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, h.root_injective ht, h⟩⟩

theorem not_isContained_power_iff_of_pos (hF : RootedGraph.RootsIndependent F)
    {t : ℕ} (ht : 0 < t) :
    ¬ (RootedGraph.power F (Fin t)).IsContained G ↔
      ∀ w : R → V, ¬ Ample F G w t := by
  rw [isContained_power_iff_of_pos hF ht]
  exact not_exists

/- ## Avoiding finitely many physical vertices -/

/-- A forbidden vertex can hit at most one member of a pairwise disjoint family.
No finiteness or nonemptiness of the individual sets is required. -/
theorem exists_disjoint_of_card_lt {t : ℕ} (A : Fin t → Set V)
    (hA : Pairwise (fun i j => Disjoint (A i) (A j)))
    (S : Finset V) (hS : S.card < t) :
    ∃ i, Disjoint (A i) (S : Set V) := by
  classical
  by_contra h
  have hhit (i : Fin t) : ∃ v : S, (v : V) ∈ A i := by
    by_contra hno
    apply h
    refine ⟨i, Set.disjoint_left.mpr ?_⟩
    intro v hv hvS
    exact hno ⟨⟨v, hvS⟩, hv⟩
  choose v hv using hhit
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    apply Set.disjoint_left.mp (hA hne) (hv i)
    simpa only [hij] using hv j
  have hcard := Fintype.card_le_of_injective v hinj
  have : t ≤ S.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using hcard
  omega

/-- Greedy petal selection. Only nonroot images avoid `S`; roots may lie in `S`.
The hypothesis concerns this one reservoir, not any other root fibre. -/
theorem InternallyDisjoint.exists_petal_avoiding {t : ℕ} {c : Fin t → Copy F G}
    (hc : InternallyDisjoint c) (S : Finset V) (hS : S.card < t) :
    ∃ i, Disjoint (nonrootImage (c i)) (S : Set V) :=
  exists_disjoint_of_card_lt (fun i => nonrootImage (c i)) hc S hS

/-- An ample root fibre supplies a copy avoiding any smaller forbidden nonroot set. -/
theorem Ample.exists_copy_avoiding {t : ℕ} (h : Ample F G w t)
    (S : Finset V) (hS : S.card < t) :
    ∃ f : Copy F G, HasRoots f w ∧ Disjoint (nonrootImage f) (S : Set V) := by
  obtain ⟨c, hc, hd⟩ := h
  obtain ⟨i, hi⟩ := hd.exists_petal_avoiding S hS
  exact ⟨c i, hc i, hi⟩

/- ## Maximal packings and small covers -/

variable {I : Type uI}

/-- A physical packing in an indexed family of sets. Indices need not be
injective: repeated empty supports are disjoint, just as empty interiors of
rooted copies are. For nonempty supports, disjointness forces distinct indices. -/
def HasPacking (A : I → Set V) (t : ℕ) : Prop :=
  ∃ c : Fin t → I, Pairwise (fun i j => Disjoint (A (c i)) (A (c j)))

@[simp] theorem hasPacking_zero (A : I → Set V) : HasPacking A 0 := by
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact i.elim0

theorem HasPacking.mono {A : I → Set V} {s t : ℕ} (h : HasPacking A t)
    (hst : s ≤ t) : HasPacking A s := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i => c (Fin.castLE hst i), ?_⟩
  intro i j hij
  exact hc (fun h => hij (Fin.castLE_injective hst h))

/-- Ampleness is exactly a packing of the nonroot supports in the rooted-copy fibre. -/
theorem ample_iff_hasPacking (t : ℕ) :
    Ample F G w t ↔
      HasPacking (fun f : RootedCopy F G w => nonrootImage f.val) t := by
  constructor
  · rintro ⟨c, hc, hd⟩
    exact ⟨fun i => ⟨c i, hc i⟩, hd⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => (c i).val, fun i => (c i).property, hc⟩

/-- A family with no `t`-packing has a maximal packing of length less than `t`.
Every member meets a selected member. The index type and supports may be infinite.
The proof maximizes the length among the finitely many possible lengths below `t`. -/
theorem exists_maximal_packing (A : I → Set V) {t : ℕ} (hno : ¬ HasPacking A t) :
    ∃ n < t, ∃ c : Fin n → I,
      Pairwise (fun i j => Disjoint (A (c i)) (A (c j))) ∧
        ∀ i : I, ∃ j : Fin n, ¬ Disjoint (A i) (A (c j)) := by
  classical
  have ht : 0 < t := by
    by_contra ht
    have heq : t = 0 := Nat.eq_zero_of_not_pos ht
    subst t
    exact hno (hasPacking_zero A)
  let L := (Finset.range t).filter (HasPacking A)
  have hzero : 0 ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hasPacking_zero A⟩
  let n := L.max' ⟨0, hzero⟩
  have hn : n ∈ L := Finset.max'_mem L ⟨0, hzero⟩
  obtain ⟨hnrange, c, hc⟩ := Finset.mem_filter.mp hn
  have hnlt : n < t := Finset.mem_range.mp hnrange
  have hmax : ¬ HasPacking A (n + 1) := by
    intro h
    by_cases hlt : n + 1 < t
    · have hmem : n + 1 ∈ L :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h⟩
      have hle : n + 1 ≤ n := Finset.le_max' L _ hmem
      omega
    · have heq : n + 1 = t := by omega
      exact hno (heq ▸ h)
  refine ⟨n, hnlt, c, hc, ?_⟩
  intro i
  by_contra hhit
  push Not at hhit
  apply hmax
  refine ⟨Fin.cons i c, ?_⟩
  rw [pairwise_fin_succ_iff]
  simpa only [Fin.cons_zero, Fin.cons_succ] using
    And.intro (fun j => (hhit j).symm) (And.intro hhit hc)

/-- Bounded-size finite hyperedges with no `t` pairwise disjoint members have a
vertex cover of size at most `a * (t - 1)`. This even allows an infinite family
of finite hyperedges. Neither a nonempty-support assumption nor `0 < t` is
needed: the no-packing hypothesis already handles both degenerate cases. -/
theorem exists_small_hitting_set (E : I → Finset V) {a t : ℕ}
    (hsize : ∀ i, (E i).card ≤ a)
    (hno : ¬ HasPacking (fun i => (E i : Set V)) t) :
    ∃ S : Finset V, S.card ≤ a * (t - 1) ∧
      ∀ i : I, ∃ v ∈ S, v ∈ E i := by
  classical
  obtain ⟨n, hn, c, _, hmax⟩ :=
    exists_maximal_packing (fun i => (E i : Set V)) hno
  let S := Finset.univ.biUnion (fun j : Fin n => E (c j))
  have hcard : S.card ≤ n * a := by
    calc
      S.card ≤ ∑ j : Fin n, (E (c j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n, a := Finset.sum_le_sum (fun j _ => hsize (c j))
      _ = n * a := by simp
  have hn' : n ≤ t - 1 := by omega
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ n * a := hcard
      _ ≤ (t - 1) * a := Nat.mul_le_mul_right a hn'
      _ = a * (t - 1) := Nat.mul_comm _ _
  · intro i
    obtain ⟨j, hj⟩ := hmax i
    obtain ⟨v, hvi, hvj⟩ := Set.not_disjoint_iff.mp hj
    exact ⟨v, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj⟩, hvi⟩

/- ## Finite nonroot supports -/

section FiniteNonroots

variable [Fintype U] [DecidableEq V]

/-- The finite physical nonroot image, with no multiplicities or role tags. -/
def nonrootFinset (f : Copy F G) : Finset V :=
  Finset.univ.image (fun u : U => f (.inr u))

@[simp] theorem mem_nonrootFinset (f : Copy F G) (v : V) :
    v ∈ nonrootFinset f ↔ ∃ u : U, f (.inr u) = v := by
  simp [nonrootFinset]

@[simp] theorem coe_nonrootFinset (f : Copy F G) :
    (nonrootFinset f : Set V) = nonrootImage f := by
  ext v
  simp

@[simp] theorem card_nonrootFinset (f : Copy F G) :
    (nonrootFinset f).card = Fintype.card U := by
  have hinj : Function.Injective (fun u : U => f (.inr u)) :=
    f.injective.comp Sum.inr_injective
  rw [nonrootFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ]

theorem internallyDisjoint_iff_finset (c : P → Copy F G) :
    InternallyDisjoint c ↔
      Pairwise (fun i j => Disjoint (nonrootFinset (c i)) (nonrootFinset (c j))) := by
  simp only [InternallyDisjoint, ← Finset.disjoint_coe, coe_nonrootFinset]

/-- A non-ample root fibre has a small set hitting every copy in a nonroot role.
Only the nonroot type needs to be finite; neither roots nor host need be finite. -/
theorem exists_cover_of_not_ample {t : ℕ} (hno : ¬ Ample F G w t) :
    ∃ S : Finset V, S.card ≤ Fintype.card U * (t - 1) ∧
      ∀ f : Copy F G, HasRoots f w → ∃ u : U, f (.inr u) ∈ S := by
  have hp : ¬ HasPacking
      (fun f : RootedCopy F G w => (nonrootFinset f.val : Set V)) t := by
    simpa only [coe_nonrootFinset, ← ample_iff_hasPacking] using hno
  obtain ⟨S, hS, hcover⟩ := exists_small_hitting_set
    (fun f : RootedCopy F G w => nonrootFinset f.val)
    (fun f => le_of_eq (card_nonrootFinset f.val)) hp
  refine ⟨S, hS, ?_⟩
  intro f hf
  obtain ⟨v, hvS, hv⟩ := hcover ⟨f, hf⟩
  obtain ⟨u, hu⟩ := (mem_nonrootFinset f v).mp hv
  exact ⟨u, hu.symm ▸ hvS⟩

end FiniteNonroots

/- ## Finite arrays and bounded completions -/

section Arrays

variable [Fintype U] [DecidableEq V]

/-- The finite-array form of the cover lemma. The supports are ranges in `V`,
not sets of tagged pairs `(role, vertex)`. Arrays need not even be injective. -/
theorem exists_array_cover (C : Finset I) (x : I → U → V) {t : ℕ}
    (hno : ¬ HasPacking (fun c : C => Set.range (x c)) t) :
    ∃ S : Finset V, S.card ≤ Fintype.card U * (t - 1) ∧
      ∀ c ∈ C, ∃ u : U, x c u ∈ S := by
  have hsize (c : C) : (Finset.univ.image (x c)).card ≤ Fintype.card U := by
    calc
      (Finset.univ.image (x c)).card ≤ (Finset.univ : Finset U).card :=
        Finset.card_image_le
      _ = Fintype.card U := Finset.card_univ
  have hp : ¬ HasPacking (fun c : C => (Finset.univ.image (x c) : Set V)) t := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hno
  obtain ⟨S, hS, hcover⟩ := exists_small_hitting_set
    (fun c : C => Finset.univ.image (x c)) hsize hp
  refine ⟨S, hS, ?_⟩
  intro c hc
  obtain ⟨v, hvS, hv⟩ := hcover ⟨c, hc⟩
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hv
  exact ⟨u, hu.symm ▸ hvS⟩

/-- A cover of size `s` and at most `B` completions for each fixed role and
physical vertex bound a finite family by `s * |U| * B`. -/
theorem card_le_cover_mul (C : Finset I) (x : I → U → V) (S : Finset V) {B : ℕ}
    (hcover : ∀ c ∈ C, ∃ u : U, x c u ∈ S)
    (hB : ∀ (u : U) (v : V), (C.filter (fun c => x c u = v)).card ≤ B) :
    C.card ≤ S.card * Fintype.card U * B := by
  classical
  have hsub : C ⊆ S.biUnion (fun v =>
      Finset.univ.biUnion (fun u : U => C.filter (fun c => x c u = v))) := by
    intro c hc
    obtain ⟨u, hu⟩ := hcover c hc
    exact Finset.mem_biUnion.mpr ⟨x c u, hu,
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩
  calc
    C.card ≤ (S.biUnion (fun v =>
        Finset.univ.biUnion (fun u : U => C.filter (fun c => x c u = v)))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (Finset.univ.biUnion
        (fun u : U => C.filter (fun c => x c u = v))).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ S, ∑ u : U, (C.filter (fun c => x c u = v)).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _v ∈ S, ∑ _u : U, B :=
      Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => hB u v))
    _ = S.card * Fintype.card U * B := by simp [Nat.mul_assoc]

/-- No `t` physically disjoint arrays, together with bounded fixed-role
completions, gives the `a²(t-1)B` bound, where `a = |U|`. This does not assume
independence, distinct role classes, or injectivity of the arrays. -/
theorem card_le_of_no_array_packing (C : Finset I) (x : I → U → V) {t B : ℕ}
    (hno : ¬ HasPacking (fun c : C => Set.range (x c)) t)
    (hB : ∀ (u : U) (v : V), (C.filter (fun c => x c u = v)).card ≤ B) :
    C.card ≤ (Fintype.card U) ^ 2 * (t - 1) * B := by
  obtain ⟨S, hS, hcover⟩ := exists_array_cover C x hno
  calc
    C.card ≤ S.card * Fintype.card U * B := card_le_cover_mul C x S hcover hB
    _ ≤ (Fintype.card U * (t - 1)) * Fintype.card U * B :=
      Nat.mul_le_mul_right B (Nat.mul_le_mul_right (Fintype.card U) hS)
    _ = (Fintype.card U) ^ 2 * (t - 1) * B := by ring

/-- Contrapositive counting-to-packing criterion with its completion hypothesis explicit. -/
theorem hasPacking_of_card_gt (C : Finset I) (x : I → U → V) {t B : ℕ}
    (hB : ∀ (u : U) (v : V), (C.filter (fun c => x c u = v)).card ≤ B)
    (hlarge : (Fintype.card U) ^ 2 * (t - 1) * B < C.card) :
    HasPacking (fun c : C => Set.range (x c)) t := by
  by_contra hno
  exact (not_lt_of_ge (card_le_of_no_array_packing C x hno hB)) hlarge

end Arrays

/- ## Counting rooted graph copies -/

section CountingCopies

variable [Fintype U] [DecidableEq V]

/-- A finite family in one non-ample root fibre has at most `a²(t-1)B` members
when fixing any nonroot role and physical vertex leaves at most `B` completions.
Copies are labelled injective graph homomorphisms, not just their image sets. -/
theorem card_copies_le_of_not_ample (C : Finset (Copy F G)) {t B : ℕ}
    (hroots : ∀ f ∈ C, HasRoots f w) (hno : ¬ Ample F G w t)
    (hB : ∀ (u : U) (v : V), (C.filter (fun f => f (.inr u) = v)).card ≤ B) :
    C.card ≤ (Fintype.card U) ^ 2 * (t - 1) * B := by
  apply card_le_of_no_array_packing C (fun f u => f (.inr u)) ?_ hB
  rintro ⟨c, hc⟩
  apply hno
  exact ⟨fun i => (c i).val, fun i => hroots _ (c i).property, hc⟩

/-- The graph-free version, quantifying over arbitrary prescribed root maps.
Positivity is explicit so that absence of a zero-petal power is not confused
with the (always false) absence of zero-ampleness. -/
theorem card_copies_le_of_power_free (C : Finset (Copy F G)) {t B : ℕ}
    (hF : RootedGraph.RootsIndependent F) (ht : 0 < t)
    (hfree : (RootedGraph.power F (Fin t)).Free G)
    (hroots : ∀ f ∈ C, HasRoots f w)
    (hB : ∀ (u : U) (v : V), (C.filter (fun f => f (.inr u) = v)).card ≤ B) :
    C.card ≤ (Fintype.card U) ^ 2 * (t - 1) * B :=
  card_copies_le_of_not_ample C hroots
    ((not_isContained_power_iff_of_pos hF ht).mp hfree w) hB

end CountingCopies

end Erdos571.RootedPacking
