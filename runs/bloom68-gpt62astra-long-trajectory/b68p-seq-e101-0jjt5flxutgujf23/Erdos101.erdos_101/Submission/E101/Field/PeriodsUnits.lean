import Submission.E101.Field.PeriodsWalk

/-! # Rooted comparison units

Least wire in the lab enumeration in each component, least path code from
that root (empty at the root). These choices are Borel, not equivariant.
Rerooting preserves units only projectively, on **one component at a time**.
-/
namespace E101.Periods
open MeasureTheory
noncomputable section
variable {W : Type*} {E : Edges W} {v u u' : W → ℝ} {K : Subfield ℝ} {i j k : W}

def Connected (E : Edges W) (i j : W) : Prop := ∃ p, Path.On E i p j

theorem Connected.refl (i : W) : Connected E i i := ⟨[],rfl⟩
theorem Connected.edge (h : E i j k) : Connected E i j := ⟨_, Path.single h⟩
theorem Connected.symm (h : Connected E i j) (hs : SymmetricEdges E) : Connected E j i :=
  h.elim fun p hp => ⟨p.back,hp.back hs⟩
theorem Connected.trans (h : Connected E i j) (h' : Connected E j k) : Connected E i k :=
  h.elim fun p hp => h'.elim fun q hq => ⟨p ++ q,hp.append hq⟩

/-- A single injective lab enumeration suffices for wires and for paths. -/
def pathRank (r : W ↪ ℕ) : Path W ↪ ℕ :=
  let e := r.prodMap (r.prodMap r)
  ⟨fun p => Encodable.encode (p.map e), fun _ _ h => List.map_injective_iff.mpr e.injective (Encodable.encode_injective h)⟩

private theorem first_eq {A : Type*} (r : A ↪ ℕ) (s : Set A) (hs : s.Nonempty) (a : A) :
    Function.argminOn r s hs = a ↔ a ∈ s ∧ ∀ b ∈ s, r a ≤ r b := by
  constructor
  · rintro rfl; exact ⟨Function.argminOn_mem ..,fun _ hb => Function.argminOn_le _ _ hb⟩
  · rintro ⟨ha,h⟩; exact r.injective (le_antisymm (Function.argminOn_le _ _ ha) (h _ (Function.argminOn_mem ..)))

def root (r : W ↪ ℕ) (E : Edges W) (i : W) : W :=
  Function.argminOn r {a | Connected E a i} ⟨i,Connected.refl i⟩

theorem root_connected (r : W ↪ ℕ) (E : Edges W) (i : W) : Connected E (root r E i) i :=
  Function.argminOn_mem r {a | Connected E a i} _

theorem root_eq_iff (r : W ↪ ℕ) (E : Edges W) (i a : W) : root r E i = a ↔
    Connected E a i ∧ ∀ b, Connected E b i → r a ≤ r b := first_eq ..

theorem root_eq_of_connected (r : W ↪ ℕ) (hs : SymmetricEdges E) (h : Connected E i j) :
    root r E i = root r E j := by
  apply (root_eq_iff ..).2
  exact ⟨(root_connected ..).trans (h.symm hs),fun b hb => ((root_eq_iff r E j _).1 rfl).2 b (hb.trans h)⟩

open Classical in
def path (r : W ↪ ℕ) (E : Edges W) (i : W) : Path W :=
  if root r E i = i then [] else Function.argminOn (pathRank r) {p | Path.On E (root r E i) p i} (root_connected r E i)

theorem path_on (r : W ↪ ℕ) (E : Edges W) (i : W) : Path.On E (root r E i) (path r E i) i := by
  unfold path; split
  · assumption
  · exact Function.argminOn_mem (pathRank r) {p | Path.On E (root r E i) p i} _

def unit (r : W ↪ ℕ) (E : Edges W) (v : W → ℝ) (i : W) : ℝ := |(path r E i).weight v|

theorem unit_root (r : W ↪ ℕ) (hs : SymmetricEdges E) (i : W) : unit r E v (root r E i) = 1 := by
  simp only [unit,path,root_eq_of_connected r hs (root_connected r E i),if_true,Path.weight_nil,abs_one]

theorem unit_pos (r : W ↪ ℕ) (hr : RegularEdges E v) (i : W) : 0 < unit r E v i :=
  abs_pos.mpr ((path_on ..).weight_ne hr)

/-- Both interpolation coefficients use this orientation: a column at the
source is expressed using the target, not the other way around. -/
def coeff (v u : W → ℝ) (i j k : W) : ℝ := gain v i j k * u i / u j

def Normalized (K : Subfield ℝ) (E : Edges W) (v u : W → ℝ) : Prop :=
  ∀ ⦃i j k⦄, E i j k → coeff v u i j k ∈ K

theorem coeff_ne (hr : RegularEdges E v) (hu : ∀ i, u i ≠ 0) (h : E i j k) : coeff v u i j k ≠ 0 :=
  div_ne_zero (mul_ne_zero (hr h) (hu i)) (hu j)

theorem abs_mem_iff (K : Subfield ℝ) (a : ℝ) : |a| ∈ K ↔ a ∈ K := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,neg_mem_iff]

/-- Fundamental loop: root → i, then i → j with the reported witness,
then **backwards** from j to the very same root. No global spanning tree or
bound on component diameter. Also works with any specified pair of paths. -/
theorem normalized_of_paths {a : W} {p q : Path W} (hp : Path.On E a p i) (hq : Path.On E a q j)
    (h : E i j k) (hs : SymmetricEdges E)
    (test : ∀ {n : ℕ}, n ≤ p.length + 1 + q.length → ∀ c : Critical.ComparisonCycle W n,
      (∀ e, E (c.wire e) (c.target e) (c.third e)) → c.period v ∈ K) :
    gain v i j k * |p.weight v| / |q.weight v| ∈ K := by
  have loop := ((hp.append (Path.single h)).append (hq.back hs)).closed_weight (test (by simp; omega))
  have eqn : abs (gain v i j k * |p.weight v| / |q.weight v|) = |(p ++ [(i,j,k)] ++ q.back).weight v| := by
    simp [Path.weight_back,abs_mul,div_eq_mul_inv]; ring
  exact (abs_mem_iff ..).mp (eqn ▸ (abs_mem_iff ..).mpr loop)

theorem normalized_unit (r : W ↪ ℕ) (hs : SymmetricEdges E) (hc : ClosedIn K E v) :
    Normalized K E v (unit r E v) := by
  intro i j k h
  have hi := path_on r E i
  have hj := path_on r E j
  rw [← root_eq_of_connected r hs (.edge h)] at hj
  exact normalized_of_paths hi hj h hs (fun _ => hc)

/-- The ratio of two successful normalizations is constant in `ℝˣ/Kˣ`
along the component. This applies also to a pullback along a relabelling. -/
theorem ratio_mem (h : Connected E i j) (hr : RegularEdges E v)
    (hu : ∀ a, u a ≠ 0) (hu' : ∀ a, u' a ≠ 0) (a : Normalized K E v u) (b : Normalized K E v u') :
    (u' j / u j) / (u' i / u i) ∈ K := by
  obtain ⟨p,hp⟩ := h
  induction p generalizing i with
  | nil => obtain rfl : i = j := hp; simp [hu,hu']
  | cons e p ih =>
    obtain ⟨s,t,k⟩ := e
    obtain ⟨rfl,he,hp⟩ := hp
    have h := K.mul_mem (ih hp) (K.div_mem (a he) (b he))
    convert h using 1
    unfold coeff; field_simp [hu,hu',hr he]

section Borel
variable {Ω : Type*} [MeasurableSpace Ω] [Countable W] {G : Ω → Edges W}
    (hG : ∀ a b k, Measurable fun ω => G ω a b k)
include hG

omit [Countable W] in
theorem measurable_on (i : W) (p : Path W) (j : W) : Measurable fun ω => Path.On (G ω) i p j := by
  induction p generalizing i with
  | nil => exact measurable_const
  | cons e p ih => exact measurable_const.and ((hG ..).and (ih _))

theorem measurable_connected (i j : W) : Measurable fun ω => Connected (G ω) i j :=
  .exists fun p => measurable_on hG i p j

theorem measurable_root [MeasurableSpace W] (r : W ↪ ℕ) (i : W) : Measurable fun ω => root r (G ω) i := by
  apply measurable_to_countable'; intro j
  change MeasurableSet {ω | root r (G ω) i = j}; simp_rw [root_eq_iff]
  exact ((measurable_connected hG ..).and (.forall fun b => (measurable_connected hG b i).imp measurable_const)).setOf

/-- The chosen path is specified by countably many finite path tests; no
projection over real weights, no measurable selection of a spanning forest. -/
theorem measurable_path_eq (r : W ↪ ℕ) (i : W) (p : Path W) : Measurable fun ω => path r (G ω) i = p := by
  let : MeasurableSpace W := ⊤
  let : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  have ht (q : Path W) : Measurable fun ω => Path.On (G ω) (root r (G ω) i) q i :=
    (measurable_from_prod_countable_left (f := fun t : Ω × W => Path.On (G t.1) t.2 q i) fun j => measurable_on hG j q i).comp
      (measurable_id.prodMk (measurable_root hG r i))
  classical
  have test (ω) : path r (G ω) i = p ↔
      (root r (G ω) i = i ∧ [] = p) ∨ (root r (G ω) i ≠ i ∧ Path.On (G ω) (root r (G ω) i) p i ∧
        ∀ q, Path.On (G ω) (root r (G ω) i) q i → pathRank r p ≤ pathRank r q) := by
    by_cases h : root r (G ω) i = i
    · simp [path,h]
    · simpa only [path,if_false, h,ne_eq,not_false_eq_true,true_and,false_and,false_or,Set.mem_ofPred_eq] using
        first_eq (pathRank r) {p | Path.On (G ω) (root r (G ω) i) p i} (root_connected r (G ω) i) p
  simp_rw [test]; have m := (measurable_root hG r i).eq_const i
  exact (m.and measurable_const).or (m.not.and ((ht p).and (.forall fun q => (ht q).imp measurable_const)))

omit hG [Countable W] in
theorem measurable_weight {v : Ω → W → ℝ} (hv : ∀ i, Measurable fun ω => v ω i) (p : Path W) :
    Measurable fun ω => p.weight (v ω) := by
  induction p with
  | nil => exact measurable_const
  | cons e p ih => exact (((hv _).sub (hv _)).div ((hv _).sub (hv _))).mul ih

theorem measurable_unit (r : W ↪ ℕ) {v : Ω → W → ℝ} (hv : ∀ i, Measurable fun ω => v ω i) (i : W) :
    Measurable fun ω => unit r (G ω) (v ω) i := by
  intro s hs
  have eqn : (fun ω => unit r (G ω) (v ω) i) ⁻¹' s = ⋃ p : Path W,
      {ω | path r (G ω) i = p} ∩ {ω | |p.weight (v ω)| ∈ s} := by
    ext ω; exact ⟨fun h => Set.mem_iUnion.mpr ⟨_,rfl,h⟩, fun h => by
      obtain ⟨p,hp,hval⟩ := Set.mem_iUnion.mp h; change path r (G ω) i = p at hp
      change |(path r (G ω) i).weight (v ω)| ∈ s; rwa [hp]⟩
  rw [eqn]; exact .iUnion fun p => (measurable_path_eq hG r i p).setOf.inter ((measurable_weight hv p).abs hs)

end Borel
end
end E101.Periods
