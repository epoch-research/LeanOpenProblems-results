import Submission.E101.Weld.ArithmeticField
import Submission.E101.Weld.ArithmeticFinish
import Submission.E101.Weld.TileField

/-! # Handoff from the geometric weld on actual ambient marked rays

Read all rows of all kept tiles in **one** target seed. Select one rational
column per wire there. Descent produces the true two homogeneous relations
over `K`; a globally rational atlas, or even a rational column for every
*foreign* wire, is not an input. -/
namespace E101.Weld.Arithmetic
open Matrix Finset Local SubfieldTest Function
open scoped Classical NumberField
noncomputable section
variable {L K W P τ I : Type*} [Field L] [Field K] {m : ℕ}

private theorem row_down (φ : K →+* L) {x : Fin 2 → Vec m K} {y : Vec m K} {X : Fin 2 → Vec m L} {Y : Vec m L}
    (hi : ∀ i, ∃ d : Lˣ, X i = (d : L) • (φ ∘ x i)) (ho : ∃ e : Lˣ, Y = (e : L) • (φ ∘ y))
    (ind : LinearIndependent L X) (rel : ∃ c : Fin 2 → Lˣ, Y = ∑ i, (c i : L) • X i) :
    LinearIndependent K x ∧ ∃ a : Fin 2 → Kˣ, y = ∑ i, (a i : K) • x i := by
  choose d hd using hi; obtain ⟨e,he⟩ := ho; obtain ⟨c,hc⟩ := rel
  let f i := φ ∘ x i
  have eqX : X = d • f := funext hd
  have independent : LinearIndependent L f := (LinearIndependent.units_smul_iff f d).mp (eqX ▸ ind)
  let a i := e⁻¹ * c i * d i
  have eqn : φ ∘ y = ∑ i, (a i : L) • f i := calc
    _ = ((e⁻¹ : Lˣ) : L) • Y := by rw [he,Units.val_inv_eq_inv_val,inv_smul_smul₀ e.ne_zero]
    _ = _ := by rw [hc,smul_sum]; apply sum_congr rfl; intro i _; rw [hd,smul_smul,smul_smul]; simp [a,f,mul_assoc]
  obtain ⟨ii,A,_,hA⟩ := descend_combination φ independent eqn
  exact ⟨ii,A,hA⟩

/-- Totalize only outside the tested field form. All uses on native or
retained list wires are identified with `part` by `reference_spec`. -/
def reference [NeZero m] (φ : K →+* L) (q : Vec m L) : Vec m K :=
  if part φ q = 0 then fun _ => 1 else part φ q

theorem reference_ne_zero [NeZero m] (φ : K →+* L) (q : Vec m L) : reference φ q ≠ 0 := by
  unfold reference; split
  · intro h; exact one_ne_zero (congrFun h (0 : Fin m))
  · assumption

theorem reference_spec [NeZero m] (φ : K →+* L) {q : Vec m L} (h : Rational φ q) (nz : q ≠ 0) :
    reference φ q = part φ q ∧ ∃ d : Lˣ, q = (d : L) • (φ ∘ reference φ q) := by
  have e : reference φ q = part φ q := if_neg (part_ne_zero φ h nz)
  obtain ⟨c,hc,eq⟩ := part_spec φ h
  exact ⟨e,Units.mk0 c hc,e ▸ eq⟩

variable [NeZero m] {φ : K →+* L} {D : Patch W P} {A η : ℝ} {s r N e b d n : ℕ} {G : Tile → Bool} {o : Tile}
  {C : Catalogue τ I K m} (J : Atlas D A s G C φ)

private def nativeBlock {w z : Tile} (hw : G w = true) (hz : G z = true) (native : J.Native w z) :
    Block C (fun i => reference φ (J.read w i)) := by
  have ex (i : W) (hi : i ∈ D.wires A s z) : ∃ c : Kˣ, reference φ (J.read w i) =
      (c : K) • (J.relative w z : Mat m K).mulVec (J.x z i) := by
    have h := J.inside hw hz native hi
    have nz := J.nonzero _ hw _ (mem_filter.mp hi).1
    obtain ⟨_,_,eq⟩ := J.placed _ hw _ hz _ hi
    obtain ⟨a,ha,place⟩ := rational_comparison φ nz native h eq
    exact ⟨Units.mk0 a ha,((reference_spec φ h nz).1).trans place⟩
  let scale i := if h : i ∈ D.wires A s z then (ex i h).choose else 1
  exact ⟨⟨J.key z,J.member z hz⟩,D.wires A s z,J.num z,J.maps z hz,J.inj z hz,J.relative w z,scale,
    fun i hi => by simpa only [scale,dif_pos hi,Labeling.x] using (ex i hi).choose_spec⟩

/-- Role convention: `0,1` are the inputs; `2,3` are the outputs. -/
abbrev inRole (i : Fin 2) : Fin 4 := Fin.castAdd 2 i
abbrev outRole (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

abbrev keptRows (D : Patch W P) (s : ℕ) (G : Tile → Bool) (o : Tile) (n d : ℕ) (η : ℝ) :=
  (D.kept s G o n d η).biUnion (D.rows s)

/-- Ambient rank two and the given signed nonzero additions on the actual
marked rays. This is only required on the retained rows. -/
def Marked (D : Patch W P) (read : W → Vec m L) (rows : Finset P) := ∀ p ∈ rows,
  LinearIndependent L (fun j => read (D.slot p (inRole j))) ∧ ∀ k, ∃ c : Fin 2 → Lˣ,
    read (D.slot p (outRole k)) = ∑ j, (c j : L) • read (D.slot p (inRole j))

variable [NumberField K]

/-- Rational table of the *entire named row set* in the chosen reference,
not an unrelated realization with the same local pencil ratios. -/
structure CropTable (J : Atlas D A s G C φ) (w : Tile) (U : Finset P) where
  table : Table K W U m
  coord : ∀ i, table.q i = reference φ (J.read w i)
  inp : ∀ p j, table.input p j = D.slot p (inRole j)
  out : ∀ p k, table.output p k = D.slot p (outRole k)
  read : ∀ p ∈ U, ∀ a, ∃ h : Lˣ, J.read w (D.slot p a) = (h : L) • (φ ∘ table.q (D.slot p a))
  matched : ∀ p, table.Matched C p

/-- The arithmetic table for any chosen seed, by the existing finite
geometric weld. No assumption of lattice equality is made in this adapter. -/
theorem crop_table (H : D.Run A s G r N e d n η) (broad : C.Broad b) (cost : m*b ≤ e)
    {w : Tile} (hw : w ∈ D.kept s G o n d η) (mark : Marked D (J.read w) (keptRows D s G o n d η)) :
    Nonempty (CropTable J w (keptRows D s G o n d η)) := by
  let U := keptRows D s G o n d η
  let x i := reference φ (J.read w i)
  let input (p : U) j := D.slot p (inRole j)
  let output (p : U) k := D.slot p (outRole k)
  have read (p) (hp : p ∈ U) (a : Fin 4) : ∃ h : Lˣ, J.read w (D.slot p a) = (h : L) • (φ ∘ x (D.slot p a)) := by
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    have hi := D.slot_listed H.quality.width H.quality.size hp a
    exact (reference_spec φ (J.inside (H.good hw) (H.good hz) (J.seed_native H broad cost hw hz) hi)
      (J.nonzero _ (H.good hw) _ (mem_filter.mp hi).1)).2
  have relations (p : U) (k) := row_down φ (fun i => read p p.property (inRole i)) (read p p.property (outRole k))
    (mark p p.property).1 ((mark p p.property).2 k)
  choose c rel using fun (p : U) k => (relations p k).2
  let R : Table K W U m := ⟨x,fun i => reference_ne_zero φ (J.read w i),input,output,c,fun p => (relations p 0).1,rel⟩
  refine ⟨⟨R,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,read,?_⟩⟩; intro p
  obtain ⟨z,hz,hp⟩ := mem_biUnion.mp p.property
  let B := nativeBlock J (H.good hw) (H.good hz) (J.seed_native H broad cost hw hz)
  refine ⟨B,?_,fun v hv => (J.all_places H broad cost hw hz).2 v (fun h => hv (exceptions_sub C h))⟩
  rintro _ (⟨j,rfl⟩ | ⟨k,rfl⟩)
  · exact D.slot_listed H.quality.width H.quality.size hp (inRole j)
  · exact D.slot_listed H.quality.width H.quality.size hp (outRole k)

end
end E101.Weld.Arithmetic
