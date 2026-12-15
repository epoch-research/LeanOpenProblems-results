import Submission.Tail
import Submission.Frame
/-! # Selecting a small-field split slice with negative projection -/
noncomputable section
namespace Erdos1083
open Module

namespace PatchPrep
open FramePrep (Signed)
variable {K I X Y : Type} [Field K] {F : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}

private lemma fixed_span {v : X → I → K} (h : ∀ i, Over F (v i)) :
    DefOver F (Submodule.span K (Set.range v)) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨Submodule.subset_span ⟨i, rfl⟩, h i⟩

private lemma ann_span {v : X → I → K} {x : I → K} (h : ∀ i, B x (v i) = 0) :
    x ∈ ann B (Submodule.span K (Set.range v)) := by
  change Submodule.span K (Set.range v) ≤ LinearMap.ker (B x)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

/-- A positive and a negative orthonormal family, mutually orthogonal.
We use this both for the full frame and after reducing the tail to one line. -/
private structure Block (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (W : Plane I K)
    (e : X → I → K) (n : Y → I → K) : Prop where
  symm : B.IsSymm
  pos : Signed F B W 1 e
  neg : Signed F B W (-1) n
  cross : ∀ i j, B (e i) (n j) = 0

private abbrev plane (e : X → I → K) (n : Y → I → K) : Plane I K :=
  Submodule.span K (Set.range (Sum.elim e n))

private lemma emem (e : X → I → K) (n : Y → I → K) (i : X) : e i ∈ plane e n :=
  Submodule.subset_span ⟨Sum.inl i, rfl⟩

private lemma nmem (e : X → I → K) (n : Y → I → K) (j : Y) : n j ∈ plane e n :=
  Submodule.subset_span ⟨Sum.inr j, rfl⟩

private def project [Fintype X] [Fintype Y] (B : LinearMap.BilinForm K (I → K))
    (e : X → I → K) (n : Y → I → K) (x : I → K) : I → K :=
  (∑ i, B x (e i) • e i) - ∑ j, B x (n j) • n j

private lemma project_mem [Fintype X] [Fintype Y] (B : LinearMap.BilinForm K (I → K))
    (e : X → I → K) (n : Y → I → K) (x : I → K) : project B e n x ∈ plane e n :=
  (plane e n).sub_mem
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (emem e n i))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (nmem e n j))

namespace Block
variable {e : X → I → K} {n : Y → I → K} (h : Block F B W e n)
include h

private lemma rev (j : Y) (i : X) : B (n j) (e i) = 0 := h.symm.eq_iff.mp (h.cross i j)

private lemma sub : plane e n ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i | j, rfl⟩
  · exact h.pos.mem i
  · exact h.neg.mem j

private lemma fixed : DefOver F (plane e n) := by
  apply fixed_span
  rintro (i | j)
  · exact h.pos.overF i
  · exact h.neg.overF j

variable [Fintype X] [Fintype Y]

private lemma dim : finrank K (plane e n) = Fintype.card X + Fintype.card Y := by
  have li : LinearIndependent K (Sum.elim e n) := by
    apply LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := B)
    · rintro (i | i) (j | j) hij
      · exact (h.pos.gram i j).trans (if_neg (fun he => hij (by rw [he])))
      · exact h.cross i j
      · exact h.rev i j
      · exact (h.neg.gram i j).trans (if_neg (fun he => hij (by rw [he])))
    · simp [Sum.forall, h.pos.gram, h.neg.gram]
  exact (finrank_span_eq_card li).trans Fintype.card_sum

open scoped Classical in
/-- The inner products recover the coefficients, with the negative sign on `n`. -/
private lemma reconstruct {x : I → K} (hx : x ∈ plane e n) : project B e n x = x := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  rw [Fintype.sum_sum_type]
  simp [project, h.pos.gram, h.neg.gram, h.cross, h.rev, mul_ite]

open scoped Classical in
private lemma aux (x : I → K) : x - project B e n x ∈ ann B (plane e n) := by
  apply ann_span
  rintro (i | j) <;>
    simp [project, h.pos.gram, h.neg.gram, h.cross, h.rev, mul_ite]

private lemma quad (x : I → K) :
    B (project B e n x) (project B e n x) =
      (∑ i, (B x (e i))^2) - ∑ j, (B x (n j))^2 := by
  have he := mem_ann.mp (h.aux x) _ (project_mem B e n x)
  rw [B.sub_left] at he
  rw [← sub_eq_zero.mp he]
  simp [project, B.sum_right, pow_two]

private lemma nd : plane e n ⊓ ann B (plane e n) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have he i := mem_ann.mp hx.2 _ (emem e n i)
  have hn j := mem_ann.mp hx.2 _ (nmem e n j)
  rw [Submodule.mem_bot, ← h.reconstruct hx.1]
  simp [project, he, hn]

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype Y] in
private lemma plus : ∃ P : Plane I K, P ≤ plane e n ∧ finrank K P = Fintype.card X ∧
    ∀ x ∈ P, x ≠ 0 → 0 < B x x := by
  have he : Signed F B (plane e n) 1 e := ⟨emem e n, h.pos.overF, h.pos.gram⟩
  obtain ⟨P, hP, dp, hp⟩ := he.span one_ne_zero
  refine ⟨P, hP, dp, ?_⟩
  intro x hx hne
  obtain ⟨r, hr, eq⟩ := hp x hx hne
  rwa [eq, mul_one]

omit [Fintype X] in
private lemma minus : ∃ P : Plane I K, P ≤ plane e n ∧ finrank K P = Fintype.card Y ∧
    ∀ x ∈ P, x ≠ 0 → B x x < 0 := by
  have hn : Signed F B (plane e n) (-1) n := ⟨nmem e n, h.neg.overF, h.neg.gram⟩
  obtain ⟨P, hP, dp, hp⟩ := hn.span (neg_ne_zero.mpr one_ne_zero)
  refine ⟨P, hP, dp, ?_⟩
  intro x hx hne
  obtain ⟨r, hr, eq⟩ := hp x hx hne
  rwa [eq, mul_neg_one, neg_lt_zero]

end Block

variable [LinearOrder K] {z : I → K} {a c : ℕ}

private lemma extend (h : Frame F B W z a c) (hs : B.IsSymm) {g : Y → I → K}
    (hg : Signed F B W (-1) g) (heg : ∀ i j, B (h.e i) (g j) = 0)
    (hfg : ∀ i j, B (h.f i) (g j) = 0) : Block F B W h.e (Sum.elim h.f g) := by
  classical
  have hgf j i := hs.eq_iff.mp (hfg i j)
  refine ⟨hs, ⟨h.em, h.eo, fun i j => by simp [h.ee]⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [Sum.forall, h.fm, hg.mem]
  · simp [Sum.forall, h.fo, hg.overF]
  · simp [Sum.forall, h.ff, hg.gram, hfg, hgf]
  · simp [Sum.forall, h.ef, heg]

/-- The full block spans `W` by dimension. Its signed sum of squares gives the
quadratic form, and a nonzero vector cannot have all coordinates zero. -/
private lemma coordinates [Fintype I] (h : Frame F B W z a c) (hs : B.IsSymm)
    (hd : finrank K W = 2*a+c) {x : I → K} (hx : x ∈ W) :
    B x x = (∑ i, ((B x (h.e i))^2 - (B x (h.f i))^2)) - (∑ j, (B x (h.g j))^2) ∧
    (x ≠ 0 → (∃ i, B x (h.e i) ≠ 0 ∨ B x (h.f i) ≠ 0) ∨ ∃ j, B x (h.g j) ≠ 0) := by
  have b := extend h hs ⟨h.gm, h.go, fun i j => by simp [h.gg]⟩ h.eg h.fg
  have hW : plane h.e (Sum.elim h.f h.g) = W := by
    apply Submodule.eq_of_le_of_finrank_le b.sub
    rw [b.dim, hd, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hr := b.reconstruct (hW.ge hx)
  constructor
  · have hq := b.quad x
    rw [hr] at hq
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hq
    rw [hq, Finset.sum_sub_distrib]
    ring
  · intro hne
    by_contra! h0
    apply hne
    rw [← hr]
    simp [project, Fintype.sum_sum_type, fun i => (h0.1 i).1, fun i => (h0.1 i).2, h0.2]

/-- Replace the entire tail by the single negative unit vector with weights `u`. -/
private lemma tailBlock (h : Frame F B W z a c) (hs : B.IsSymm) {u : Fin c → K}
    (ho : Over F u) (hu : (∑ j, (u j)^2) = 1) :
    ∃ m : I → K, Block F B W h.e (Sum.elim h.f (fun _ : Unit => m)) ∧
      ∀ x : I → K, B x m = ∑ j, u j * B x (h.g j) := by
  let m := ∑ j, u j • h.g j
  have hm : m ∈ W := W.sum_mem fun j _ => W.smul_mem _ (h.gm j)
  have hmF : Over F m := by
    intro i
    simp only [m, Finset.sum_apply]
    exact F.sum_mem fun j _ => F.mul_mem (ho j) (h.go j i)
  have eval (x : I → K) : B x m = ∑ j, u j * B x (h.g j) := by
    simp [m, B.sum_right]
  have hmg (i : Fin c) : B m (h.g i) = -u i := by simp [m, h.gg, mul_ite]
  have hmm : B m m = -1 := by
    rw [eval]
    simp [hmg, ← pow_two, hu]
  refine ⟨m, extend h hs (g := fun _ : Unit => m) ⟨fun _ => hm, fun _ => hmF, ?_⟩ ?_ ?_, eval⟩
  · simp [hmm]
  · simp [eval, h.eg]
  · simp [eval, h.fg]

/-- The signed diagonals are mutually orthogonal null vectors. Pairing with
`e` gives their dual coordinates, so they stay linearly independent. -/
private lemma diagonals (h : Frame F B W z a c) (hs : B.IsSymm) {ε : K}
    (hε : ε = 1 ∨ ε = -1) {D : Plane I K} (he : ∀ i, h.e i ∈ D) (hf : ∀ i, h.f i ∈ D) :
    ∃ M : Plane I K, DefOver F M ∧ finrank K M = a ∧ M ≤ D ∧ IsoPlane B M ∧
      ∀ i, h.e i + ε • h.f i ∈ M ∧ Over F (h.e i + ε • h.f i) := by
  let y (i : Fin a) := h.e i + ε • h.f i
  have hεF : ε ∈ F := by rcases hε with rfl | rfl <;> simp
  have hy (i) : Over F (y i) := fun j => F.add_mem (h.eo i j) (F.mul_mem hεF (h.fo i j))
  have hfe i j := hs.eq_iff.mp (h.ef j i)
  have hye (i j) : B (y i) (h.e j) = if i = j then 1 else 0 := by
    simp [y, h.ee, hfe]
  have hyy (i j) : B (y i) (y j) = 0 := by
    rcases hε with rfl | rfl <;> by_cases hij : i = j <;>
      simp [y, h.ee, h.ff, h.ef, hfe, hij]
  have li : LinearIndependent K y := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro u hu j
    simpa [hye, mul_ite] using congrArg (fun x => B x (h.e j)) hu
  refine ⟨Submodule.span K (Set.range y), fixed_span hy,
    (finrank_span_eq_card li).trans (Fintype.card_fin _), Submodule.span_le.mpr ?_, ?_,
    fun i => ⟨Submodule.subset_span ⟨i, rfl⟩, hy i⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact D.add_mem (he i) (D.smul_mem _ (hf i))
  · change Submodule.span K (Set.range y) ≤ ann B (Submodule.span K (Set.range y))
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ann_span (hyy i)

end PatchPrep

open PatchPrep
variable {K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}
    {z w : I → K} {a c : ℕ}

lemma Frame.patch (h : Frame F B W z a c) (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (hd : finrank K W = 2*a+c) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hz : z ∈ W) (hw : w ∈ W) (hzq : B z z = -1) (hwq : B w w = 0)
    (hp : B z w = 0) (hne : w ≠ 0) : Nonempty (Patch F B W z w a) := by
  -- The frame already consists of vectors over F, so no descent of B is needed.
  have _ := hb
  obtain ⟨qw, cw⟩ := coordinates h hs hd hw
  obtain ⟨k, ε, t, u, hε, hwv, hyv, ho, hu, herr⟩ :=
    h.tail_choice hF hs ha hc (sub_eq_zero.mp (qw.symm.trans hwq)) (cw hne)
  obtain ⟨m, b, hm⟩ := tailBlock h hs ho hu
  let n := Sum.elim h.f (fun _ : Unit => m)
  let D := plane h.e n
  obtain ⟨M, hM, dM, hle, iso, hdiag⟩ :=
    diagonals h hs hε (D := D) (emem h.e n) (fun i => nmem h.e n (.inl i))
  let y := z - t • w
  let p := PatchPrep.project B h.e n y
  have haux : y - p ∈ ann B D := b.aux y
  have hatv : B p (h.e k + ε • h.f k) = 0 := by
    have hv := mem_ann.mp haux _ (hle (hdiag k).1)
    rw [B.sub_left] at hv
    exact (sub_eq_zero.mp hv).symm.trans hyv
  -- Projection removes only the tail orthogonal to the chosen direction.
  have hneg : B p p < 0 := by
    have qy : B y y = -1 := by simp [y, hzq, hwq, hp, hs.eq_iff.mp hp]
    have hy : y ∈ W := W.sub_mem hz (W.smul_mem _ hw)
    have q := (coordinates h hs hd hy).1
    rw [qy, Finset.sum_sub_distrib] at q
    have pq : B p p = (∑ i, (B y (h.e i))^2) - ((∑ i, (B y (h.f i))^2) + (B y m)^2) := by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
        using b.quad y
    rw [pq, hm]
    linarith only [q, herr]
  refine ⟨{
    D := D, M := M, v := h.e k + ε • h.f k, p := p, t := t
    defD := b.fixed, defM := hM, dimD := ?_, dimM := dM
    plus := ?_, minus := ?_, nd := b.nd, sub := b.sub, le := hle, iso := iso
    mem := (hdiag k).1, param := (hdiag k).2, nonzero := hwv, atv := hatv
    unit := project_mem B h.e n y, neg := hneg, aux := haux }⟩
  · simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, two_mul, Nat.add_assoc]
      using b.dim
  · simpa only [Fintype.card_fin] using b.plus
  · simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using b.minus

end Erdos1083
