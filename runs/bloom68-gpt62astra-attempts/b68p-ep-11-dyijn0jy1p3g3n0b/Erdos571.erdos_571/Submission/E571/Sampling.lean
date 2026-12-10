import Submission.E571.SamplingDefs

/-! Aligned selection and simultaneous short-path tests on an ordinary side. -/
noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical BigOperators

namespace Erdos571.Upper

/-- Select actual row indices by the coordinate sunflower on the subtype `S`. -/
theorem hasSelection {X : Type*} [Finite X] (S : Set X) : HasSelection S := by
  classical
  let := Fintype.ofFinite S
  intro b
  refine ⟨Align.fanThreshold (Fintype.card S) b, ?_⟩
  intro L V _ f hf hsize
  let := Fintype.ofFinite L
  obtain ⟨P, ix, hP, rows⟩ := Align.coordinate_sunflower f hf (t := b)
    (by simpa only [Nat.card_eq_fintype_card] using hsize)
  let pin : Set X := Subtype.val '' (P : Set S)
  have mem_pin (x : S) : x.val ∈ pin ↔ x ∈ P := Subtype.val_injective.mem_set_image
  obtain ⟨a, ha⟩ := sdiff_nonempty.mpr hP.not_ge
  refine ⟨pin, ix, ⟨a.val, a.prop, fun h => (mem_sdiff.mp ha).2 ((mem_pin a).mp h)⟩, ?_⟩
  constructor
  · intro i j x hx
    exact rows.1 i j ⟨x, (mem_pin x).mp hx⟩
  · intro i j hij x y hx hy
    exact rows.2 hij ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx ∘ (mem_pin x).mpr⟩⟩
      ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy ∘ (mem_pin y).mpr⟩⟩

namespace Kernel

private def passesPaths {A : Type*} (T : SimpleGraph A) {β : ℝ} (H : HostSeq β) {k : ℕ}
    (g : ∀ (j : Fin (k + 1)) i, (Fin (j.val + 1) → H.V i) → Prop) (i : ℕ) (f : A → H.V i) : Prop :=
  Injective f ∧ ∀ (j : Fin (k + 1)) (p : (Path j.val).Copy T), g j i (f ∘ p)

/-- Choose a light test per length, budgeting its lifted error once per path copy.
The end-pair bound, unlike the mass estimate, holds at every host index. -/
private theorem sample_short_paths {A : Type*} [Finite A] {T : SimpleGraph A} (tree : T.IsTree)
    {β : ℝ} (H : HostSeq β) {k : ℕ} (light : ∀ j ≤ k, H.Light j) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℕ) (g : ∀ (j : Fin (k + 1)) i, (Fin (j.val + 1) → H.V i) → Prop),
      (∀ᶠ i in atTop, H.mass T (fun i f => ¬passesPaths T H g i f) i < ε) ∧
      ∀ (j : Fin (k + 1)) i u v,
        Nat.card {f : Path j.val →g H.G i // g j i f ∧ f 0 = u ∧ f (Fin.last j.val) = v} ≤ B := by
  classical
  let := Fintype.ofFinite A
  let Test := (j : Fin (k + 1)) × (Path j.val).Copy T
  let m : ℝ := Nat.card Test
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let δ := ε / (m + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let C (j : Fin (k + 1)) := (H.K : ℝ) ^ (Nat.card A - Nat.card (Fin (j.val + 1)))
  have hC (j) : 0 < C j + 1 := by dsimp only [C]; positivity
  choose bound g small _ count using fun j : Fin (k + 1) =>
    light j.val (Nat.le_of_lt_succ j.isLt) (δ / (C j + 1)) (div_pos hδ (hC j))
  refine ⟨∑ j, bound j, g, ?_, fun j i u v => (count j i u v).trans
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))⟩
  let bad (t : Test) (i : ℕ) (f : A → H.V i) := ¬g t.1 i (f ∘ t.2)
  have coll := (H.rare_iff T _).mp (H.rare_noninjective tree) δ hδ
  filter_upwards [coll, eventually_all.mpr small] with i hi hs
  have cost (t : Test) : H.mass T (bad t) i ≤ δ := by
    have lift := (H.mass_lift_bounds (PathTools.isTree t.1.val) tree t.2 (fun i f => ¬g t.1 i f) i).2
    have bound_lt := (lt_div_iff₀ (hC t.1)).mp (hs t.1)
    have nn := H.mass_nonneg (Path t.1.val) (fun i f => ¬g t.1 i f) i
    change H.mass T (bad t) i ≤ C t.1 * _ at lift
    linarith
  calc
    _ ≤ H.mass T (fun i f => ¬Injective f ∨ ∃ t, bad t i f) i := H.mass_mono T i fun f h => by
      by_cases inj : Injective f
      · right
        by_contra none
        exact h ⟨inj, fun j p => by_contra fun hp => none ⟨⟨j, p⟩, hp⟩⟩
      · exact Or.inl inj
    _ ≤ _ := H.mass_or_le T _ _ i
    _ < δ + m * δ := add_lt_add_of_lt_of_le hi (H.mass_exists_le_card_mul T bad i cost)
    _ = δ * (m + 1) := by ring
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- On a tree side, lightness through `k` gives simultaneous tests forcing
path closure for every sufficiently large aligned family of passing rows. -/
theorem pathTests_of_light (K : Kernel) (k : ℕ) {β : ℝ} (H : HostSeq β) (S : Finset K.A)
    (tree : (K.GraphOn k (K.side k S)).IsTree) (light : ∀ j ≤ k, H.Light j) :
    K.PathTests k H S := by
  classical
  intro ε hε
  obtain ⟨B, g, mass, count⟩ := sample_short_paths tree H light hε
  refine ⟨B, passesPaths _ H g, mass, fun _ _ h => h.1, ?_⟩
  intro i b hb f pin rows aligned j hj p h₀ hlast
  let l : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let first : Fin b := ⟨0, (Nat.zero_le B).trans_lt hb⟩
  let u := f first (p 0)
  let v := f first (p (Fin.last j))
  let Bucket := {q : Path j →g H.G i // g l i q ∧ q 0 = u ∧ q (Fin.last j) = v}
  let restrict (r : Fin b) : Bucket := ⟨(f r).comp p.toHom, (rows r).2 l p,
    aligned.fixed r first _ h₀, aligned.fixed r first _ hlast⟩
  have small : Nat.card Bucket < b := (count l i u v).trans_lt hb
  obtain ⟨r, s, hrs, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt restrict
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using small)
  intro x
  exact aligned.pin_of_eq hrs (congrArg (fun q : Bucket => q.val x) eq)

end Kernel
end Erdos571.Upper
