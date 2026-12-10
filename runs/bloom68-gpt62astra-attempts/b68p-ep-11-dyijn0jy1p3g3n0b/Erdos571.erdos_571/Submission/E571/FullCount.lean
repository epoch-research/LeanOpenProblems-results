import Submission.E571.SamplingDefs
import Submission.E571.Tile
import Submission.E571.GrowthEnv
import Submission.E571.FlagGeometry
import Submission.E571.Count

/-! # Counting the ordinary full tree by its true-root tuples

The full side is the physical tree, independently of whether there are any
cells. Delete path-test failures and the lifts of all proper ordinary flag
events before selecting any rows. The retained mass is bounded below, but
selection will bound the retained count per anchor tuple uniformly in the host.
-/

noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel

variable (K : Kernel) {k : ℕ} {β : ℝ} (H : HostSeq β)
local notation "T" => K.GraphOn k (K.side k univ)

/-- There is no missing bond on the full ordinary side. In particular, this
identification does not express the side as the flag of a nonempty region. -/
theorem side_univ (k : ℕ) : K.side k univ = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (x | c | ⟨e, j⟩)
  · exact mem_univ x
  · exact mem_univ c.val
  · exact fun x _ => mem_univ x

theorem fullSide_isTree (hk : 0 < k) : (T).IsTree := by
  rw [K.side_univ]
  exact (K.phys k).induceUnivIso.isTree_iff.mpr (K.phys_isTree hk)

theorem card_fullSide (hk : 0 < k) : Nat.card ↥(K.side k univ) = K.physicalEdges k + 1 := by
  rw [K.side_univ, Nat.card_congr (Equiv.Set.univ (K.Role k)), K.card_role hk]

private abbrev ProperTest := {J : Finset K.A // K.Region J ∧ J ⊂ K.cellSet}

private def fullFrameCopy (k : ℕ) (J : K.ProperTest) :
    (K.GraphOn k (K.frame k J.val id)).Copy (K.GraphOn k (K.side k univ)) :=
  ((K.phys k).induceHomOfLE (show K.frame k J.val id ⊆ K.side k univ by
    rw [K.side_univ]; exact Set.subset_univ _)).toCopy

private def properFlagBad (k : ℕ) (m : K.ProperTest → ℕ) (i : ℕ)
    (q : ↥(K.side k univ) → H.V i) : Prop :=
  ∃ J : K.ProperTest, K.FlagEvent k J.val id (H.G i) (m J) (q ∘ K.fullFrameCopy k J)

/-- A finite union of tests on their own connected ordinary frames. -/
private theorem rare_properFlagBad (hk : 0 < k) (m : K.ProperTest → ℕ)
    (tests : ∀ J : K.ProperTest, H.Rare (K.GraphOn k (K.frame k J.val id))
      (fun i => K.FlagEvent k J.val id (H.G i) (m J))) : H.Rare T (K.properFlagBad H k m) := by
  apply H.rare_exists
  intro J
  exact H.rare_lift (K.frame_isTree hk J.prop.1 id) (K.fullSide_isTree hk)
    (K.fullFrameCopy k J) (tests J)

/-- The full mass is at least one; allocate a quarter to the path loss and
(eventually) a quarter to the union of the proper flag tests. -/
private theorem retained_mass (hk : 0 < k) (good : ∀ i, (↥(K.side k univ) → H.V i) → Prop)
    (loss : ∀ᶠ i in atTop, H.mass T (fun j q => ¬good j q) i < 1 / 4)
    (bad : ∀ i, (↥(K.side k univ) → H.V i) → Prop) (rare : H.Rare T bad) :
    ∀ᶠ i in atTop, 1 / 2 < H.mass T (fun j q => good j q ∧ ¬bad j q) i := by
  filter_upwards [loss, (H.rare_iff T bad).mp rare (1 / 4) (by norm_num)] with i hp hf
  have cover : H.mass T (fun _ _ => True) i ≤ H.mass T good i + H.mass T (fun j q => ¬good j q) i :=
    (H.mass_mono T (Q := fun j q => good j q ∨ ¬good j q) i (fun q _ => em _)).trans
      (H.mass_or_le T good (fun j q => ¬good j q) i)
  linarith [(H.mass_true_bounds (K.fullSide_isTree hk) i).1, H.mass_sub_le_mass_and_not T good bad i]

/-- Read the actual ordinary anchors, indexed by kernel nodes. -/
private def anchorTuple (k : ℕ) {V : Type*} (q : ↥(K.side k univ) → V) (x : K.A) : V :=
  q (K.sideRoot k univ ⟨x, mem_univ _⟩)

private abbrev AnchorFiber (k : ℕ) {V : Type*} (G : SimpleGraph V)
    (P : (↥(K.side k univ) → V) → Prop) (v : K.A → V) :=
  {q : {q : K.GraphOn k (K.side k univ) →g G // P q} // K.anchorTuple k q.val = v}

/-- At a fixed anchor tuple two selected rows pin every anchor. The proper
pin then gives a proper flag firing on a retained row, or a forbidden full
tuple. All thresholds, and the resulting bound, are independent of `i`. -/
private theorem exists_anchor_bound {N B : ℕ} (avoid : ∀ i v, ¬K.FullAmple k (H.G i) N v)
    (selection : HasSelection (K.side k univ)) (m : K.ProperTest → ℕ)
    {good : ∀ i, (↥(K.side k univ) → H.V i) → Prop} (inj : ∀ i q, good i q → Injective q)
    (closes : ∀ i b, B < b → ∀ (f : Fin b → T →g H.G i) (pin : Set (K.Role k)),
      (∀ j, good i (f j)) → Aligned (K.side k univ) pin (fun j => f j) → K.PathClosed k univ pin) :
    ∃ D : ℕ, ∀ i v, Nat.card (K.AnchorFiber k (H.G i)
      (fun q => good i q ∧ ¬K.properFlagBad H k m i q) v) ≤ D := by
  classical
  let b := max (max B N) (univ.sup m) + 2
  have hB : B < b := by dsimp only [b]; omega
  have hN : N < b := by dsimp only [b]; omega
  have hm (J : K.ProperTest) : m J < b := by
    have : m J ≤ univ.sup m := le_sup (mem_univ J)
    dsimp only [b]; omega
  let j₀ : Fin b := ⟨0, by omega⟩
  let j₁ : Fin b := ⟨1, by dsimp only [b]; omega⟩
  have diff : j₀ ≠ j₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨D, select⟩ := selection b
  refine ⟨D, ?_⟩
  intro i v
  let X := K.AnchorFiber k (H.G i) (fun q => good i q ∧ ¬K.properFlagBad H k m i q) v
  change Nat.card X ≤ D
  by_contra! large
  let maps (q : X) : ↥(K.side k univ) → H.V i := q.val.val
  have distinct : Injective maps := fun _ _ he => Subtype.ext (Subtype.ext (DFunLike.coe_injective he))
  obtain ⟨pin, ix, outside, aligned⟩ := select maps distinct large.le
  let rows (j : Fin b) := (ix j).val.val
  have pinned (x : K.A) : K.anchor k x ∈ pin :=
    aligned.pin_of_eq (x := K.sideRoot k univ ⟨x, mem_univ _⟩) diff
      ((congrFun (ix j₀).prop x).trans (congrFun (ix j₁).prop x).symm)
  have pass (j : Fin b) : good i (rows j) := (ix j).val.prop.1
  have closed := closes i b hB rows pin pass aligned
  rcases closed.proper_flagEvent_or_fullAmple pinned rows (fun j => inj i _ (pass j)) aligned outside with
    ⟨J, tile, proper, event⟩ | ample
  · let a : K.ProperTest := ⟨J, tile.region, proper⟩
    exact (ix j₀).val.prop.2 ⟨a, event (m a) (hm a) j₀⟩
  · exact avoid i _ (ample N hN j₀)

/-- The raw count is at most `n^(bonds+1) * D`. Normalization cancels one
factor of `n`, and equality of exponents suffices since `d / n^β → ∞`. -/
private theorem rare_of_anchor_bound (hk : 2 ≤ k) (balance : β * K.physicalEdges k = K.bonds)
    (P : ∀ i, (↥(K.side k univ) → H.V i) → Prop) (D : ℕ)
    (fibers : ∀ i v, Nat.card (K.AnchorFiber k (H.G i) (P i) v) ≤ D) : H.Rare T P := by
  have bound (i : ℕ) : H.mass T P i ≤ (D : ℝ) * ((H.n i : ℝ)^K.bonds / (H.d i : ℝ)^(K.physicalEdges k)) := by
    let key (q : {q : T →g H.G i // P i q}) := K.anchorTuple k q.val
    have raw := PathTools.card_le_fibers key (fibers i)
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := K.A), K.card_nodes] at raw
    have h : (Nat.card {q : T →g H.G i // P i q} : ℝ) ≤ (H.n i : ℝ)^(K.bonds+1) * D := by
      exact_mod_cast raw
    have hn : (0 : ℝ) < H.n i := by exact_mod_cast H.npos i
    unfold HostSeq.mass
    apply (div_le_div_of_nonneg_right h (H.scale_pos _ _).le).trans_eq
    rw [K.card_fullSide (by omega : 0 < k), Nat.add_one_sub_one, HostSeq.scale, pow_succ]
    field_simp [hn.ne']
  apply squeeze_zero (H.mass_nonneg T P) bound
  have he := (Nat.zero_le K.bonds).trans_lt (K.bonds_lt_physicalEdges hk)
  simpa only [mul_zero] using (H.tendsto_pow_div_degree_pow balance.ge he).const_mul (D : ℝ)

/-- Final full-tree count. Only *proper ordinary* regions need a rarity
hypothesis. No cell, full-region test, or lower bound on height is required. -/
theorem false_of_final_tests (hk : 2 ≤ k) (H : HostSeq β) (balance : β * K.physicalEdges k = K.bonds)
    {N : ℕ} (avoid : ∀ i (v : K.A → H.V i), ¬K.FullAmple k (H.G i) N v)
    (selection : HasSelection (K.side k univ)) (paths : K.PathTests k H univ)
    (flags : ∀ J, K.Region J → J ⊂ K.cellSet → K.FlagRare k H J id) : False := by
  classical
  choose m hm using fun J : K.ProperTest => flags J.val J.prop.1 J.prop.2
  let bad := K.properFlagBad H k m
  have rareBad : H.Rare T bad := K.rare_properFlagBad H (by omega) m hm
  obtain ⟨B, good, loss, inj, closes⟩ := paths (1 / 4) (by norm_num)
  let P (i : ℕ) (q : ↥(K.side k univ) → H.V i) := good i q ∧ ¬bad i q
  have lower : ∀ᶠ i in atTop, 1 / 2 < H.mass T P i :=
    K.retained_mass H (by omega) good loss bad rareBad
  obtain ⟨D, fibers⟩ := K.exists_anchor_bound H avoid selection m inj closes
  have vanishes := K.rare_of_anchor_bound H hk balance P D fibers
  obtain ⟨i, lo, hi⟩ := (lower.and ((H.rare_iff T P).mp vanishes (1 / 2) (by norm_num))).exists
  exact hi.not_ge lo.le

end Erdos571.Upper.Kernel
