import Submission.PathKernel
import Submission.PathRefinement

/-!
# Density refinements for rich paths

All counts are for oriented, injective paths. The scale `D` is the *original*
upper degree bound: it is not recomputed when edges are removed. Density and
sparsity estimates are inequalities of natural numbers without divisions.

* `exists_active_dichotomy` minimizes the number of active lengths on a dense
  refinement, separating the `AllInactive` and persistent `LeastActive` cases.
* `AllInactive.uniform_subgraphs` supplies simultaneous cutoffs for every
  spanning edge subgraph of each sufficiently late graph.
* `exists_clean_subseq` uses the finite loss estimate and one diagonal choice
  to produce data for `rich_kernel`. Its endpoint amplitude is the new index;
  `CleanSubseq.eventually_kernel` gives the resulting common rectangles.
* `CleanSubseq.exists_shore` and `CleanSubseq.exists_prescribed_shore` orient
  these data without changing the host coloring.
-/

namespace Erdos571.SP

open Filter Finset SimpleGraph

/-- The number of windows of lengths `2 ≤ i < j` in a path of length `j`. -/
def properWindowCount (j : ℕ) : ℕ := ∑ i ∈ Ico 2 j, (j-i+1)

/-- A reciprocal density at which inactive lengths suffice to pay for cleaning
at reciprocal density `C`. The `+1` also covers `j = 2` (no losses). -/
def cleanBudget (j C : ℕ) : ℕ := 2*C*(properWindowCount j + 1)

theorem cleanBudget_pos (j : ℕ) {C : ℕ} (hC : 0 < C) : 0 < cleanBudget j C := by
  unfold cleanBudget
  positivity

open scoped Classical in
/-- Canonical clean rich paths. `A` is fixed in the entire sequence, whereas
`B` can increase. Richness of the *whole* path is required, not forbidden. -/
noncomputable def cleanRichPaths {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : ℕ → ℕ) (j B : ℕ) : Finset (Path G j) :=
  (richPaths G j B).filter (fun p => ¬ HasRichProperSubpath G A p)

@[simp] theorem mem_cleanRichPaths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : ℕ → ℕ} {j B : ℕ} {p : Path G j} :
    p ∈ cleanRichPaths G A j B ↔ Rich G j B p.start p.finish ∧ ¬ HasRichProperSubpath G A p := by
  classical
  simp [cleanRichPaths]

open scoped Classical in
/-- Exact finite loss calculation. It does not require positivity of `N` or `D`,
and it applies to *any* starting family. Each shorter length pays for all of
its offsets using the same denominator `cleanBudget j C`. -/
theorem clean_mass_of_small_windows {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {N D j C : ℕ} (hΔ : G.maxDegree ≤ D)
    (A : ℕ → ℕ) (P : Finset (Path G j)) (hp : N*D^j ≤ C*P.card)
    (hs : ∀ i ∈ Ico 2 j, cleanBudget j C * (richPaths G i (A i)).card ≤ N*D^i) :
    N*D^j ≤ (2*C)*(P.filter (fun p => ¬ HasRichProperSubpath G A p)).card := by
  let loss := ∑ i ∈ Ico 2 j, (j-i+1) * (richPaths G i (A i)).card * D^(j-i)
  have hsum : cleanBudget j C * loss ≤ properWindowCount j * (N*D^j) := by
    dsimp only [loss, properWindowCount]
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro i hi
    have hpow : i+(j-i) = j := by have := (mem_Ico.mp hi).2; omega
    calc
      _ = (j-i+1) * (cleanBudget j C * (richPaths G i (A i)).card * D^(j-i)) := by ring
      _ ≤ (j-i+1) * (N*D^i * D^(j-i)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hs i hi))
      _ = _ := by rw [Nat.mul_assoc N, ← pow_add, hpow]
  have hexp : (properWindowCount j+1) * ((2*C)*loss) ≤ (properWindowCount j+1)*(N*D^j) := calc
    _ = cleanBudget j C * loss := by unfold cleanBudget; ring
    _ ≤ _ := hsum
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hloss := Nat.le_of_mul_le_mul_left hexp (Nat.succ_pos _)
  have hmass : N*D^j ≤ C*(P.filter (fun p => ¬ HasRichProperSubpath G A p)).card + C*loss := by
    rw [← Nat.mul_add]
    exact hp.trans (Nat.mul_le_mul_left _ (card_family_le_clean_add hΔ A P))
  rw [Nat.mul_assoc] at hloss ⊢
  omega

/-- Choose fixed cutoffs simultaneously on a finite set of lengths. -/
private theorem choose_cutoffs (I : Finset ℕ) (p : ℕ → ℕ → ℕ → Prop)
    (h : ∀ i ∈ I, ∃ b, ∀ᶠ s in atTop, p i b s) :
    ∃ A : ℕ → ℕ, ∀ᶠ s in atTop, ∀ i ∈ I, p i (A i) s := by
  classical
  choose a ha using fun i : I => h i.val i.property
  let A (i : ℕ) := if hi : i ∈ I then a ⟨i, hi⟩ else 0
  refine ⟨A, (eventually_all_finset _).mpr (fun i hi => ?_)⟩
  simpa only [A, dif_pos hi] using ha ⟨i, hi⟩

open scoped Classical in
/-- Diagonal extraction with a prescribed reciprocal density. For each proper
length we need sparsity at just **one** reciprocal density, `cleanBudget j C`.
The resulting path family is canonical: take `cleanRichPaths` with the fixed
cutoffs `A` and with whole-path threshold equal to the new stage index. -/
theorem exists_clean_subseq_at_cost {N D : ℕ → ℕ} (G : (s : ℕ) → SimpleGraph (Fin (N s)))
    {j C : ℕ} (hΔ : ∀ᶠ s in atTop, (G s).maxDegree ≤ D s)
    (hp : ∀ B, ∃ᶠ s in atTop, N s * D s ^ j ≤ C * (richPaths (G s) j B).card)
    (hs : ∀ i ∈ Ico 2 j, ∃ b, ∀ᶠ s in atTop,
      cleanBudget j C * (richPaths (G s) i b).card ≤ N s * D s ^ i) :
    ∃ (A σ : ℕ → ℕ), StrictMono σ ∧ ∀ m,
      N (σ m) * D (σ m) ^ j ≤ (2*C) * (cleanRichPaths (G (σ m)) A j m).card := by
  classical
  obtain ⟨A, he⟩ := choose_cutoffs (Ico 2 j) _ hs
  have hf (m : ℕ) : ∃ᶠ s in atTop,
      N s * D s ^ j ≤ (2*C) * (cleanRichPaths (G s) A j m).card :=
    ((hp m).and_eventually (hΔ.and he)).mono fun s ⟨hr,hD,hcut⟩ =>
      clean_mass_of_small_windows hD A (richPaths (G s) j m) hr hcut
  obtain ⟨σ, hσ, h⟩ := extraction_forall_of_frequently hf
  exact ⟨A, σ, hσ, h⟩

/- ## Connections with `HostSeq` -/

theorem rc_eq_card_richPaths (S : HostSeq) (s j b : ℕ) :
    S.rc s j b = (richPaths (S.G s) j b).card := S.rc_eq_card_filter s j b

/-- Monotonicity for the counts actually used by the finite path kernel. -/
theorem card_richPaths_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H)
    {j a b : ℕ} (hab : a ≤ b) : (richPaths G j b).card ≤ (richPaths H j a).card := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, richPaths] using
    (HostSeq.richPath_card_mono (j := j) h hab)

variable {S : HostSeq} {j k : ℕ}

/-- Activity with positive natural denominator, in the `SP.richPaths` convention. -/
theorem active_iff_richPaths : S.Active j ↔ ∃ C : ℕ, 0 < C ∧
    ∀ b : ℕ, ∃ᶠ s in atTop, S.n s * S.D s ^ j ≤ C*(richPaths (S.G s) j b).card := by
  rw [HostSeq.active_iff_frequently]
  simp only [rc_eq_card_richPaths]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C+1, Nat.succ_pos _, fun b => (hC b).mono fun _ h =>
      h.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))⟩
  · rintro ⟨C, _, hC⟩; exact ⟨C, hC⟩

theorem inactive_iff_richPaths : S.Inactive j ↔ ∀ Q : ℕ, ∃ b : ℕ,
    ∀ᶠ s in atTop, Q*(richPaths (S.G s) j b).card < S.n s * S.D s ^ j := by
  simp only [HostSeq.Inactive, rc_eq_card_richPaths]

open scoped Classical in
/-- The uniform scale bound in terms of the maximum degree, as in `PathKernel`. -/
theorem bounded_iff_maxDegree : S.Bounded ↔ ∀ s, (S.G s).maxDegree ≤ S.D s :=
  ⟨fun h s => (S.G s).maxDegree_le_of_forall_degree_le _ (h s),
   fun h s v => ((S.G s).degree_le_maxDegree v).trans (h s)⟩

/-- All lengths in the target interval are negligible. -/
def AllInactive (S : HostSeq) (k : ℕ) : Prop := ∀ j ∈ Icc 2 k, S.Inactive j

/-- A least active length in `[2,k]`. -/
structure LeastActive (S : HostSeq) (k j : ℕ) : Prop where
  mem : j ∈ Icc 2 k
  active : S.Active j
  shorter : ∀ i ∈ Ico 2 j, S.Inactive i

theorem inactive_or_least (S : HostSeq) (k : ℕ) : AllInactive S k ∨ ∃ j, LeastActive S k j := by
  classical
  by_cases h : (S.activeIndices k).Nonempty
  · let j := (S.activeIndices k).min' h
    obtain ⟨hj, ha⟩ := HostSeq.mem_activeIndices.mp ((S.activeIndices k).min'_mem h)
    right
    refine ⟨j, hj, ha, fun i hi => ?_⟩
    obtain ⟨hi₂, hij⟩ := mem_Ico.mp hi
    by_contra hn
    have him : i ∈ S.activeIndices k := HostSeq.mem_activeIndices.mpr
      ⟨mem_Icc.mpr ⟨hi₂, hij.le.trans (mem_Icc.mp hj).2⟩, hn⟩
    exact hij.not_ge ((S.activeIndices k).min'_le i him)
  · left; intro i hi
    by_contra hn
    exact h ⟨i, HostSeq.mem_activeIndices.mpr ⟨hi, hn⟩⟩

/-- No density assumption at all is needed for the downward inheritance of inactivity. -/
theorem AllInactive.step (h : AllInactive S k) (T : S.Step) : AllInactive T.out k :=
  fun i hi => T.inactive (h i hi)

/-- Strong uniform version for the multiport case. Choose fixed cutoffs, then,
at each sufficiently late stage, **all** edge subgraphs meet the sparsity target. -/
theorem AllInactive.uniform_subgraphs (h : AllInactive S k) (Q : ℕ) :
    ∃ A : ℕ → ℕ, ∀ᶠ s in atTop, ∀ i ∈ Icc 2 k, ∀ H : SimpleGraph (Fin (S.n s)), H ≤ S.G s →
      Q*(richPaths H i (A i)).card < S.n s * S.D s ^ i := by
  apply choose_cutoffs (Icc 2 k) (fun i a s => ∀ H : SimpleGraph (Fin (S.n s)), H ≤ S.G s →
    Q*(richPaths H i a).card < S.n s * S.D s ^ i)
  intro i hi
  obtain ⟨a, ha⟩ := inactive_iff_richPaths.mp (h i hi) Q
  exact ⟨a, ha.mono fun _ hs H hHG => (Nat.mul_le_mul_left Q (card_richPaths_mono hHG le_rfl)).trans_lt hs⟩

theorem LeastActive.refine (h : LeastActive S k j) (hst : S.Stable k) (T : S.Ref) :
    LeastActive T.out k j :=
  ⟨h.mem, (hst.active_iff T h.mem).mpr h.active, fun i hi => T.val.inactive (h.shorter i hi)⟩

/-- A subsequence of *unchanged* hosts, with dense clean `j`-path families. Both
`C` and the entire shorter-cutoff function `A` are fixed across that subsequence.
The richness amplitude of every ordered pair of ends is the new index `m → ∞`. -/
structure CleanSubseq (S : HostSeq) (j : ℕ) where
  σ : ℕ → ℕ
  strict : StrictMono σ
  A : ℕ → ℕ
  C : ℕ
  C_pos : 0 < C
  P (m : ℕ) : Finset (Path (S.G (σ m)) j)
  mass : ∀ m, S.n (σ m) * S.D (σ m) ^ j ≤ C * (P m).card
  clean : ∀ m p, p ∈ P m → ¬ HasRichProperSubpath (S.G (σ m)) A p
  rich : ∀ m p, p ∈ P m → Rich (S.G (σ m)) j m p.start p.finish

/-- Pass directly from the `HostSeq` activity API to path data for `SP.rich_kernel`. -/
theorem exists_clean_subseq (hb : S.Bounded) (ha : S.Active j)
    (hi : ∀ i ∈ Ico 2 j, S.Inactive i) : Nonempty (CleanSubseq S j) := by
  classical
  obtain ⟨C, hC, hfreq⟩ := active_iff_richPaths.mp ha
  have hs (i) (him : i ∈ Ico 2 j) := inactive_iff_richPaths.mp (hi i him) (cleanBudget j C)
  obtain ⟨A, σ, hσ, hmass⟩ := exists_clean_subseq_at_cost S.G
    (Eventually.of_forall (bounded_iff_maxDegree.mp hb)) hfreq (fun i him => by
      obtain ⟨b, hb⟩ := hs i him
      exact ⟨b, hb.mono fun _ h => h.le⟩)
  exact ⟨⟨σ, hσ, A, 2*C, Nat.mul_pos (by decide) hC, fun m => cleanRichPaths (S.G (σ m)) A j m,
    hmass, fun _ _ h => (mem_cleanRichPaths.mp h).2, fun _ _ h => (mem_cleanRichPaths.mp h).1⟩⟩

namespace CleanSubseq

/-- The subsequence operation without a density requirement. -/
def step (P : CleanSubseq S j) : S.Step := HostSeq.Step.subseq S P.σ P.strict

/-- For a dense host, the diagonal is still a dense refinement. -/
def ref (P : CleanSubseq S j) (hd : S.Dense) : S.Ref := HostSeq.Ref.subseq S P.σ P.strict hd

/-- Thinning a clean family preserves its cutoffs and costs: `m ≤ s m` lets us
lower the guaranteed whole-path amplitude to the new index again. -/
def thin (P : CleanSubseq S j) (s : ℕ → ℕ) (hs : StrictMono s) : CleanSubseq S j where
  σ := P.σ ∘ s
  strict := P.strict.comp hs
  A := P.A
  C := P.C
  C_pos := P.C_pos
  P m := P.P (s m)
  mass m := P.mass (s m)
  clean m := P.clean (s m)
  rich m p hp U hu := P.rich (s m) p hp U (hu.trans hs.le_apply)

/-- All strict windows of the returned family satisfy the light-path predicate
used to count fibers of ordered shorter paths. -/
theorem light_window (P : CleanSubseq S j) (m : ℕ) {p : Path (S.G (P.σ m)) j} (hp : p ∈ P.P m)
    (a i : ℕ) (hw : a+i ≤ j) (hi : i < j) : Light (S.G (P.σ m)) P.A (p.subpath a i hw) :=
  light_subpath_of_no_rich_proper (P.clean m p hp) a i hw hi

/-- Direct use of `SP.rich_kernel` on the clean diagonal. With nonempty hosts
and diverging degree, any fixed number `l` of rows at an internal split has a
positive-density common reservoir, at every sufficiently late selected stage.
Every pair in the resulting rectangle, not just each original path's pair
of ends, is rich at amplitude `m`. -/
theorem eventually_kernel (P : CleanSubseq S j) (hb : S.Bounded) (hn : ∀ s, 0 < S.n s)
    (hD : Tendsto S.D atTop atTop) (t : Fin (j+1)) (ht : 0 < t.val) (ht' : t.val < j)
    {l : ℕ} (hl : 0 < l) :
    ∀ᶠ m in atTop, ∃ (v : Fin (S.n (P.σ m))) (X Y : Finset (Fin (S.n (P.σ m)))),
      X ⊆ pathEnds (S.G (P.σ m)) t.val v ∧ X.card = l ∧
      Y ⊆ pathEnds (S.G (P.σ m)) (j-t.val) v ∧
      S.D (P.σ m) ^ (j-t.val) ≤ (2*(P.C*(M P.A t.val*M P.A (j-t.val))))^l * Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, Rich (S.G (P.σ m)) j m x y := by
  classical
  have high (B : ℕ) : ∀ᶠ m in atTop, B ≤ S.D (P.σ m) :=
    (hD.comp P.strict.tendsto_atTop).eventually (eventually_ge_atTop B)
  filter_upwards [high 1, high (2*(P.C*(M P.A t.val*M P.A (j-t.val)))*l)] with m hd hlarge
  have : Nonempty (Fin (S.n (P.σ m))) := Fin.pos_iff_nonempty.mp (hn _)
  exact rich_kernel P.A (P.P m) (P.clean m) (P.rich m) t ht ht' (by simpa using P.mass m)
    (bounded_iff_maxDegree.mp hb _) hd P.C_pos hl (hlarge.trans (le_self_pow₀ hd ht.ne'))

end CleanSubseq

section Orientation
variable {V : Type*} {G : SimpleGraph V} {j : ℕ} {A : ℕ → ℕ}

/-- Reversal changes the order of a rich window, not its length or richness. -/
theorem HasRichProperSubpath.of_reverse {p : Path G j} (h : HasRichProperSubpath G A p.reverse) :
    HasRichProperSubpath G A p := by
  obtain ⟨a, b, h₂, hlt, hr⟩ := h
  have he : a.rev.val-b.rev.val = b.val-a.val := by
    simp only [Fin.val_rev]; have := a.isLt; have := b.isLt; omega
  exact ⟨b.rev, a.rev, he ▸ h₂, he ▸ hlt, he ▸ hr.symm⟩

@[simp] theorem hasRichProperSubpath_reverse_iff {p : Path G j} :
    HasRichProperSubpath G A p.reverse ↔ HasRichProperSubpath G A p :=
  ⟨HasRichProperSubpath.of_reverse, fun h => HasRichProperSubpath.of_reverse (by simpa using h)⟩

/-- Colors on a path in a chosen proper Boolean coloring. -/
theorem Path.color_at (p : Path G j) (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (t : Fin (j+1)) : c (p.val t) = if Even t.val then c p.start else !(c p.start) := by
  induction t using Fin.induction with
  | zero => simp [Path.start]
  | succ i ih =>
    rw [Bool.eq_not_of_ne (hc _ _ (p.property i)).symm, ih]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.even_add_one]
    by_cases he : Even i.val <;> simp [he]

theorem Path.color_finish_of_odd (p : Path G j) (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (hj : Odd j) : c p.finish = !(c p.start) := by
  simpa only [Path.finish, Fin.val_last, if_neg (Nat.not_even_iff_odd.mpr hj)] using
    p.color_at c hc (Fin.last j)

end Orientation

namespace CleanSubseq
variable {S : HostSeq} {j : ℕ}

/-- Every path starts on the *same chosen host shore*, throughout the subsequence. -/
def StartsOn (P : CleanSubseq S j) (b : Bool) : Prop :=
  ∀ m p, p ∈ P.P m → S.color (P.σ m) p.start = b

/-- At most a factor two in mass chooses a common starting shore. The same `b`
works at all selected stages. The vertices, edge sets and original coloring
are not modified; only indices and paths were thinned. -/
theorem exists_shore (P : CleanSubseq S j) : ∃ (b : Bool) (Q : CleanSubseq S j),
    Q.StartsOn b ∧ Q.A = P.A ∧ Q.C = 2*P.C ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ Q.σ = P.σ ∘ s := by
  classical
  let rows (b : Bool) (m : ℕ) := (P.P m).filter (fun p => S.color (P.σ m) p.start = b)
  have one (m : ℕ) : ∃ b, S.n (P.σ m) * S.D (P.σ m) ^ j ≤ (2*P.C)*(rows b m).card := by
    have h := exists_dense_fiber (C := 2*P.C) (Z := S.n (P.σ m) * S.D (P.σ m) ^ j)
      (P.P m) (fun p => S.color (P.σ m) p.start) (by
        simpa only [Fintype.card_bool, Nat.mul_assoc] using Nat.mul_le_mul_left 2 (P.mass m))
    obtain ⟨b, hb⟩ := h
    use b
    convert hb using 4

  obtain ⟨b, hb⟩ := frequently_exists.mp (Frequently.of_forall (f := (atTop : Filter ℕ)) one)
  obtain ⟨s, hs, hmass⟩ := extraction_of_frequently_atTop hb
  let Q : CleanSubseq S j := {
    σ := P.σ ∘ s, strict := P.strict.comp hs, A := P.A, C := 2*P.C,
    C_pos := Nat.mul_pos (by decide) P.C_pos, P := fun m => rows b (s m), mass := hmass,
    clean := fun m p hp => P.clean (s m) p (mem_filter.mp hp).1,
    rich := fun m p hp U hu => P.rich (s m) p (mem_filter.mp hp).1 U (hu.trans hs.le_apply) }
  exact ⟨b, Q, fun _ _ hp => (mem_filter.mp hp).2, rfl, rfl, s, hs, rfl⟩

/-- Reverse all paths, without changing the subsequence, cutoffs or mass. -/
def reverse (P : CleanSubseq S j) : CleanSubseq S j where
  σ := P.σ
  strict := P.strict
  A := P.A
  C := P.C
  C_pos := P.C_pos
  P m := (P.P m).map ⟨Path.reverse, Function.Involutive.injective Path.reverse_reverse⟩
  mass m := by simpa only [card_map] using P.mass m
  clean m _ h := by
    obtain ⟨p, hp, rfl⟩ := mem_map.mp h
    exact fun hw => P.clean m p hp (HasRichProperSubpath.of_reverse hw)
  rich m _ h := by
    obtain ⟨p, hp, rfl⟩ := mem_map.mp h
    simpa only [Function.Embedding.coeFn_mk, Path.reverse_start, Path.reverse_finish] using (P.rich m p hp).symm

theorem StartsOn.reverse_of_odd {P : CleanSubseq S j} {b : Bool} (h : P.StartsOn b) (hj : Odd j) :
    P.reverse.StartsOn (!b) := by
  intro m p hp
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
  change S.color (P.σ m) q.reverse.start = !b
  rw [Path.reverse_start, q.color_finish_of_odd (S.color _) (S.proper _) hj, h m q hq]

/-- At odd length the starting shore may be prescribed rather than chosen. -/
theorem exists_prescribed_shore (P : CleanSubseq S j) (hj : Odd j) (b : Bool) :
    ∃ Q : CleanSubseq S j, Q.StartsOn b ∧ Q.A = P.A ∧ Q.C = 2*P.C ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ Q.σ = P.σ ∘ s := by
  obtain ⟨c, Q, h, hA, hC, hseq⟩ := P.exists_shore
  by_cases e : c = b
  · exact ⟨Q, e ▸ h, hA, hC, hseq⟩
  · exact ⟨Q.reverse, (Bool.eq_not_of_ne (Ne.symm e)).symm ▸ h.reverse_of_odd hj, hA, hC, hseq⟩

/-- In particular the second vertex is off the prescribed source shore. -/
theorem StartsOn.first_edge {P : CleanSubseq S j} {b : Bool} (h : P.StartsOn b) (hj : 0 < j)
    (m : ℕ) (p : Path (S.G (P.σ m)) j) (hp : p ∈ P.P m) : S.color (P.σ m) p.start = b ∧
      S.color (P.σ m) (p.val ⟨1, by omega⟩) ≠ b := by
  refine ⟨h m p hp, ?_⟩
  rw [← h m p hp]
  exact (S.proper _ _ _ (p.property ⟨0, hj⟩)).symm

end CleanSubseq
open scoped Classical in
/-- Density on every stage, with a strictly positive natural reciprocal. A
subsequence of any `Dense` host satisfies this stronger pointwise condition. -/
def PointwiseDense (S : HostSeq) : Prop := ∃ C : ℕ, 0 < C ∧
  ∀ s, S.n s * S.D s ≤ C*(S.G s).edgeFinset.card

theorem PointwiseDense.dense (h : PointwiseDense S) : S.Dense :=
  let ⟨C, _, hc⟩ := h; ⟨C, Eventually.of_forall hc⟩

theorem exists_pointwise_dense_subseq (hd : S.Dense) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s), PointwiseDense (HostSeq.Step.subseq S s hs).out := by
  classical
  obtain ⟨C, hC⟩ := hd
  obtain ⟨s, hs, h⟩ := extraction_of_eventually_atTop hC
  exact ⟨s, hs, C+1, Nat.succ_pos _, fun i => (h i).trans (Nat.mul_le_mul_right _ (Nat.le_succ C))⟩

/-- One may discard the initial density exceptions without losing path mass. -/
theorem exists_dense_clean_subseq (hb : S.Bounded) (hd : S.Dense) (h : LeastActive S k j) :
    ∃ P : CleanSubseq S j, PointwiseDense P.step.out := by
  obtain ⟨P⟩ := exists_clean_subseq hb h.active h.shorter
  obtain ⟨s, hs, hden⟩ := exists_pointwise_dense_subseq (P.ref hd).dense
  exact ⟨P.thin s hs, hden⟩

/-- `F` has the least number of active lengths among *all* dense refinements of
`S`. Minimizers need not be unique. -/
def MinimizesActive (F : S.Ref) (k : ℕ) : Prop :=
  ∀ T : S.Ref, (F.out.activeIndices k).card ≤ (T.out.activeIndices k).card

theorem MinimizesActive.stable {F : S.Ref} (h : MinimizesActive F k) : F.out.Stable k :=
  fun T => eq_of_subset_of_card_le (T.val.activeIndices_subset k) (h (F.comp T))

/-- Minimizing the cardinality, including a final tail selection to obtain
pointwise (not merely eventual) edge density. -/
theorem exists_minimizing_ref (S : HostSeq) (k : ℕ) (hd : S.Dense) :
    ∃ F : S.Ref, MinimizesActive F k ∧ PointwiseDense F.out := by
  let : Nonempty S.Ref := ⟨HostSeq.Ref.id S hd⟩
  let score (F : S.Ref) := (F.out.activeIndices k).card
  let F := Function.argmin score
  have hmin : MinimizesActive F k := fun T => Function.argmin_le score T
  obtain ⟨s, hs, hden⟩ := exists_pointwise_dense_subseq F.dense
  let T : F.out.Ref := HostSeq.Ref.subseq F.out s hs F.dense
  exact ⟨F.comp T, fun U => (card_le_card (T.val.activeIndices_subset k)).trans (hmin U), hden⟩

/-- **Canonical refinement dichotomy.** Choose one pointwise-dense minimizing
refinement. Either all lengths are negligible on every restriction (even
non-dense ones), or the *same* least length `j` is active on every further
dense refinement, with all shorter lengths negligible. Every such refinement
in the second branch has a pointwise-dense, clean, rich subsequence.

The hypotheses `0 < S.n s` and `Tendsto S.D atTop atTop` used by subsequent
embedding arguments are not needed for the dichotomy; they pass to every
returned sequence by restriction along its `Step.index`. -/
theorem exists_active_dichotomy (S : HostSeq) (k : ℕ) (hb : S.Bounded) (hd : S.Dense) :
    ∃ F : S.Ref, MinimizesActive F k ∧ PointwiseDense F.out ∧ F.out.Stable k ∧
      ((∀ T : F.out.Step, AllInactive T.out k) ∨
       ∃ j, LeastActive F.out k j ∧ ∀ T : F.out.Ref,
         LeastActive T.out k j ∧ ∃ P : CleanSubseq T.out j, PointwiseDense P.step.out) := by
  obtain ⟨F, hmin, hden⟩ := exists_minimizing_ref S k hd
  have hst := hmin.stable
  refine ⟨F, hmin, hden, hst, ?_⟩
  obtain h | ⟨j, hj⟩ := inactive_or_least F.out k
  · exact Or.inl h.step
  · refine Or.inr ⟨j, hj, fun T => ?_⟩
    have hT := hj.refine hst T
    exact ⟨hT, exists_dense_clean_subseq (T.val.bounded (F.val.bounded hb)) T.dense hT⟩

end Erdos571.SP
