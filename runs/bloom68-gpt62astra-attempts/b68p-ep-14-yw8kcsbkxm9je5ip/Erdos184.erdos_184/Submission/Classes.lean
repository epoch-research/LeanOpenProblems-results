import Submission.ClassesCount
import Submission.ClassesGraph

/-! # Robust terminal classes for a one-sided dense piece

`exists_classes` constructs `Local.Classes` for every `t ≥ 4`. Remove small
connected dominating layers, cycling through the three hues. A forbidden set
of size `t^48` cannot touch all `t^48 + 1` blocks of three layers. A common
final component lies in a common component at each earlier round, so a clean
layer of the requested hue gives the required short word.
-/

namespace EG184.Local
namespace ClassConstruction

private noncomputable def layer (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset ℕ :=
  Classical.choose (exists_layer G U)

private lemma layer_sub (G : SimpleGraph ℕ) (U : Finset ℕ) : layer G U ⊆ U :=
  (Classical.choose_spec (exists_layer G U)).1

private lemma layer_size {G : SimpleGraph ℕ} {S U : Finset ℕ} {k : ℕ}
    (h : U ⊆ S) (hi : IndepBound G S k) : (layer G U).card ≤ 2 * k := by
  obtain ⟨I,hI,hind,hn⟩ := (Classical.choose_spec (exists_layer G U)).2.1
  exact hn.trans (Nat.mul_le_mul_left 2 (hi I (hI.trans h) hind))

private lemma layer_via (G : SimpleGraph ℕ) (U : Finset ℕ) :
    ∀ x ∈ U, ∀ y ∈ U, (within G U).Reachable x y →
      ∃ p : Word, Via x y (layer G U) ((layer G U).card + 2) p ∧ p.IsChain G.Adj :=
  (Classical.choose_spec (exists_layer G U)).2.2

/-- `used G S n` is the union of layers strictly before round `n`. -/
private noncomputable def used (G : SimpleGraph ℕ) (S : Finset ℕ) : ℕ → Finset ℕ :=
  Nat.rec ∅ fun _ H => H ∪ layer G (S \ H)

private noncomputable def slice (G : SimpleGraph ℕ) (S : Finset ℕ) (n : ℕ) :=
  layer G (S \ used G S n)

private lemma used_succ (G : SimpleGraph ℕ) (S : Finset ℕ) (n : ℕ) :
    used G S (n+1) = used G S n ∪ slice G S n := rfl

private lemma used_mono (G : SimpleGraph ℕ) (S : Finset ℕ) : Monotone (used G S) :=
  monotone_nat_of_le_succ fun n => by rw [used_succ]; exact Finset.subset_union_left

private lemma slice_before {G : SimpleGraph ℕ} {S : Finset ℕ} {i n : ℕ} (h : i < n) :
    slice G S i ⊆ used G S n :=
  (show slice G S i ⊆ used G S (i+1) from Finset.subset_union_right).trans (used_mono G S h)

private lemma used_sub (G : SimpleGraph ℕ) (S : Finset ℕ) (n : ℕ) : used G S n ⊆ S := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih => exact Finset.union_subset ih ((layer_sub G _).trans Finset.sdiff_subset)

private lemma used_size {G : SimpleGraph ℕ} {S : Finset ℕ} {k : ℕ} (hi : IndepBound G S k) (n : ℕ) :
    (used G S n).card ≤ n * (2 * k) := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [used_succ, Nat.succ_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add ih (layer_size Finset.sdiff_subset hi))

/-- Off the layers this can be arbitrary. On a layer, disjointness makes the
first round containing a hub its unique round. -/
private noncomputable def roundOf (G : SimpleGraph ℕ) (S : Finset ℕ) (z : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, z ∈ slice G S i then Nat.find h else 0

private lemma roundOf_eq {G : SimpleGraph ℕ} {S : Finset ℕ} {z i : ℕ} (hz : z ∈ slice G S i) :
    roundOf G S z = i := by
  classical
  have ex : ∃ n, z ∈ slice G S n := ⟨i,hz⟩
  rw [roundOf, dif_pos ex]
  apply le_antisymm (Nat.find_min' ex hz)
  by_contra! hlt
  exact (Finset.mem_sdiff.mp (layer_sub G _ hz)).2 (slice_before hlt (Nat.find_spec ex))

private noncomputable def hueOf (G : SimpleGraph ℕ) (S : Finset ℕ) (z : ℕ) : Hue :=
  ⟨roundOf G S z % 3, Nat.mod_lt _ (by decide)⟩

private lemma clean_round (G : SimpleGraph ℕ) (S : Finset ℕ) (q : ℕ) (l : Hue) (bad : Finset ℕ)
    (hb : bad.card < q) : ∃ i < 3*q,
      slice G S i ⊆ ((used G S (3*q)).filter fun z => hueOf G S z = l) \ bad := by
  classical
  let block (z : ℕ) := roundOf G S z / 3
  have hlt : (bad.image block).card < (Finset.range q).card := by
    rw [Finset.card_range]; exact Finset.card_image_le.trans_lt hb
  obtain ⟨j,hj,hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hjq := Finset.mem_range.mp hj
  have hl := l.isLt
  let i := 3*j + l.val
  have hi : i < 3*q := by dsimp only [i]; omega
  refine ⟨i,hi,?_⟩
  intro z hz
  have hid := roundOf_eq hz
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨slice_before hi hz,?_⟩,?_⟩
  · apply Fin.ext
    change roundOf G S z % 3 = l.val
    rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  · intro hzb
    apply hfresh
    refine Finset.mem_image.mpr ⟨z,hzb,?_⟩
    dsimp only [block]
    rw [hid, Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hl, Nat.add_zero]

private lemma total_budget {t : ℕ} (ht : 4 ≤ t) : 3*(t^48+1) * (2*t^2) ≤ t^60 := by
  have hp : 0 < t^48 := pow_pos (by omega) _
  calc
    _ ≤ (6*t^48) * (2*t^2) := Nat.mul_le_mul_right _ (by omega)
    _ = (6*2) * (t^48 * t^2) := by ac_rfl
    _ = 12*t^50 := by rw [← pow_add]
    _ ≤ t^10*t^50 := Nat.mul_le_mul_right _ ((show 12 ≤ 4^10 by decide).trans (Nat.pow_le_pow_left ht _))
    _ = t^60 := (pow_add t 10 50).symm

private lemma word_budget {t : ℕ} (ht : 4 ≤ t) : 2*t^2 + 2 ≤ t^3 := by
  rw [pow_succ t 2]
  have hm := Nat.mul_le_mul_left (t^2) ht
  have hp : 0 < t^2 := pow_pos (by omega) _
  omega

/-- It suffices to bound independence; the layers and final component labels
are constructed from the high-codegree graph alone. -/
theorem classes_of_indepBound {t : ℕ} {A S : Finset ℕ} {E : Edges} (ht : 4 ≤ t)
    (hi : IndepBound (codegreeGraph t A E) S (t^2)) : Nonempty (Classes t A S E) := by
  classical
  let G := codegreeGraph t A E
  let n := 3*(t^48+1)
  let H := used G S n
  have hf : IndepBound G (S \ H) (t^2) := fun I hI => hi I (hI.trans Finset.sdiff_subset)
  obtain ⟨idx,hidx,heq⟩ := number_components G (S \ H) hf
  refine ⟨{ hubs := H, hubs_sub := used_sub G S n, hubs_card := (used_size hi n).trans (total_budget ht)
            forced := hueOf G S, idx := idx, idx_lt := hidx, via := ?_ }⟩
  intro x hx y hy hxy l bad hb
  obtain ⟨i,hin,hclean⟩ := clean_round G S (t^48+1) l bad (by omega)
  have hsub : S \ H ⊆ S \ used G S i := Finset.sdiff_subset_sdiff_right S (used_mono G S hin.le)
  have hr := ((heq x hx y hy).mp hxy).mono (within_mono G hsub)
  obtain ⟨p,hvia,hchain⟩ := layer_via G _ x (hsub hx) y (hsub hy) hr
  have hsize := layer_size (G := G) (U := S \ used G S i) Finset.sdiff_subset hi
  refine ⟨p, ⟨hvia.ne, hvia.head, hvia.last, hvia.len.trans ((Nat.add_le_add_right hsize 2).trans (word_budget ht)), ?_⟩, hchain⟩
  intro z hz
  exact (hvia.inside z hz).imp_right (Or.imp_right (fun h => hclean h))

end ClassConstruction

/-- A robust class certificate exists at every integer scale `t ≥ 4`.
Only the upper size bound, support, and terminal degrees are needed for this step. -/
theorem exists_classes {t : ℕ} (ht : 4 ≤ t) {A S : Finset ℕ} {E : Edges}
    (_hlo : t^1000 ≤ A.card) (hhi : A.card ≤ 2*t^1000) (hs : Supported A E)
    (_hl : Loopless E) (_hSA : S ⊆ A) (hd : ∀ v ∈ S, t^999 ≤ degree E v) :
    Nonempty (Classes t A S E) :=
  ClassConstruction.classes_of_indepBound ht (codegree_independent_card ht hhi hs hd)

/-- Eventual form, uniform in the vertex sets and the edge set. -/
theorem eventually_exists_classes : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ (A S : Finset ℕ) (E : Edges), t^1000 ≤ A.card → A.card ≤ 2*t^1000 →
      Supported A E → Loopless E → S ⊆ A → (∀ v ∈ S, t^999 ≤ degree E v) →
      Nonempty (Classes t A S E) :=
  Filter.eventually_atTop.mpr ⟨4, fun _ ht _ _ _ => exists_classes ht⟩

end EG184.Local
