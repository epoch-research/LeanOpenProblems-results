import Submission.E571.ShortForest
import Submission.E571.ShortStars

/-! Handoff for the exceptional four-bond case. This file **does not**
assert that the bounded-tag-degree configuration suffices for a four-bond
embedding. It prepares exactly that branch, with quantitative lower bounds
and a uniformly bounded physical exclusion set. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.ShortPrep
open ShortRouting ShortCommon

private theorem shrink_count {V : Type*} [DecidableEq V] (S X : Finset V) {M C N : ℕ}
    (h : M ≤ C*S.card) (hx : X.card ≤ N) (large : 2*C*N ≤ M) : M ≤ 2*C*(S \ X).card := by
  have loss := card_le_card_sdiff_add_card (s := S) (t := X)
  nlinarith only [h,large,Nat.mul_le_mul_left (2*C) loss,Nat.mul_le_mul_left (2*C) hx]

private theorem shrink_row {V : Type*} [DecidableEq V] (S X : Finset V) (p : V → Prop) [DecidablePred p]
    {M C N : ℕ} (h : M ≤ C*(S.filter p).card) (hx : X.card ≤ N) (large : 2*C*N ≤ M) :
    M ≤ 2*C*((S \ X).filter p).card := by
  have e : (S.filter p) \ X = (S \ X).filter p := by ext z; simp; tauto
  simpa only [e] using shrink_count (S.filter p) X h hx large

/-- The remaining tags and physical exclusion set for the sparse `(3,4)`
construction, at a fixed (already chosen) host and avoidance threshold. -/
structure SparseFour {β : ℝ} {H : HostSeq β} {i m C L A : ℕ} {w : H.V i}
    (prep : Prepared H i 2 m C L A w) (K : Kernel) (N F : ℕ) where
  tags : Finset (H.V i)
  excluded : Finset (H.V i)
  sub : tags ⊆ prep.rows
  reserve_sub : prep.reserved ⊆ excluded
  bound : excluded.card ≤ starBudget K (N+1) + m
  clean : Disjoint tags excluded
  many : H.K*H.d i ≤ F*tags.card
  row (b) : b ∈ tags → (H.K*H.d i)^2 ≤ (2*C)*((prep.pool \ excluded).filter (fun u => Link (H.G i) 3 A u b)).card
  cap (z) : z ∉ excluded → (tags.filter ((H.G i).Adj z)).card < N+1

/-- Under failure of three-link thinness, choose any number of reserved
terminals. Constants `C,F` are available *before* asking for brightness
thresholds, a minimum degree or a large host. In the residual case each
surviving row passes to quadratically many points **outside** the exclusion
set and a physical vertex outside it has at most `N` tag neighbors.
The excluded set already contains all initial reserved tags. -/
theorem sparse_four_of_not_thin {β : ℝ} (H : HostSeq β) (K : Kernel) {N : ℕ}
    (arm : H.Light 2) (bad : ¬ H.Thin 3 3)
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple 4 (H.G i) N v) (m : ℕ) :
    ∃ C F : ℕ, 0 < C ∧ 0 < F ∧ ∀ L₀ A₁ D₀ : ℕ, ∃ (i L A : ℕ) (w : H.V i)
      (prep : Prepared H i 2 m C L A w), L₀ ≤ L ∧ A₁ ≤ A ∧ D₀ ≤ H.K*H.d i ∧ Nonempty (SparseFour prep K N F) := by
  classical
  let t := N+1
  let P := K.routeBudget 4 t 0
  let Z := starBudget K t
  obtain ⟨C,hc,prepare⟩ := prepared_of_not_thin H (r := 2) (by decide) arm bad m
  let F := blackFactor C P 1 t Z
  have hf : 0 < F := blackFactor_pos hc ..
  refine ⟨C,2*F,hc,by positivity,?_⟩
  intro L₀ A₁ D₀
  let L := max L₀ (blackDegree C P 1 t Z)
  obtain ⟨i,A,w,hA,hD,⟨prep⟩⟩ := prepare L (A₁+P+1) (D₀+2*F*(Z+m)+2*C*(Z+m)+1)
  let D := H.K*H.d i
  change _ ≤ D at hD
  have hd : 0 < D := by omega
  obtain ⟨W₀,hW,hsize,B,hB,links⟩ := black_forest prep 1 P t Z (by decide) hc (Nat.succ_pos _) hd
    (le_max_right ..) (by omega)
  have no_star : ¬ Stars (H.G i) W₀ t Z := by
    intro stars
    obtain ⟨v,hv⟩ := fullAmple_of_stars K hB stars links (le_refl P)
    exact avoid i v hv
  unfold Stars at no_star
  push Not at no_star
  obtain ⟨ban,hban,cap⟩ := no_star
  let X := ban ∪ prep.reserved
  let W := W₀ \ X
  have cost : X.card ≤ Z+m := (card_union_le ..).trans (Nat.add_le_add hban prep.card_reserved.le)
  have D₂ : D ≤ D^2 := by nlinarith only [hd,Nat.mul_le_mul_left D hd]
  refine ⟨i,L,A,w,prep,le_max_left ..,by omega,by omega,⟨{
    tags := W, excluded := X, sub := sdiff_subset.trans hW
    reserve_sub := subset_union_right, bound := cost, clean := sdiff_disjoint
    many := shrink_count W₀ X hsize cost (by change 2*F*(Z+m) ≤ D; omega)
    row := fun b hb => shrink_row prep.pool X _ (prep.row_deg b (hW (mem_sdiff.mp hb).1)) cost (by change 2*C*(Z+m) ≤ D^2; omega)
    cap := ?_ }⟩⟩
  intro z hz
  have hcap := cap z (fun hh => hz (mem_union_left _ hh))
  apply lt_of_le_of_lt (card_le_card ?_) hcap
  intro b hb
  obtain ⟨hm,adj⟩ := mem_filter.mp hb
  obtain ⟨hm,hx⟩ := mem_sdiff.mp hm
  exact (@mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr ⟨mem_filter.mpr ⟨hm,adj⟩,fun hh => hx (mem_union_left _ hh)⟩

end Erdos571.Upper.ShortPrep
