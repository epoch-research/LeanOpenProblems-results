import Mathlib

/-! # Plane partition: TwinPlaneTubes -/
noncomputable section
open Set Filter
open scoped Topology
namespace Erdos104.TwinPlane
variable {σ τ α : Type*}
def word {X : Type*} (f : τ → X → ℝ) (x : X) : τ → SignType :=
  fun j => SignType.sign (f j x)
def cell {X : Type*} [TopologicalSpace X] (f : τ → X → ℝ) (x : X) : Set X :=
  connectedComponentIn {y | word f y = word f x} x
theorem mem_cell {X : Type*} [TopologicalSpace X] (f : τ → X → ℝ) (x : X) : x ∈ cell f x :=
  mem_connectedComponentIn rfl
theorem cell_eq_of_mem {X : Type*} [TopologicalSpace X] {f : τ → X → ℝ} {x y : X}
    (h : y ∈ cell f x) : cell f x = cell f y := by
  have hw : word f y = word f x := (connectedComponentIn_subset {z | word f z = word f x} x) h
  unfold cell
  rw [hw]
  exact connectedComponentIn_eq h
theorem preconnected_nested {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    (C : ℕ → Set X) (hC : Antitone C) (hc : ∀ i, IsCompact (C i))
    (hp : ∀ i, IsPreconnected (C i)) : IsPreconnected (⋂ i, C i) := by
  have hcl := fun i => (hc i).isClosed
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hcl)]
  intro a b ha hb hab hdisj
  obtain ⟨u,v,hu,hv,hau,hbv,huv⟩ := normal_separation ha hb hdisj
  have hI : (⋂ i, C i) ⊆ u ∪ v := hab.trans (union_subset_union hau hbv)
  let B := C 0 ∩ (u ∪ v)ᶜ
  have hB : IsCompact B := (hc 0).inter_right (hu.union hv).isClosed_compl
  have hE : B ∩ (⋂ i, C i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨-, hy⟩, hyl⟩
    exact hy (hI hyl)
  obtain ⟨i, hi⟩ := hB.elim_directed_family_closed C hcl hE hC.directed_ge
  have hCi : C i ⊆ u ∪ v := by
    intro y hy
    by_contra hn
    exact eq_empty_iff_forall_notMem.mp hi y ⟨⟨hC (Nat.zero_le i) hy, hn⟩, hy⟩
  rcases (hp i).subset_or_subset hu hv huv hCi with h | h
  · exact Or.inl fun y hy => (hab hy).resolve_right fun hyb =>
      Set.disjoint_left.mp huv (h (iInter_subset C i hy)) (hbv hyb)
  · exact Or.inr fun y hy => (hab hy).resolve_left fun hya =>
      Set.disjoint_left.mp huv (hau hya) (h (iInter_subset C i hy))
def band (d e : ℝ) : SignType → Set ℝ
  | .neg => Iic (-d)
  | .zero => Icc (-e) e
  | .pos => Ici d
theorem closed_band (d e : ℝ) (s : SignType) : IsClosed (band d e s) := by
  cases s <;> first | exact isClosed_Iic | exact isClosed_Icc | exact isClosed_Ici
theorem band_mono {d e e' : ℝ} (h : e ≤ e') (s : SignType) : band d e s ⊆ band d e' s := by
  cases s <;> first | exact Subset.rfl | exact Icc_subset_Icc (neg_le_neg h) h
theorem band_unique {d e y : ℝ} (he : 0 ≤ e) (hed : e < d) {s t : SignType}
    (hs : y ∈ band d e s) (ht : y ∈ band d e t) : s = t := by
  cases s <;> cases t <;> simp_all [band] <;> grind
theorem band_mem_nhds {d e y : ℝ} {s : SignType} (hm : y ∈ band d e s)
    (hd₁ : y ≠ -d) (hd₂ : y ≠ d) (he₁ : y ≠ -e) (he₂ : y ≠ e) : band d e s ∈ 𝓝 y := by
  cases s with
  | neg => exact Iic_mem_nhds (lt_of_le_of_ne hm hd₁)
  | pos => exact Ici_mem_nhds (lt_of_le_of_ne hm hd₂.symm)
  | zero => exact Icc_mem_nhds (lt_of_le_of_ne hm.1 he₁.symm) (lt_of_le_of_ne hm.2 he₂)
def cube (R : ℝ) : Set (σ → ℝ) := {y | ∀ i, y i ∈ Icc (-R) R}
theorem compact_cube (R : ℝ) : IsCompact (cube (σ := σ) R) :=
  isCompact_pi_infinite fun _ => isCompact_Icc
def thin (d : ℝ) (n : ℕ) : ℝ := d / ((n : ℝ) + 2)
theorem thin_pos {d : ℝ} (hd : 0 < d) (n : ℕ) : 0 < thin d n := by unfold thin; positivity
theorem thin_lt {d : ℝ} (hd : 0 < d) (n : ℕ) : thin d n < d := by
  exact div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)
theorem thin_antitone {d : ℝ} (hd : 0 ≤ d) : Antitone (thin d) := by
  intro a b hab
  exact div_le_div_of_nonneg_left hd (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
private theorem abs_eq_zero_of_all_thin {d y : ℝ} (h : ∀ n, |y| ≤ thin d n) : y = 0 := by
  by_contra hn
  have hy := abs_pos.mpr hn
  obtain ⟨n, hh⟩ := exists_nat_gt (d / |y|)
  have h₁ := (div_lt_iff₀ hy).mp hh
  have h₂ := (le_div_iff₀ (by positivity : (0:ℝ) < n + 2)).mp (h n)
  nlinarith
def tube (f : τ → (σ → ℝ) → ℝ) (w : τ → SignType) (R d e : ℝ) : Set (σ → ℝ) :=
  cube R ∩ ⋂ j, (f j) ⁻¹' band d e (w j)
theorem mem_tube {f : τ → (σ → ℝ) → ℝ} {w : τ → SignType} {R d e : ℝ} {y : σ → ℝ} :
    y ∈ tube f w R d e ↔ (∀ i, y i ∈ Icc (-R) R) ∧ ∀ j, f j y ∈ band d e (w j) := by
  simp [tube, cube]
theorem compact_tube {f : τ → (σ → ℝ) → ℝ} (hf : ∀ j, Continuous (f j))
    (w : τ → SignType) (R d e : ℝ) : IsCompact (tube f w R d e) :=
  (compact_cube R).inter_right (isClosed_iInter fun j => (closed_band d e (w j)).preimage (hf j))
theorem tube_mono (f : τ → (σ → ℝ) → ℝ) (w : τ → SignType) (R d : ℝ) {e e' : ℝ}
    (h : e ≤ e') : tube f w R d e ⊆ tube f w R d e' := by
  intro y hy
  rcases mem_tube.mp hy with ⟨hb,ht⟩
  exact mem_tube.mpr ⟨hb, fun j => band_mono h _ (ht j)⟩
private theorem all_tubes_word (f : τ → (σ → ℝ) → ℝ) (w : τ → SignType)
    {d R : ℝ} (hd : 0 < d) {y : σ → ℝ} (h : ∀ n, y ∈ tube f w R d (thin d n)) : word f y = w := by
  funext j
  have hh (n : ℕ) := (mem_tube.mp (h n)).2 j
  generalize hs : w j = s at *
  cases s with
  | neg => exact sign_eq_neg_one_iff.mpr (lt_of_le_of_lt (hh 0) (neg_neg_of_pos hd))
  | pos => exact sign_eq_one_iff.mpr (lt_of_lt_of_le hd (hh 0))
  | zero => exact sign_eq_zero_iff.mpr (abs_eq_zero_of_all_thin (fun n => abs_le.mpr (hh n)))
private theorem self_band {d e r : ℝ} (he : 0 ≤ e) (h : r ≠ 0 → d < |r|) :
    r ∈ band d e (SignType.sign r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [sign_eq_neg_one_iff.mpr hr]; change r ≤ -d
    have hd := h hr.ne
    rw [abs_of_neg hr] at hd; linarith
  · simpa [band] using he
  · rw [sign_eq_one_iff.mpr hr]; change d ≤ r
    simpa [abs_of_pos hr] using (h hr.ne').le
theorem self_tube (f : τ → (σ → ℝ) → ℝ) {x : σ → ℝ} {R d e : ℝ} (he : 0 ≤ e)
    (hR : ∀ i, |x i| < R) (hd : ∀ j, f j x ≠ 0 → d < |f j x|) :
    x ∈ tube f (word f x) R d e :=
  mem_tube.mpr ⟨fun i => ⟨(abs_lt.mp (hR i)).1.le, (abs_lt.mp (hR i)).2.le⟩,
    fun j => self_band he (hd j)⟩
theorem comp_compact {X : Type*} [TopologicalSpace X] {T : Set X}
    (ht : IsCompact T) {b : X} (hb : b ∈ T) : IsCompact (connectedComponentIn T b) := by
  let : CompactSpace T := isCompact_iff_compactSpace.mp ht
  rw [connectedComponentIn_eq_image hb]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
theorem separate_pair [Fintype σ] (f : τ → (σ → ℝ) → ℝ) (hf : ∀ j, Continuous (f j))
    {b y : σ → ℝ} {R d : ℝ} (hR : ∀ i, |b i| < R) (hd : 0 < d)
    (hgap : ∀ j, f j b ≠ 0 → d < |f j b|) (hsep : y ∉ cell f b) :
    ∃ n, y ∉ connectedComponentIn (tube f (word f b) R d (thin d n)) b := by
  by_contra! hall
  let T := fun n => tube f (word f b) R d (thin d n)
  let C := fun n => connectedComponentIn (T n) b
  have hb (n : ℕ) : b ∈ T n := self_tube f (thin_pos hd n).le hR hgap
  have hc (n : ℕ) : IsCompact (C n) := comp_compact (compact_tube hf _ _ _ _) (hb n)
  have hmt : Antitone T := fun _ _ hab => tube_mono _ _ _ _ (thin_antitone hd.le hab)
  have hm : Antitone C := fun _ _ hab => connectedComponentIn_mono _ (hmt hab)
  have hp := preconnected_nested C hm hc (fun _ => isPreconnected_connectedComponentIn)
  apply hsep
  apply hp.subset_connectedComponentIn (mem_iInter.mpr fun n => mem_connectedComponentIn (hb n))
  · intro z hz
    exact all_tubes_word _ _ hd fun n => connectedComponentIn_subset _ _ (mem_iInter.mp hz n)
  · exact mem_iInter.mpr hall
theorem separate_finite [Fintype σ] [Fintype α] (f : τ → (σ → ℝ) → ℝ)
    (hf : ∀ j, Continuous (f j)) (x : α → σ → ℝ) {R d : ℝ} (hR : ∀ a i, |x a i| < R)
    (hd : 0 < d) (hgap : ∀ a j, f j (x a) ≠ 0 → d < |f j (x a)|)
    (hsep : ∀ a b, a ≠ b → x b ∉ cell f (x a)) :
    ∃ n : ℕ, Pairwise fun a b => Disjoint
      (connectedComponentIn (tube f (word f (x a)) R d (thin d n)) (x a))
      (connectedComponentIn (tube f (word f (x b)) R d (thin d n)) (x b)) := by
  classical
  let T a n := tube f (word f (x a)) R d (thin d n)
  let C a n := connectedComponentIn (T a n) (x a)
  have hx (a : α) (n : ℕ) : x a ∈ T a n := self_tube f (thin_pos hd n).le (hR a) (hgap a)
  have h a b : ∃ n, a ≠ b → x b ∉ C a n := by
    by_cases hab : a = b
    · exact ⟨0, fun h => (h hab).elim⟩
    · obtain ⟨n, hn⟩ := separate_pair f hf (hR a) hd (hgap a) (hsep a b hab)
      exact ⟨n, fun _ => hn⟩
  choose k hk using h
  let N := Finset.univ.sup (fun p : α × α => k p.1 p.2)
  have hN (a b : α) : k a b ≤ N := Finset.le_sup (f := fun p : α × α => k p.1 p.2)
    (Finset.mem_univ (a,b))
  refine ⟨N, fun a b hab => Set.disjoint_left.mpr ?_⟩
  intro z za zb
  have hza := mem_tube.mp (connectedComponentIn_subset _ _ za)
  have hzb := mem_tube.mp (connectedComponentIn_subset _ _ zb)
  have hw : word f (x a) = word f (x b) := funext fun j =>
    band_unique (thin_pos hd N).le (thin_lt hd N) (hza.2 j) (hzb.2 j)
  have eqT : T a N = T b N := by simp [T, hw]
  have eqC : C a N = C b N := by
    change connectedComponentIn (T a N) (x a) = connectedComponentIn (T b N) (x b)
    change z ∈ connectedComponentIn (T a N) (x a) at za
    change z ∈ connectedComponentIn (T b N) (x b) at zb
    rw [connectedComponentIn_eq za, eqT, connectedComponentIn_eq zb]
  apply hk a b hab
  apply connectedComponentIn_mono _ (tube_mono f _ R d (thin_antitone hd.le (hN a b)))
  change x b ∈ C a N
  exact eqC.symm ▸ mem_connectedComponentIn (hx b N)
end Erdos104.TwinPlane
