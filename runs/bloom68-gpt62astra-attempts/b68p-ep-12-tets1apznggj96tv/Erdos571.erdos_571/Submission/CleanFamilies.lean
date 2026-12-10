import Submission.CleanCounting

/-!
# Building the defect families

At each length, the admissible paths are exactly the paths avoiding defects of
all earlier lengths. We record the heavy admissible paths as the new defects.
Thus goodness through a given length is hereditary under taking segments, and
failure of goodness already means that a contiguous defect occurs.
-/
namespace E571.CleanFamilies

open Route Finset CleanCounting

abbrev Defects (W : Type) := (j : ℕ) → Finset (Route W j)

variable {W : Type} {n : ℕ}

/-- Avoidance includes the whole path if its length lies in the tested range. -/
def Avoid (B : Defects W) (m : ℕ) (r : Route W n) : Prop :=
  ∀ (a j : ℕ) (h : a+j ≤ n), 0 < j → j ≤ m → r.seg a j h ∉ B j

variable [Fintype W] (G : SimpleGraph W)

noncomputable def family (B : Defects W) (m n : ℕ) : Finset (Route W n) :=
  open Classical in (paths G n).filter (Avoid B m)

variable {G} {B : Defects W} {m : ℕ}

theorem mem_family {r : Route W n} : r ∈ family G B m n ↔ r ∈ paths G n ∧ Avoid B m r := by
  classical exact mem_filter

open scoped Classical in
theorem segments_subset {a j : ℕ} (h : a+j ≤ n) :
    (family G B m n).image (fun r => r.seg a j h) ⊆ family G B m j := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,ha⟩ := mem_family.mp hr
  refine mem_family.mpr ⟨mem_paths.mpr (path_seg (mem_paths.mp hp) _ _ _), ?_⟩
  intro b i hi hip him
  simpa only [seg_seg] using ha (a+b) i (by omega) hip him

omit [Fintype W] in
theorem between_card_mono {P S : Finset (Route W n)} (h : P ⊆ S) (u v : W) :
    (between P u v).card ≤ (between S u v).card := by
  classical exact card_le_card (filter_subset_filter _ h)

omit [Fintype W] in
private theorem one_bound (P : Finset (Route W 1)) (u v : W) : (between P u v).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro r hr s hs
  obtain ⟨_, hr₀, hr₁⟩ : r ∈ P ∧ r.start = u ∧ r.finish = v := mem_filter.mp hr
  obtain ⟨_, hs₀, hs₁⟩ : s ∈ P ∧ s.start = u ∧ s.finish = v := mem_filter.mp hs
  funext i
  fin_cases i
  · exact hr₀.trans hs₀.symm
  · exact hr₁.trans hs₁.symm

omit [Fintype W] in
private theorem light_bound {P S : Finset (Route W n)} {T : ℕ} (h : P ⊆ S)
    (hh : ∀ r ∈ P, r ∉ heavy S T) (u v : W) : (between P u v).card ≤ T := by
  classical
  rcases (between P u v).eq_empty_or_nonempty with he | ⟨r,hr⟩
  · simp [he]
  obtain ⟨hrP, hu, hv⟩ : r ∈ P ∧ r.start = u ∧ r.finish = v := mem_filter.mp hr
  apply (between_card_mono h u v).trans
  by_contra! ht
  apply hh r hrP
  exact mem_filter.mpr ⟨h hrP, by simpa only [hu, hv] using ht⟩

/-- Adding a new length to the test never introduces any new good paths. -/
private theorem next_subset (bad : Finset (Route W (m+1))) :
    family G (Function.update B (m+1) bad) (m+1) n ⊆ family G B m n := by
  intro r hr
  obtain ⟨hp,ha⟩ := mem_family.mp hr
  refine mem_family.mpr ⟨hp, ?_⟩
  intro a i hi hip him
  simpa only [Function.update_of_ne (show i ≠ m+1 by omega)] using ha a i hi hip (by omega)

private theorem avoids_new (bad : Finset (Route W (m+1))) {r : Route W (m+1)}
    (hr : r ∈ family G (Function.update B (m+1) bad) (m+1) (m+1)) : r ∉ bad := by
  simpa only [seg_self, Function.update_self] using
    (mem_family.mp hr).2 0 (m+1) (by omega) (by omega) le_rfl

/-- Bounds available after processing all positive lengths through `m`. -/
structure Certificate (G : SimpleGraph W) (m Q L D : ℕ) (B : Defects W) : Prop where
  count : ∀ j, 0 < j → j ≤ m → (B j).card * Q ≤ Fintype.card W * D^j
  mult : ∀ j, 0 < j → j ≤ m → ∀ u v, (between (family G B m j) u v).card ≤ L

/-- Choose thresholds uniformly in the graph, using the previous maximum
multiplicity for the proper segments at the next length. -/
theorem thresholds (H : Shape) (k Q : ℕ)
    (hh : ∀ j, 2 ≤ j → j ≤ k+1 → ∀ L, 0 < L → HeavyBound H k j Q L)
    (m : ℕ) (hm : m ≤ k) : ∃ L D₀ : ℕ, 0 < L ∧
      ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬ Nonempty (Layout H k G) →
        ∃ B : Defects W, Certificate G (m+1) Q L D B := by
  classical
  induction m with
  | zero =>
    refine ⟨1, 0, by decide, ?_⟩
    intro W inst G dec D hD hd hno
    refine ⟨fun _ => ∅, ?_, ?_⟩
    · intros; simp
    · intro j hj hj' u v
      obtain rfl : j = 1 := by omega
      exact one_bound _ u v
  | succ m ih =>
    obtain ⟨L, d, hL, old⟩ := ih (by omega)
    obtain ⟨T, d', ht⟩ := hh (m+2) (by omega) (by omega) L hL
    refine ⟨max L T, max d d', hL.trans_le (le_max_left ..), ?_⟩
    intro W inst G dec D hD hd hno
    obtain ⟨B, cert⟩ := old W G D ((le_max_left ..).trans hD) hd hno
    let A := family G B (m+1) (m+2)
    have hadm : SparseProper A L := by
      intro a i hai hip his u v
      exact (between_card_mono (segments_subset hai) u v).trans (cert.mult i hip (by omega) u v)
    have hheavy := ht W G D ((le_max_right ..).trans hD) hd hno A (filter_subset ..) hadm
    let B' := Function.update B (m+2) (heavy A T)
    refine ⟨B', ?_, ?_⟩
    · intro j hj hjm
      by_cases he : j = m+2
      · subst j
        simpa only [B', Function.update_self] using hheavy
      · simpa only [B', Function.update_of_ne he] using cert.count j hj (by omega)
    · intro j hj hjm u v
      by_cases he : j = m+2
      · subst j
        apply le_trans (light_bound (next_subset (heavy A T)) (fun _ hr => avoids_new _ hr) u v)
        exact le_max_right ..
      · exact (between_card_mono (next_subset (heavy A T)) u v).trans
          ((cert.mult j hj (by omega) u v).trans (le_max_left ..))

end E571.CleanFamilies
