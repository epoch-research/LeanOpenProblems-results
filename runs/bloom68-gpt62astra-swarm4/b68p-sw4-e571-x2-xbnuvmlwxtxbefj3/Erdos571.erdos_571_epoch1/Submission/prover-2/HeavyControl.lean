import Submission.HeavyLayout
import Submission.HeavyClean

namespace Erdos571.Corridor
open Function Finset SimpleGraph

/-- Direct composition of the three heavy-case APIs, with the threshold for
clearing old vertices independent of the rich last-interface cleaning threshold. -/
theorem guardGraph_isContained_of_heavy {A B V : Type*} [Fintype A] [Fintype B] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : A → B → Prop} {j k K L M d m T : ℕ}
    {P : Finset (Seq V j)} (hj : 2 ≤ j) (hjk : j ≤ k) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hM : 1 ≤ M) (hd : 1 ≤ d)
    (hm : heavyLayoutM (heavyCleanD j K L M) (Fintype.card A) (Fintype.card B) k ≤ m)
    (hX : heavyCleanD j K L M * m ≤ d)
    (hT : max (heavyCleanThreshold j K L M m) ((j+1)*m*M^2 + 1) ≤ T)
    (hdeg : ∀ v, G.degree v ≤ K*d) (hw : ∀ p ∈ P, IsWalk G p) (hi : ∀ p ∈ P, Injective p)
    (hs : SliceBound P (j-1) M) (hbad : Fintype.card V*d^j < L*(heavyBad P T).card) :
    guardGraph k R ⊑ G := by
  classical
  obtain ⟨w,X,Y,Z,hwX,hsize,hr,hY,hZ,hZY,hYZ⟩ := heavy_last_interface (G:=G) (P:=P) hj hK hL hM hd
    ((le_max_left ..).trans hT) hdeg hw hs hbad
  have hD : 0 < heavyCleanD j K L M := heavyCleanD_pos hK hL hM
  have hx := Nat.le_of_mul_le_mul_left (hX.trans hsize) hD
  suffices HL : Nonempty (Layout R G k) by exact HL.some.isContained
  apply heavy_layout (rich:=heavyRich P T) hj hjk hD hm hwX hx _ hY hZ hZY hYZ
  · intro x _ y _ hrich S hS
    have h : (j+1)*S.card*M^2 < (pin P x y).card := calc
      _ ≤ (j+1)*m*M^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
      _ < T := (Nat.lt_succ_self _).trans_le ((le_max_right ..).trans hT)
      _ ≤ _ := hrich
    obtain ⟨p, hp, hpS⟩ := exists_pin_avoiding hs x y S h
    obtain ⟨hpP,hx,hy⟩ := mem_filter.mp hp
    exact ⟨p, hx, hy, hw p hpP, hi p hpP, hpS⟩
  · exact hr

/-! ## Inductive definition of the forbidden paths

At stage `j` we forbid admissible `j`-paths with a rich pair of endpoints. The
length is increased only after both the admissible multiplicity threshold and
the minimum ambient degree needed at that stage have been chosen. In particular
all thresholds are independent of the order of the host.
-/

namespace HeavyControl

variable {V : Type*} [Fintype V]

private theorem eligible_congr_cut {G : SimpleGraph V} {bad₁ bad₂ : (t : ℕ) → Finset (Seq V t)}
    {q l : ℕ} (he : ∀ t ≤ q, bad₁ t = bad₂ t) : eligible G bad₁ q l = eligible G bad₂ q l := by
  classical
  ext p
  simp only [eligible, mem_filter, mem_univ, true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h i j hij hj hjq
    rw [← he j hjq]
    exact h i j hij hj hjq
  · intro h i j hij hj hjq
    rw [he j hjq]
    exact h i j hij hj hjq

private theorem pin_eligible_update {G : SimpleGraph V} (bad : (t : ℕ) → Finset (Seq V t))
    {j T : ℕ} (hj : 2 ≤ j) (x y : V) :
    let P := eligible G bad (j-1) j
    let b' := update bad j (heavyBad P T)
    (pin (eligible G b' j j) x y).card ≤ T := by
  classical
  let P := eligible G bad (j-1) j
  let b' := update bad j (heavyBad P T)
  let Q := eligible G b' j j
  change (pin Q x y).card ≤ T
  have hPQ {p : Seq V j} (hp : p ∈ Q) : p ∈ P ∧ p ∉ heavyBad P T := by
    obtain ⟨wh, ih, ah⟩ := (mem_filter.mp hp).2
    refine ⟨mem_filter.mpr ⟨mem_univ _, wh, ih, ?_⟩, ?_⟩
    · intro s t hst ht htj
      have h := ah s t hst ht (by omega)
      simpa only [b', update_of_ne (by omega : t ≠ j)] using h
    · have e : slice p 0 j (by omega) = p := by funext t; exact congrArg p (Fin.ext (Nat.zero_add _))
      simpa only [e, b', update_self] using ah 0 j (by omega) hj le_rfl
  by_cases hr : heavyRich P T x y
  · have he : pin Q x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpQ, hx, hy⟩ := mem_filter.mp hp
      have hh := hPQ hpQ
      exact hh.2 (mem_heavyBad.mpr ⟨hh.1, hx ▸ hy ▸ hr⟩)
    simp [he]
  · refine (card_le_card (t := pin P x y) ?_).trans (Nat.le_of_lt (Nat.lt_of_not_ge hr))
    intro p hp
    exact mem_filter.mpr ⟨(hPQ (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩

universe u

/-- The path-control statement at an intermediate length, relative to the
fixed target of length `k`. No minimum-degree lower bound on the host is
needed here; the argument uses only the upper bound and host freeness. -/
private def Stage (A B : Type*) [Fintype A] [Fintype B] (R : A → B → Prop)
    (k K L q M d₀ : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] {d : ℕ},
    d₀ ≤ d → (∀ v, G.degree v ≤ K*d) → (guardGraph k R).Free G →
      ∃ bad : (j : ℕ) → Finset (Seq W j),
        (∀ j, 2 ≤ j → j ≤ q → L * (bad j).card ≤ Fintype.card W * d^j) ∧
        (∀ j, 1 ≤ j → j ≤ q → ∀ x y : W, (pin (eligible G bad j j) x y).card ≤ M)

private theorem stage_induction {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop)
    {k K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) : ∀ q : ℕ, q ≤ k →
      ∃ M d₀ : ℕ, 1 ≤ M ∧ 1 ≤ d₀ ∧ Stage.{u} A B R k K L q M d₀ := by
  classical
  intro q; induction q with
  | zero =>
    intro _; refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
    intro W _ G _ d hd hdeg hfree
    exact ⟨fun _ => ∅, by intro j hj hjq; omega, by intro j hj hjq; omega⟩
  | succ q ih =>
    intro hqk
    by_cases hq : q = 0
    · subst q; refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
      intro W _ G _ d hd hdeg hfree
      exact ⟨fun _ => ∅, by intro j hj hjq; omega,
        fun j hj hjq x y => HeavySeq.card_pin_length_one_le _ x y (by omega)⟩
    obtain ⟨M, d₀, hM, hd₀, old⟩ := ih (by omega)
    let j := q+1
    have hj : 2 ≤ j := by dsimp [j]; omega
    let D := heavyCleanD j K L M
    let m := heavyLayoutM D (Fintype.card A) (Fintype.card B) k
    let T := max (heavyCleanThreshold j K L M m) ((j+1)*m*M^2 + 1)
    refine ⟨max M T, max d₀ (D*m), hM.trans (le_max_left ..), hd₀.trans (le_max_left ..), ?_⟩
    intro W _ G _ d hd hdeg hfree
    obtain ⟨bad, hb, hp⟩ := old G ((le_max_left ..).trans hd) hdeg hfree
    let P := eligible G bad (j-1) j
    let b' := update bad j (heavyBad P T)
    have hS : SliceBound P (j-1) M :=
      sliceBound_eligible_pred (fun t ht htj => hp t ht (by dsimp [j] at htj; omega))
    have hrare : L*(heavyBad P T).card ≤ Fintype.card W*d^j := by
      by_contra! hn
      exact hfree (guardGraph_isContained_of_heavy hj hqk hK hL hM
        (hd₀.trans ((le_max_left ..).trans hd)) (m:=m) le_rfl ((le_max_right ..).trans hd) le_rfl hdeg
        (fun p h => (mem_filter.mp h).2.1) (fun p h => (mem_filter.mp h).2.2.1) hS hn)
    refine ⟨b', ?_, ?_⟩
    · intro t ht htj
      by_cases h : t = j
      · subst t; simpa only [b', update_self] using hrare
      · rw [show b' t = bad t from update_of_ne h ..]
        exact hb _ ht (by dsimp [j] at h; omega)
    · intro t ht htj x y
      by_cases h : t = j
      · subst t
        exact (pin_eligible_update bad hj x y).trans (le_max_right M T)
      · have hcut (i) (hi : i ≤ t) : b' i = bad i := update_of_ne (by dsimp [j] at h ⊢; omega) ..
        rw [eligible_congr_cut hcut]
        exact (hp _ ht (by dsimp [j] at h; omega) x y).trans (le_max_left M T)

end HeavyControl

universe u

/-- In every sufficiently high degree, guarded-subdivision-free host there
is a sparse forbidden family at each length. All pinned walks avoiding these
families have uniformly bounded multiplicity. -/
theorem exists_heavy_control {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop)
    {k K L : ℕ} (_hk : 1 ≤ k) (hK : 1 ≤ K) (hL : 1 ≤ L) : ∃ M d₀ : ℕ,
    ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] {d : ℕ},
      d₀ ≤ d → (∀ v, G.degree v ≤ K*d) → (guardGraph k R).Free G →
        ∃ bad : (j : ℕ) → Finset (Seq W j),
          (∀ j, 2 ≤ j → j ≤ k → L * (bad j).card ≤ Fintype.card W * d^j) ∧
          (∀ j, 1 ≤ j → j ≤ k → ∀ x y : W, (pin (eligible G bad j j) x y).card ≤ M) := by
  obtain ⟨M, d₀, _, _, h⟩ := HeavyControl.stage_induction.{u} R hK hL k le_rfl
  exact ⟨M, d₀, h⟩

end Erdos571.Corridor
