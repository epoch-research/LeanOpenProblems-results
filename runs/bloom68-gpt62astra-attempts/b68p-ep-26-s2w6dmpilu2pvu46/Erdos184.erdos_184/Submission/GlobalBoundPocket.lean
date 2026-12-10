import Submission.Basic

/-! Size estimates and edge deletions used in the global peeling argument. -/

namespace EG.GlobalBoundAux

/-- Beyond this threshold a pocket admits a scale in the range required by `DensePeeling`. -/
def cutoff : ℕ := (2 ^ 120) ^ 100

lemma exists_scale {s : ℕ} (hs : cutoff ≤ s) :
    ∃ q : ℕ, 2 ^ 120 ≤ q ∧ q ^ 100 ≤ s ∧ s ≤ q ^ 101 := by
  let P := fun n : ℕ => n ^ 100 ≤ s
  let q := Nat.findGreatest P s
  have hb : 2 ^ 120 ≤ s := (Nat.le_self_pow (n := 100) (by decide) _).trans hs
  have hq : 2 ^ 120 ≤ q := Nat.le_findGreatest (P := P) hb hs
  refine ⟨q, hq, Nat.findGreatest_spec (P := P) hb hs, ?_⟩
  have hnext : s < (q + 1) ^ 100 := by
    by_contra! h
    have hle : q + 1 ≤ s := (Nat.le_self_pow (n := 100) (by decide) _).trans h
    have : q + 1 ≤ q := Nat.le_findGreatest (P := P) hle h
    omega
  have h₂ : 1 ≤ q := (by decide : 1 ≤ 2 ^ 120).trans hq
  calc
    s ≤ (q + 1) ^ 100 := hnext.le
    _ ≤ (2 * q) ^ 100 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 100 * q ^ 100 := mul_pow _ _ _
    _ ≤ q * q ^ 100 := Nat.mul_le_mul_right _ ((by decide : 2 ^ 100 ≤ 2 ^ 120).trans hq)
    _ = q ^ 101 := by rw [pow_succ q 100, Nat.mul_comm]

/-- Removing a set of edges containing every edge incident with `A` retires `A`. -/
private lemma on_after {E H : ES} {S A : VS} (h : On E S)
    (hH : ∀ x ∈ A, ∀ y ∈ nb E S x, ed x y ∈ H) : On (E \ H) (S \ A) := by
  intro ⟨u, v⟩ he
  obtain ⟨heE, heH⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hlt, hu, hv⟩ := h _ heE
  have huv : ed u v = (u, v) := by simp [ed, min_eq_left hlt.le, max_eq_right hlt.le]
  have hvu : ed v u = (u, v) := (ed_comm _ _).trans huv
  have hnb : v ∈ nb E S u := Finset.mem_filter.mpr ⟨hv, huv.symm ▸ heE⟩
  have hnb' : u ∈ nb E S v := Finset.mem_filter.mpr ⟨hu, hvu.symm ▸ heE⟩
  exact ⟨hlt, Finset.mem_sdiff.mpr ⟨hu, fun ha => heH (huv ▸ hH u ha v hnb)⟩,
    Finset.mem_sdiff.mpr ⟨hv, fun ha => heH (hvu ▸ hH v ha u hnb')⟩⟩

lemma retire_vertex {E : ES} {S : VS} (h : On E S) (x : ℕ) :
    ∃ H ⊆ E, H.card ≤ (nb E S x).card ∧ On (E \ H) (S \ {x}) := by
  let H := (nb E S x).image (ed x)
  refine ⟨H, Finset.image_subset_iff.mpr (fun y hy => (Finset.mem_filter.mp hy).2),
    Finset.card_image_le, on_after h ?_⟩
  intro u hu v hv
  obtain rfl : u = x := Finset.mem_singleton.mp hu
  exact Finset.mem_image_of_mem _ hv

lemma retire_pocket {E : ES} {S X T : VS} (h : On E S) (hXT : X ⊆ T)
    (hn : ∀ x ∈ X, nb E S x ⊆ T) : On (E \ ind E T) (S \ X) := by
  apply on_after h
  intro x hx y hy
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, ?_⟩
  have hxT := hXT hx
  have hyT := hn x hx hy
  rcases le_total x y with hxy | hyx
  · simp [ed, min_eq_left hxy, max_eq_right hxy, hxT, hyT]
  · simp [ed, min_eq_right hyx, max_eq_left hyx, hxT, hyT]

lemma card_ind_le (E : ES) (T : VS) : (ind E T).card ≤ T.card * T.card := by
  have hi : ind E T ⊆ T ×ˢ T := fun _ he => Finset.mem_product.mpr (Finset.mem_filter.mp he).2
  simpa only [Finset.card_product] using Finset.card_le_card hi

private lemma pe_cons_cons (a b : ℕ) (t : List ℕ) :
    pe (a :: b :: t) = insert (ed a b) (pe (b :: t)) := by
  change (ed a b :: pel (b :: t)).toFinset = _
  rw [List.toFinset_cons, pe]

/-- Each vertex of a list of length at least two lies on one of its edges,
including the last vertex, for which we use the edge in reverse. -/
private lemma incident_aux (a b : ℕ) (t : List ℕ) {x : ℕ} (hx : x ∈ a :: b :: t) :
    ∃ y, ed x y ∈ pe (a :: b :: t) := by
  induction t generalizing a b with
  | nil =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, by simp [pe_cons_cons]⟩
    · obtain rfl : x = b := List.mem_singleton.mp hx
      exact ⟨a, by simp [pe_cons_cons, ed_comm x a]⟩
  | cons c t ih =>
    rw [pe_cons_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, Finset.mem_insert_self ..⟩
    · obtain ⟨y, hy⟩ := ih b c hx
      exact ⟨y, Finset.mem_insert_of_mem hy⟩

lemma degree_lt_after_cycle {E : ES} {S : VS} {w : List ℕ} {x : ℕ}
    (h : On E S) (hw : Cycle w) (hwE : pe w ⊆ E) (hx : x ∈ w.toFinset) :
    (nb (E \ pe w) S x).card < (nb E S x).card := by
  have hit : ∃ y, ed x y ∈ pe w := by
    obtain ⟨a, t, rfl, _, hlen⟩ := hw
    cases t with
    | nil => simp at hlen
    | cons b t => exact incident_aux a b (t ++ [a]) (List.mem_toFinset.mp hx)
  obtain ⟨y, hy⟩ := hit
  have hys : y ∈ nb E S x := Finset.mem_filter.mpr ⟨(h.ed (hwE hy)).2.2, hwE hy⟩
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hzS, hzF⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzS, (Finset.mem_sdiff.mp hzF).1⟩
  · intro hsub
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsub hys)).2).2 hy

end EG.GlobalBoundAux
