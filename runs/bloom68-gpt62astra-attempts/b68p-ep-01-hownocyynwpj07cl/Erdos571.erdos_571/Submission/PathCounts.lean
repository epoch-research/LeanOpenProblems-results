import Submission.Interfaces

/-! Counts of simple vertex words under lower and upper degree bounds. -/

open Finset SimpleGraph

namespace Erdos571.Work

variable {W : Type} {j : ℕ} {G : SimpleGraph W}

/-- Dropping the last vertex preserves a route. -/
theorem Route.init {p : Word W (j + 1)} (hp : Route G p) : Route G (Fin.init p) :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i => hp.2 i.castSucc⟩

/-- Dropping the first vertex preserves a route. -/
theorem Route.tail {p : Word W (j + 1)} (hp : Route G p) : Route G (Fin.tail p) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun i => hp.2 i.succ⟩

/-- A fresh neighbor of the final vertex extends a route. -/
theorem Route.snoc {p : Word W j} (hp : Route G p) {x : W}
    (ha : G.Adj (lastV p) x) (hx : x ∉ Set.range p) : Route G (Fin.snoc p x) := by
  refine ⟨Fin.snoc_injective_of_injective hp.1 hx, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    change G.Adj (Fin.snoc (α := fun _ => W) p x (Fin.last j).castSucc) (Fin.snoc (α := fun _ => W) p x (Fin.last (j + 1)))
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, lastV] using ha
  | cast i =>
    change G.Adj (Fin.snoc (α := fun _ => W) p x i.castSucc.castSucc) (Fin.snoc (α := fun _ => W) p x i.succ.castSucc)
    simpa only [Fin.snoc_castSucc] using hp.2 i

/-- A word is determined by its prefix and its last vertex. -/
theorem word_eq_of_init_last {p q : Word W (j + 1)} (h : Fin.init p = Fin.init q)
    (hv : lastV p = lastV q) : p = q := by
  funext i
  exact Fin.lastCases hv (fun k => congrFun h k) i

/-- A word is determined by its first vertex and its tail. -/
theorem word_eq_of_first_tail {p q : Word W (j + 1)} (hv : firstV p = firstV q)
    (h : Fin.tail p = Fin.tail q) : p = q := by
  funext i
  exact Fin.cases hv (fun k => congrFun h k) i

@[simp] theorem slice_whole (p : Word W j) : slice p 0 j (by omega) = p := by
  funext i
  exact congrArg p (Fin.ext (Nat.zero_add _))

theorem slice_tail (p : Word W (j + 1)) (b l : ℕ) (hl : b + l ≤ j) :
    slice (Fin.tail p) b l hl = slice p (b + 1) l (by omega) := by
  funext i
  exact congrArg p (Fin.ext (by change b + i.val + 1 = b + 1 + i.val; omega))

variable [Fintype W] [DecidableRel G.Adj]

/-- Extending all length-`j` routes by one fresh neighbor. At most `j+1` vertices
are excluded from each neighborhood. -/
theorem routesWith_card_extend_lower (d : ℕ) (hd : ∀ v, d ≤ G.degree v) (j : ℕ) :
    (d - (j + 1)) * (routesWith G j (fun _ => True)).card ≤
      (routesWith G (j + 1) (fun _ => True)).card := by
  classical
  apply mul_card_image_le_card_of_maps_to (f := fun p : Word W (j + 1) => (Fin.init p : Word W j)) (n := d - (j + 1))
  · intro p hp
    exact (mem_routesWith ..).2 ⟨((mem_routesWith ..).1 hp).1.init, trivial⟩
  · intro q hq
    have hroute := ((mem_routesWith ..).1 hq).1
    let used := univ.image q
    let adj := G.neighborFinset (lastV q)
    have hu : used.card ≤ j + 1 := by
      simpa [used] using (card_image_le (s := univ) (f := q))
    calc
      d - (j + 1) ≤ adj.card - used.card := tsub_le_tsub (hd _) hu
      _ ≤ (adj \ used).card := le_card_sdiff _ _
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun x => (Fin.snoc q x : Word W (j + 1)))
        · intro x hx
          obtain ⟨ha, hnew⟩ := mem_sdiff.mp hx
          apply mem_filter.mpr
          refine ⟨(mem_routesWith ..).2 ⟨hroute.snoc ((G.mem_neighborFinset ..).mp ha) ?_, trivial⟩,
            Fin.init_snoc ..⟩
          rintro ⟨i, rfl⟩
          exact hnew (mem_image_of_mem q (mem_univ i))
        · exact (Fin.snoc_right_injective (α := fun _ => W) q).injOn

/-- The number of simple words of length `j` (measured in edges). -/
theorem routesWith_card_lower (d : ℕ) (hd : ∀ v, d ≤ G.degree v) (j : ℕ) :
    Fintype.card W * (d - j) ^ j ≤ (routesWith G j (fun _ => True)).card := by
  classical
  induction j with
  | zero =>
    have h : ∀ p : Word W 0, Route G p := fun _ =>
      ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun i => Fin.elim0 i⟩
    simp [routesWith, h, Word]
  | succ j ih =>
    have hpow : (d - (j + 1)) ^ j ≤ (d - j) ^ j := Nat.pow_le_pow_left (by omega) _
    calc
      Fintype.card W * (d - (j + 1)) ^ (j + 1) =
          (d - (j + 1)) * (Fintype.card W * (d - (j + 1)) ^ j) := by rw [pow_succ]; ac_rfl
      _ ≤ (d - (j + 1)) * (routesWith G j (fun _ => True)).card :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hpow).trans ih)
      _ ≤ _ := routesWith_card_extend_lower d hd j

/-- Count extensions of a shorter object by recording one extra coordinate. -/
private theorem card_le_of_truncation {A B V : Type*} (S : Finset A) (T : Finset B)
    (cut : A → B) (tip : A → V) (opts : B → Finset V) (D : ℕ)
    (hc : ∀ p ∈ S, cut p ∈ T) (ht : ∀ p ∈ S, tip p ∈ opts (cut p))
    (hd : ∀ q ∈ T, (opts q).card ≤ D)
    (hext : ∀ p q, cut p = cut q → tip p = tip q → p = q) : S.card ≤ D * T.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hc D
  intro q hq
  refine le_trans (card_le_card_of_injOn tip ?_ ?_) (hd q hq)
  · intro p hp
    obtain ⟨hps, hcut⟩ := mem_filter.mp hp
    exact hcut ▸ ht p hps
  · intro p hp p' hp' htip
    exact hext p p' ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) htip

/-- An additional vertex on the right costs at most a factor of the degree cap. -/
theorem routesWith_card_extend_right_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    {P : Word W (j + 1) → Prop} {Q : Word W j → Prop}
    (h : ∀ p, Route G p → P p → Q (Fin.init p)) :
    (routesWith G (j + 1) P).card ≤ D * (routesWith G j Q).card := by
  apply card_le_of_truncation _ _ (fun p => Fin.init p) lastV (fun q => G.neighborFinset (lastV q)) D
  · intro p hp
    obtain ⟨hr, hP⟩ := (mem_routesWith ..).mp hp
    exact (mem_routesWith ..).mpr ⟨hr.init, h p hr hP⟩
  · intro p hp
    exact (G.mem_neighborFinset ..).mpr (((mem_routesWith ..).mp hp).1.2 (Fin.last j))
  · intro q _; exact hD _
  · intro p q hcut htip; exact word_eq_of_init_last hcut htip

/-- An additional vertex on the left costs at most a factor of the degree cap. -/
theorem routesWith_card_extend_left_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    {P : Word W (j + 1) → Prop} {Q : Word W j → Prop}
    (h : ∀ p, Route G p → P p → Q (Fin.tail p)) :
    (routesWith G (j + 1) P).card ≤ D * (routesWith G j Q).card := by
  apply card_le_of_truncation _ _ (fun p => Fin.tail p) firstV (fun q => G.neighborFinset (firstV q)) D
  · intro p hp
    obtain ⟨hr, hP⟩ := (mem_routesWith ..).mp hp
    exact (mem_routesWith ..).mpr ⟨hr.tail, h p hr hP⟩
  · intro p hp
    exact (G.mem_neighborFinset ..).mpr (((mem_routesWith ..).mp hp).1.2 0).symm
  · intro q _; exact hD _
  · intro p q hcut htip; exact word_eq_of_first_tail htip hcut

/-- Fixing a whole interval of a route leaves only the choices outside that interval. -/
theorem routesWith_card_slice_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (j b l : ℕ) (hl : b + l ≤ j) (w : Word W l) :
    (routesWith G j (fun p => slice p b l hl = w)).card ≤ D ^ (j - l) := by
  classical
  induction he : j - l generalizing j b with
  | zero =>
    have hb : b = 0 := by omega
    have hj : j = l := by omega
    subst b; subst j
    rw [pow_zero, card_le_one_iff]
    intro p q hp hq
    have hpw := ((mem_routesWith ..).mp hp).2
    have hqw := ((mem_routesWith ..).mp hq).2
    simpa only [slice_whole] using hpw.trans hqw.symm
  | succ e ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hpred : j - l = e := by omega
      have step (b' : ℕ) (h' : b' + l ≤ j)
          (h : (routesWith G (j + 1) (fun p => slice p b l hl = w)).card ≤
            D * (routesWith G j (fun p => slice p b' l h' = w)).card) :
          (routesWith G (j + 1) (fun p => slice p b l hl = w)).card ≤ D ^ (e + 1) :=
        h.trans ((Nat.mul_le_mul_left D (ih j b' h' hpred)).trans_eq (pow_succ' D e).symm)
      cases b with
      | zero =>
        apply step 0 (by omega)
        exact routesWith_card_extend_right_le D hD (fun _ _ hp => hp)
      | succ b =>
        apply step b (by omega)
        exact routesWith_card_extend_left_le D hD (fun p _ hp => (slice_tail p b l (by omega)).trans hp)

/-- The single-vertex slice estimate, specialized to the initial vertex. -/
theorem routesWith_card_first_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (j : ℕ) (u : W) :
    (routesWith G j (fun p => firstV p = u)).card ≤ D ^ j := by
  have h (p : Word W j) : slice p 0 0 (by omega) = (fun _ => u) ↔ firstV p = u := by
    constructor
    · intro h; exact congrFun h 0
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst i; exact h
  simpa only [h, Nat.sub_zero] using routesWith_card_slice_le D hD j 0 0 (by omega) (fun _ => u)

/-- Fixing a second vertex saves one neighbor choice, including when it is the last vertex. -/
theorem routesWith_card_first_hit_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (j : ℕ) (i : Fin (j + 1)) (hi : 0 < i.val) (u v : W) :
    (routesWith G j (fun p => firstV p = u ∧ p i = v)).card ≤ D ^ (j - 1) := by
  induction j with
  | zero => have := i.isLt; omega
  | succ j ih =>
    induction i using Fin.lastCases with
    | last =>
      calc
        _ ≤ (routesWith G j (fun p => firstV p = u)).card := by
          apply card_le_card_of_injOn (fun p : Word W (j + 1) => (Fin.init p : Word W j))
          · intro p hp
            obtain ⟨hr, hf, _⟩ := (mem_routesWith ..).mp hp
            exact (mem_routesWith ..).mpr ⟨hr.init, hf⟩
          · intro p hp q hq hcut
            have hpv := ((mem_routesWith ..).mp hp).2.2
            have hqv := ((mem_routesWith ..).mp hq).2.2
            exact word_eq_of_init_last hcut (hpv.trans hqv.symm)
        _ ≤ _ := by simpa using routesWith_card_first_le D hD j u
    | cast i =>
      have hj : j - 1 + 1 = j := by have := i.isLt; change 0 < i.val at hi; omega
      calc
        _ ≤ D * (routesWith G j (fun p => firstV p = u ∧ p i = v)).card :=
          routesWith_card_extend_right_le D hD (fun _ _ hp => hp)
        _ ≤ D * D ^ (j - 1) := Nat.mul_le_mul_left D (ih i hi)
        _ = D ^ (j + 1 - 1) := by rw [← pow_succ', hj, Nat.add_sub_cancel]

/-- The lower and upper path counts used by the two-apex construction. -/
theorem pathCounts : PathCountsLaw := by
  intro W _ G _
  exact ⟨fun d j hd => routesWith_card_lower d hd j,
    fun D hD => ⟨routesWith_card_slice_le D hD, routesWith_card_first_hit_le D hD⟩⟩

end Erdos571.Work
