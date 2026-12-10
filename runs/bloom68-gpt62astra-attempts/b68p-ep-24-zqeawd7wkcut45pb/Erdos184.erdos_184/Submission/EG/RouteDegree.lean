import Submission.EG.RoutePath

/-! # Incidence accounting for the greedy routing step -/
namespace EG.Route

/-- Precisely the edges between successive vertices. -/
abbrev pathEdges (l : List ℕ) : Edges := (line l).toFinset

theorem mem_of_mem_line {v : ℕ} {e : Edge} (hv : v ∈ e) :
    ∀ {l : List ℕ}, e ∈ line l → v ∈ l
  | [], he => by simp [line] at he
  | [_], he => by simp [line] at he
  | x :: y :: ys, he => by
    rcases List.mem_cons.mp (show e ∈ s(x,y) :: line (y :: ys) from he) with rfl | he
    · exact List.mem_cons.mpr ((Sym2.mem_iff.mp hv).imp_right fun h => List.mem_cons.mpr (.inl h))
    · exact List.mem_cons_of_mem _ (mem_of_mem_line hv he)

theorem line_nodup : ∀ {l : List ℕ}, l.Nodup → (line l).Nodup
  | [], _ => by simp [line]
  | [_], _ => by simp [line]
  | x :: y :: ys, hl => by
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    exact List.nodup_cons.mpr ⟨fun he => hx (mem_of_mem_line (Sym2.mem_mk_left x y) he), line_nodup ht⟩

theorem Path.edges_inside {F R x y l} (hp : Path F R x y l) : pathEdges l ⊆ inside F R := by
  classical
  intro e he
  exact Finset.mem_filter.mpr ⟨hp.edges he, fun v hv => hp.vertices
    (List.mem_toFinset.mpr (mem_of_mem_line hv (List.mem_toFinset.mp he)))⟩

theorem Path.card_edges {F R x y l} (hp : Path F R x y l) : (pathEdges l).card = (line l).length :=
  List.toFinset_card_of_nodup (line_nodup hp.simple)

theorem Path.eq_singleton {F R x l} (hp : Path F R x x l) : l = [x] := by
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons a as =>
    have ha : a = x := Option.some.inj hp.first
    cases as with
    | nil => rw [ha]
    | cons b bs =>
      have hx := hp.last
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)] at hx
      exact ((List.nodup_cons.mp hp.simple).1 (ha ▸ Option.some.inj hx ▸ List.getLast_mem _)).elim

theorem degree_union_le (A B : Edges) (S : VSet) (v : ℕ) :
    (nbr (A ∪ B) v S).card ≤ (nbr A v S).card + (nbr B v S).card := by
  have h : nbr (A ∪ B) v S = nbr A v S ∪ nbr B v S := by ext; simp [nbr, and_or_left]
  rw [h]; exact Finset.card_union_le ..

/-- A neighbor determines its incident edge injectively, even for an
arbitrary edge set not supported on the displayed vertices. -/
private theorem degree_le_incident (A : Edges) (S : VSet) (v : ℕ) :
    (nbr A v S).card ≤ (A.filter (v ∈ ·)).card := by
  apply Finset.card_le_card_of_injOn (Sym2.mkEmbedding v) _ (Sym2.mkEmbedding v).injective.injOn
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left ..⟩

/-- Handshake upper bound; unlike an equality this does not require `On S A`. -/
theorem sum_degree_le (A : Edges) (S : VSet) : (∑ v ∈ S, (nbr A v S).card) ≤ 2 * A.card := calc
  _ ≤ ∑ v ∈ S, (A.filter (v ∈ ·)).card := Finset.sum_le_sum fun v _ => degree_le_incident A S v
  _ = ∑ v ∈ S, ∑ e ∈ A, if v ∈ e then 1 else 0 := by simp
  _ = ∑ e ∈ A, (S.filter (· ∈ e)).card := by rw [Finset.sum_comm]; simp
  _ ≤ ∑ _e ∈ A, 2 := by
    apply Finset.sum_le_sum
    intro e _
    have hsub : S.filter (· ∈ e) ⊆ e.toFinset := fun v hv => Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    exact (Finset.card_le_card hsub).trans (by rw [Sym2.card_toFinset]; split <;> decide)
  _ = _ := by simp [Nat.mul_comm]

/-- Threshold vertices are counted by incidences, not by path intersections. -/
noncomputable def hot (U : Edges) (S : VSet) (T : ℝ) : VSet := by
  classical exact S.filter (fun v => T ≤ ((nbr U v S).card : ℝ))

theorem mem_hot {U S T v} : v ∈ hot U S T ↔ v ∈ S ∧ T ≤ ((nbr U v S).card : ℝ) := by
  classical exact Finset.mem_filter

theorem card_hot_le (U : Edges) (S : VSet) {T : ℝ} (hT : 0 < T) :
    ((hot U S T).card : ℝ) ≤ 2 * U.card / T := by
  apply (le_div_iff₀ hT).mpr
  calc
    _ = ∑ _v ∈ hot U S T, T := by simp
    _ ≤ ∑ v ∈ hot U S T, ((nbr U v S).card : ℝ) := Finset.sum_le_sum fun _ hv => (mem_hot.mp hv).2
    _ ≤ ∑ v ∈ S, ((nbr U v S).card : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset (f := fun v => (nbr U v S).card) (show hot U S T ⊆ S from Finset.filter_subset ..)
    _ ≤ _ := by exact_mod_cast sum_degree_le U S

private theorem degree_single (x y v : ℕ) (S : VSet) :
    (nbr {s(x,y)} v S).card ≤ (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  apply (degree_le_incident ..).trans
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, eq_comm (a := v)]
  all_goals exact (Finset.card_filter_le ..).trans (by simp)

/-- In a word, count the two available incidences per occurrence. At each
of the two ends one incidence is unused, even if the two ends coincide. -/
private theorem degree_word (v : ℕ) (S : VSet) (x : ℕ) : ∀ xs : List ℕ,
    (nbr (pathEdges (x :: xs)) v S).card + (if x = v then 1 else 0) +
      (if (x :: xs).getLast? = some v then 1 else 0) ≤ 2 * (x :: xs).count v
  | [] => by by_cases h : x = v <;> simp [line, nbr, h]
  | y :: ys => by
    have ih := degree_word v S y ys
    have hu := degree_union_le ({s(x,y)}) (pathEdges (y :: ys)) S v
    have hs := degree_single x y v S
    rw [Finset.singleton_union] at hu
    simp only [pathEdges] at hu
    simp only [pathEdges, line, List.toFinset_cons, List.getLast?_cons_cons, List.count_cons,
      beq_iff_eq] at ⊢
    simp only [pathEdges, List.count_cons, beq_iff_eq] at ih
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp only [hx, hy, if_true, if_false] at * <;> omega

theorem Path.degree_le_two {E R x y l} (hp : Path E R x y l) (S : VSet) (v : ℕ) :
    (nbr (pathEdges l) v S).card ≤ 2 := by
  have hn := List.nodup_iff_count_le_one.mp hp.simple v
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons a as => have := degree_word v S a as; omega

theorem Path.degree_le_one {E R x y l} (hp : Path E R x y l) (S : VSet) {v : ℕ}
    (hv : v = x ∨ v = y) : (nbr (pathEdges l) v S).card ≤ 1 := by
  have hn := List.nodup_iff_count_le_one.mp hp.simple v
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons a as =>
    have hw := degree_word v S a as
    have ha : a = x := Option.some.inj hp.first
    rcases hv with rfl | rfl
    · simp only [ha, if_true] at hw; subst a; omega
    · simp only [hp.last, if_true] at hw; omega

theorem degree_zero_of_not_mem {l : List ℕ} {v : ℕ} (S : VSet) (hv : v ∉ l.toFinset) :
    (nbr (pathEdges l) v S).card = 0 := by
  apply Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro w hw
  exact hv (List.mem_toFinset.mpr (mem_of_mem_line (Sym2.mem_mk_left ..)
    (List.mem_toFinset.mp (Finset.mem_filter.mp hw).2)))

end EG.Route
