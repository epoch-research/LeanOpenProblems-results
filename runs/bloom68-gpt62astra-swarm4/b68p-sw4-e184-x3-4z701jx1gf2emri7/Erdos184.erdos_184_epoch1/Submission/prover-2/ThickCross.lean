import Submission.ThickLayers
import Submission.ThickBooks
import Submission.ThickGreedy
import Submission.RankRoutes

/-! # Realizing the thick crossing part of a dense cluster graph

For each main path, use its class trace merely to certify reachability in the reduced
cluster graph. Take a *simple* reduced path, and concatenate short intracore links and
private offered edges along it. Loop erasure is allowed: any unused offers just stay
in the reserve remainder. The interiors are all of the color missing from the main
path; the short-link greedy lemma supplies disjointness and a bound on the degree used.
-/

namespace E184.Thick

variable {ι : Type*} {K : SimpleGraph ι}

private theorem reaches_cons {owner : ℕ → ι} {E : Edges}
    (adj : ∀ ⦃a b⦄, s(a,b) ∈ E → owner a = owner b ∨ K.Adj (owner a) (owner b))
    (x : ℕ) (p : List ℕ) {y : ℕ} (he : pedges (x::p) ⊆ E) (hy : (x::p).getLast? = some y) :
    K.Reachable (owner x) (owner y) := by
  induction p generalizing x with
  | nil =>
    obtain rfl : x = y := by simpa using hy
    exact SimpleGraph.Reachable.rfl
  | cons b p ih =>
    rw [pedges_cons_cons, Finset.insert_subset_iff] at he
    have ht := ih b he.2 ((List.getLast?_cons_cons ..).symm.trans hy)
    rcases adj he.1 with h | h
    · exact h ▸ ht
    · exact h.reachable.trans ht

private theorem reaches_endpoints {J : Type*} [Fintype J] {W E χ} (P : Words (J := J) W E χ)
    {owner : ℕ → ι} (adj : ∀ ⦃a b⦄, s(a,b) ∈ E → owner a = owner b ∨ K.Adj (owner a) (owner b))
    (j : J) : K.Reachable (owner (P.y j)) (owner (P.x j)) := by
  classical
  have hsub : pedges (P.word j) ⊆ E := by
    intro q hq
    rw [← P.span]
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hq⟩
  obtain ⟨p, hp⟩ := List.head?_eq_some_iff.mp (P.start j)
  exact (reaches_cons adj (P.x j) p (hp ▸ hsub) (hp ▸ P.finish j)).symm

/-- Given an intracore link oracle and an offered edge on each reduced adjacency,
lift a reduced walk to a short link in the actual graph. -/
private theorem across_walk {v : ι → Nodes} {f : Edges} {a : Nodes} {d : ℕ}
    (within : ∀ i, ∀ x ∈ v i, ∀ y ∈ v i, ShortLink f a x y d)
    (between : ∀ ⦃i j⦄, K.Adj i j → ∃ u ∈ v i, ∃ z ∈ v j, u ∈ a ∧ z ∈ a ∧ s(u,z) ∈ f)
    {i j : ι} (p : K.Walk i j) : ∀ x ∈ v i, ∀ y ∈ v j, ShortLink f a x y ((p.length+1)*(d+1)) := by
  induction p with
  | @nil i => simpa using fun x hx y hy => (within i x hx y hy).mono_length (by omega : d ≤ d+1)
  | @cons i k j hik p ih =>
    intro x hx y hy
    obtain ⟨u, hu, z, hz, hua, hza, he⟩ := between hik
    have hl := (within i x hx u hu).append (ShortLink.of_edge he) hua
    have hr := hl.append (ih z hz y hy) hza
    exact hr.mono_length (by simp only [SimpleGraph.Walk.length_cons]; nlinarith)

/-- The exact short-link oracle required for `greedy_mainResult`, on already chosen
private books. This only requires one offered edge joining each adjacent pair of clusters. -/
theorem route_from_class_book [Fintype ι] {J : Type*} [Fintype J]
    {W : Nodes} {E I R : Edges} {χ : ℕ → Fin 3} {t d L : ℕ}
    (P : Words (J := J) W E χ) (V : Books W R χ P.c L)
    (v : ι → Nodes) (e : ι → Edges) (owner : ℕ → ι) (K : SimpleGraph ι)
    (hv : ∀ i, v i ⊆ W) (hin : ∀ z ∈ W, z ∈ v (owner z)) (he : ∀ i, e i ⊆ I)
    (adj : ∀ ⦃a b⦄, s(a,b) ∈ E → owner a = owner b ∨ K.Adj (owner a) (owner b))
    (offer : ∀ j : J, ∀ ⦃i k⦄, K.Adj i k → ∃ u ∈ v i, ∃ z ∈ v k, s(u,z) ∈ V.B j)
    (routes : ∀ i c, Routes (v i) (e i) (col (v i) χ c) t d)
    (j : J) (ban : Nodes) (used : Edges) (hb : ban.card ≤ t)
    (hu : ∀ z ∈ W, (nbrs W used z).card ≤ t) :
    ShortLink ((I \ used) ∪ V.B j) ((col W χ (P.c j) \ ban) ∪ covered W (V.B j))
      (P.y j) (P.x j) (Fintype.card ι * (d+1)) := by
  classical
  let f := (I \ used) ∪ V.B j
  let a := (col W χ (P.c j) \ ban) ∪ covered W (V.B j)
  have hdeg (i : ι) (z : ℕ) (hz : z ∈ v i) : (nbrs (v i) used z).card ≤ t :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (hv i))).trans (hu z (hv i hz))
  have hwithin (i : ι) (x : ℕ) (hx : x ∈ v i) (y : ℕ) (hy : y ∈ v i) : ShortLink f a x y d := by
    have hp := routes i (P.c j) hx hy ban hb used (hdeg i)
    refine hp.mono ((Finset.sdiff_subset_sdiff_left _ (he i)).trans Finset.subset_union_left) ?_ le_rfl
    exact (Finset.sdiff_subset_sdiff_left _ (Finset.filter_subset_filter _ (hv i))).trans Finset.subset_union_left
  have hcross ⦃i k : ι⦄ (hk : K.Adj i k) : ∃ u ∈ v i, ∃ z ∈ v k, u ∈ a ∧ z ∈ a ∧ s(u,z) ∈ f := by
    obtain ⟨u, hui, z, hzk, hq⟩ := offer j hk
    exact ⟨u,hui,z,hzk, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv i hui, _, hq, Sym2.mem_mk_left ..⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv k hzk, _, hq, Sym2.mem_mk_right ..⟩), Finset.mem_union_right _ hq⟩
  obtain ⟨p,hp⟩ := (reaches_endpoints P adj j).exists_isPath
  have hy := (P.inside j (P.y j) (List.mem_of_mem_getLast? (P.finish j))).1
  have hx := (P.inside j (P.x j) (List.mem_of_mem_head? (P.start j))).1
  exact (across_walk hwithin hcross p (P.y j) (hin _ hy) (P.x j) (hin _ hx)).mono_length
    (Nat.mul_le_mul_right _ hp.length_lt)

open scoped Classical in
/-- Close all thick main edges, with explicit color/reserve and budget inputs. The
`owner` map is used only on `W`. The chosen cluster graph may have isolated vertices.
Cross-pair edge sets are *oriented* only in the `block` hypothesis, where either
orientation must admit some witnessing reserve index; the actual edges are unoriented. -/
theorem solve_cross_main {τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (solve : PathSolver) (W : Nodes) (E I R : Edges) (χ : ℕ → Fin 3)
    (v : ι → Nodes) (e : ι → Edges) (owner : ℕ → ι) (K : SimpleGraph ι) (U : τ → Edges)
    {H t d sat : ℕ} (hE : IsGraph W E) (hI : IsGraph W I) (hR : IsGraph W R)
    (hEI : Disjoint E I) (hER : Disjoint E R) (hIR : Disjoint I R)
    (hv : ∀ i, v i ⊆ W) (hin : ∀ z ∈ W, z ∈ v (owner z)) (he : ∀ i, e i ⊆ I)
    (adj : ∀ ⦃a b⦄, s(a,b) ∈ E → owner a = owner b ∨ K.Adj (owner a) (owner b))
    (block : ∀ ⦃i j⦄, K.Adj i j → ∃ k : τ, ∀ q ∈ U k, ∃ u ∈ v i, ∃ z ∈ v j, q = s(u,z))
    (routes : ∀ i c, Routes (v i) (e i) (col (v i) χ c) t d)
    (hsub : ∀ a, U a ⊆ R) (hdisj : Pairwise fun a b => Disjoint (U a) (U b))
    (hdeg : ∀ a z, z ∈ W → (nbrs W (U a) z).card ≤ H)
    (hsize : ∀ a colr, 6*W.card ≤ ((U a).filter (fun q => ∀ z∈q, χ z = colr)).card)
    (hsat : 0 < sat) (space : 2*(Fintype.card ι*(d+1))*(6*W.card) ≤ sat*t)
    (degree : sat+2+2*(15+Fintype.card τ*H) ≤ t) :
    MainResult W E I R (6*W.card) (sat+2+2*(15+Fintype.card τ*H)) := by
  classical
  obtain ⟨n,hn,⟨P⟩⟩ := words_of_path_solver solve W E χ hE
  obtain ⟨V, hvbook⟩ := exists_books U χ P.c hR hsub hdisj hdeg (fun a c => by simpa using hn.trans (hsize a c))
  have offer (z : Fin n) {i j : ι} (hk : K.Adj i j) : ∃ u ∈ v i, ∃ t ∈ v j, s(u,t) ∈ V.B z := by
    obtain ⟨k,hk'⟩ := block hk
    obtain ⟨q, hq, hu⟩ := hvbook z k
    obtain ⟨u, hi, y, hj, rfl⟩ := hk' q hu
    exact ⟨u,hi,y,hj,hq⟩
  have hbudget : Fintype.card (Fin n) ≤ 6*W.card := by simpa using hn
  have res := greedy_mainResult P V hE hI hR hEI hER hIR hsat
    ((Nat.mul_le_mul_left _ hbudget).trans space) degree
    (route_from_class_book P V v e owner K hv hin he adj (fun j _ _ h => offer j h) routes)
  obtain ⟨ii,rr,hii,hrr,hdeg,hparts⟩ := res
  exact ⟨ii,rr,hii,hrr,hdeg,hasParts_mono hparts hbudget⟩

end E184.Thick
