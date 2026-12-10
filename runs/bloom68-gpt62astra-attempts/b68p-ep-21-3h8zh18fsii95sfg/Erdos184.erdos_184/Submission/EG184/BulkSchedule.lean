import Submission.EG184.BulkBudget
import Submission.EG184.BulkLedger
import Submission.EG184.Expand

/-! # Greedy bulk routing and payment from a live ledger -/

open SimpleGraph

namespace EG184.Bulk

variable {V : Type*} [Fintype V]

/-- At the current request, endpoints must be allowed, even if saturated. -/
def CanRoute (G : SimpleGraph V) (L : Finset V) (T M N : ℕ) : Prop :=
  open Classical in
  ∀ {k e} (s : Ledger G L T M N k e) (B : Finset V), B.card ≤ 2*T + T*M →
    ∀ {x y : V}, x ∈ L → y ∈ L → ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ M ∧
      (∀ v ∈ p.support, v ∈ L) ∧ (∀ v ∈ inner p, v ∉ B ∧ s.load.count v < T) ∧
      ∀ z ∈ p.edges, z ∉ s.used.edgeSet

open Classical in
/-- Instantiate the single-request interface by deleting heavy, saturated, and local
vertices (except for the two current ends), and every previously committed edge. -/
theorem canRoute_of_expansion {G : SimpleGraph V} {S D : Finset V} {R N : ℕ}
    (hR : 100 ≤ R) (hn : R^200 ≤ Fintype.card V)
    (hex : ExpOn G S ((Fintype.card V : ℝ)/(R : ℝ)^2))
    (hD : D.card*R^70 ≤ 2*Fintype.card V) (hN : N*R^80 ≤ 2*(Fintype.card V)^2) :
    CanRoute G (S \ D) (Fintype.card V / R^10) (4*R^2) N := by
  classical
  let T := Fintype.card V / R^10
  let M := 4*R^2
  change CanRoute G (S \ D) T M N
  intro k e s B hB x y hx hy
  let A := saturated s.load T
  let C := (D ∪ A) ∪ B
  let F := C \ {x,y}
  have hsat : A.card*T ≤ N*M := (saturated_mass s.load T).trans <|
    (Nat.le_add_right s.load.card (k*M)).trans s.mass
  have hF : F.card ≤ D.card + A.card + (2*T + T*M) := by
    have h₁ : F.card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have h₂ := Finset.card_union_le (D ∪ A) B
    have h₃ := Finset.card_union_le D A
    change (D ∪ A ∪ B).card ≤ _ at h₂
    dsimp only [C] at h₁
    omega
  have hbudget := oracle_budget hR hn rfl rfl hD hN hsat hF s.maxDeg
  have hx' : x ∈ S \ F := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, by simp [F]⟩
  have hy' : y ∈ S \ F := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, by simp [F]⟩
  obtain ⟨p,hp,hl,hs,hf⟩ := bulk_route hR hex F s.used hbudget hx' hy'
  have miss (v : V) (hv : v ∈ inner p) : v ∉ C := by
    obtain ⟨hm,h₁,h₂⟩ := mem_inner.mp hv
    exact fun hc ↦ (Finset.mem_sdiff.mp (hs v hm)).2 (Finset.mem_sdiff.mpr ⟨hc, by simp [h₁,h₂]⟩)
  refine ⟨p,hp,hl,?_,?_,hf⟩
  · intro v hv
    by_cases h₁ : v = x
    · exact h₁ ▸ hx
    by_cases h₂ : v = y
    · exact h₂ ▸ hy
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hs v hv)).1, fun hd ↦ ?_⟩
    exact miss v (mem_inner.mpr ⟨hv,h₁,h₂⟩) (Finset.mem_union_left _ (Finset.mem_union_left _ hd))
  · intro v hv
    have hm := miss v hv
    refine ⟨fun hb ↦ hm (Finset.mem_union_right _ hb), lt_of_not_ge (fun hc ↦ ?_)⟩
    exact hm (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_saturated.mpr hc)))

open Classical in
/-- Route all remaining requests. The returned multiset `d` contains just the new
edges, not the edges that were already in the initial ledger. -/
theorem schedule {G : SimpleGraph V} {L : Finset V} {T M N : ℕ} (route : CanRoute G L T M N)
    (jobs : List (Job V)) (live : ∀ j ∈ jobs, Live j L T M)
    (s : Ledger G L T M N (jobSize jobs) (jobEnds jobs)) :
    ∃ (u : Ledger G L T M N 0 0) (d : Multiset (Sym2 V)),
      u.used.edgeFinset.val = s.used.edgeFinset.val + d ∧ cost (jobEdges jobs + d) ≤ jobs.length := by
  classical
  cases jobs with
  | nil =>
    refine ⟨s, 0, by simp, ?_⟩
    simpa only [jobEdges_nil, zero_add, List.length_nil, Multiset.card_zero] using
      cost_le_card (0 : Multiset (Sym2 V))
  | cons j js =>
    obtain ⟨x,hx,y,hy,hxy,B,hB,reduce⟩ := job_step (live j (by simp))
    obtain ⟨p,hp,hl,hL,hi,hf⟩ := route s B hB hx hy
    let q := p.mapLe (show G ≤ ⊤ from le_top)
    have hq : q.IsPath := hp.mapLe le_top
    have hlen : q.length ≤ M := by simpa only [q, Walk.length_mapLe] using hl
    have havoid (v : V) (hv : v ∈ inner q) : v ∈ L ∧ v ∉ B := by
      have hm : v ∈ inner p := by simpa only [q, inner_mapLe] using hv
      exact ⟨hL v (mem_inner.mp hm).1, (hi v hm).1⟩
    obtain ⟨r,b,hr,hk,he,hedge,hcost⟩ := reduce q hq hlen havoid
    have hk' : jobSize (r++js) + 1 = jobSize (j::js) := by simp only [jobSize_append, jobSize_cons]; omega
    have he' : jobEnds (r++js) + ends x y = jobEnds (j::js) := by
      rw [jobEnds_append, jobEnds_cons, ← he]; ac_rfl
    obtain ⟨s', hU⟩ := s.commit hp hxy hl hL hf (fun v hv ↦ (hi v hv).2) hk' he'
    have live' : ∀ i ∈ r++js, Live i L T M := fun i hi ↦
      (List.mem_append.mp hi).elim (hr i) (fun h ↦ live i (List.mem_cons_of_mem _ h))
    obtain ⟨u,d,hu,hpaid⟩ := schedule route (r++js) live' s'
    refine ⟨u, (p.edges : Multiset _) + d, ?_, ?_⟩
    · rw [hu,hU, add_assoc]
    · have heq : jobEdges (j::js) + ((p.edges : Multiset _) + d) = b + (jobEdges (r++js) + d) := by
        simp only [q, Walk.edges_mapLe_eq_edges] at hedge
        rw [jobEdges_cons, jobEdges_append]
        calc j.edges + jobEdges js + ((p.edges : Multiset _) + d) =
              (j.edges + (p.edges : Multiset _)) + (jobEdges js + d) := by ac_rfl
             _ = _ := by rw [hedge]; ac_rfl
      rw [heq]
      have h := cost_add_le b (jobEdges (r++js) + d)
      simp only [List.length_append, List.length_cons] at *
      omega
termination_by jobSize jobs
decreasing_by subst jobs; omega

end EG184.Bulk
