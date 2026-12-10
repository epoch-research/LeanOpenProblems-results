import Submission.Region

/-! # Short return routes on thick pairs of classes

The backbone is supported on clean vertices and omits every thin pair. Projecting
an original path therefore gives reachability on the thick-pair graph (a step
inside one class needs no edge). Erasing detours gives a simple return route.
-/

namespace EG184.Backbone

variable {g : Region}

theorem valid_clean (g : Region) : Valid g.clean g.backbone := by
  classical
  intro e he
  obtain ⟨hF, hc⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
  exact ⟨(g.valid e hF).1, hc⟩

private theorem clean_part {x : ℕ} (h : x ∈ g.clean) : g.part x ∈ g.us ∧ x ∈ g.part x := by
  apply g.part_spec
  obtain ⟨hw, hb⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨hw, fun ht => hb (Finset.mem_union_left _ (Finset.mem_union_left _ ht))⟩

theorem clean_not_reserve {x : ℕ} (h : x ∈ g.clean) : x ∉ g.R := fun hr =>
  (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hr))

private noncomputable def clsOf (x : ℕ) (h : x ∈ g.clean) : g.us := ⟨g.part x, (clean_part h).1⟩

private def thickGraph (g : Region) : SimpleGraph g.us where
  Adj U V := g.Thick U V
  symm := ⟨fun {U V} h => ⟨h.1.symm, (Reserve.between_comm g.F V U).symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem step {x y : ℕ} (hx : x ∈ g.clean) (hy : y ∈ g.clean) (he : ed x y ∈ g.backbone) :
    (thickGraph g).Reachable (clsOf x hx) (clsOf y hy) := by
  classical
  by_cases same : g.part x = g.part y
  · exact (Subtype.ext same : clsOf x hx = clsOf y hy) ▸ SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    refine ⟨same, lt_of_not_ge ?_⟩
    intro hthin
    obtain ⟨off, notThin⟩ := Finset.mem_sdiff.mp he
    refine notThin (Finset.mem_inter.mpr ⟨off, ?_⟩)
    obtain ⟨hu, hxu⟩ := clean_part hx
    obtain ⟨hv, hyv⟩ := clean_part hy
    rw [Region.thin, Finset.mem_biUnion]
    refine ⟨g.part x, hu, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨g.part y, hv, ?_⟩
    rw [Region.pairLayer, if_pos ⟨same, hthin⟩]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp off).1,
      ⟨x, hxu, Sym2.mem_mk_left ..⟩, ⟨y, hyv, Sym2.mem_mk_right ..⟩⟩

/-- Project a path prefix, suppressing all steps inside a class. -/
private theorem reach_mem (x : ℕ) (t : List ℕ) (hv : ∀ y ∈ x :: t, y ∈ g.clean)
    (he : ∀ e ∈ pathEdges (x :: t), e ∈ g.backbone) (z : ℕ) (hz : z ∈ x :: t) :
    (thickGraph g).Reachable (clsOf x (hv _ List.mem_cons_self)) (clsOf z (hv _ hz)) := by
  induction t generalizing x with
  | nil =>
    obtain rfl : z = x := by simpa using hz
    exact .refl _
  | cons y t ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact .refl _
    · have hv' : ∀ w ∈ y :: t, w ∈ g.clean := fun w hw => hv w (List.mem_cons_of_mem _ hw)
      have hxy : ed x y ∈ g.backbone := he _ (by change ed x y ∈ ed x y :: _; exact List.mem_cons_self)
      have he' : ∀ e ∈ pathEdges (y :: t), e ∈ g.backbone := fun e hm => he e (List.mem_cons_of_mem _ hm)
      exact (step (hv _ List.mem_cons_self) (hv' _ List.mem_cons_self) hxy).trans (ih y hv' he' hz')

/-- `cls 0` contains the last original vertex. The link at index `j` is to
be taken in the orientation `cls j → cls (j+1)`. Only `0,…,len` are used. -/
structure Route (g : Region) (p : List ℕ) where
  len : ℕ
  cls : ℕ → ↥g.us
  simple : Set.InjOn cls (Set.Iic len)
  len_le : len ≤ g.us.card
  start_mem : p.getLastD 0 ∈ (cls 0).val
  finish_mem : p.headD 0 ∈ (cls len).val
  adj : ∀ j : Fin len, g.Thick (cls j.val) (cls (j.val+1))

theorem Route.len_eq_zero_of_closed {p : List ℕ} (r : Route g p) (h : r.cls 0 = r.cls r.len) :
    r.len = 0 := (r.simple (Nat.zero_le _) (Nat.le_refl _) h).symm

theorem exists_route (g : Region) (p : List ℕ) (hne : p ≠ []) (hv : ∀ y ∈ p, y ∈ g.clean)
    (he : ∀ e ∈ pathEdges p, e ∈ g.backbone) : Nonempty (Route g p) := by
  obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hne
  let z := (x :: t).getLastD 0
  have hz : z ∈ x :: t := by simp [z, List.getLast?_eq_some_getLast hne]
  obtain ⟨w, hw⟩ := (reach_mem x t hv he z hz).symm.exists_isPath
  refine ⟨⟨w.length, w.getVert, hw.getVert_injOn, ?_, ?_, ?_, fun j => w.adj_getVert_succ j.isLt⟩⟩
  · simpa using hw.length_lt.le
  · rw [w.getVert_zero]; exact (clean_part (hv z hz)).2
  · rw [w.getVert_length]; exact (clean_part (hv x List.mem_cons_self)).2

end EG184.Backbone
