import Submission.RoutingAPI

/-!
# Robust short paths from ranked predecessor certificates

A bounded walk can be loop-erased without adding edges or vertices. Thus two short
links can be joined at an allowed vertex even if the links otherwise intersect.
-/

namespace E184

namespace ShortLink

private theorem edges_joint (l : List ℕ) (a : ℕ) (r : List ℕ) :
    pedges (l ++ a :: r) = pedges (l ++ [a]) ∪ pedges (a :: r) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    cases l with
    | nil => simp
    | cons v l => simpa only [List.cons_append, pedges_cons_cons, Finset.insert_union]
        using congrArg (insert s(u,v)) ih

/-- Keep the head of a nonempty word; if it occurs on the already simplified tail,
start there instead of prepending it. This preserves the last vertex and all used
vertices and edges were present in the input. -/
private theorem erase_loops (x : ℕ) (t : List ℕ) :
    ∃ r : List ℕ, (x :: r).Nodup ∧ (x :: r).getLast? = (x :: t).getLast? ∧
      (x :: r).Sublist (x :: t) ∧ pedges (x :: r) ⊆ pedges (x :: t) := by
  induction t generalizing x with
  | nil => exact ⟨[], by simp, rfl, .refl _, Finset.Subset.rfl⟩
  | cons b t ih =>
    obtain ⟨u, hn, hlast, hs, he⟩ := ih b
    by_cases hx : x ∈ b :: u
    · obtain ⟨l, r, hsplit⟩ := List.append_of_mem hx
      have hsub : (x :: r).Sublist (b :: u) := hsplit ▸ List.sublist_append_right l _
      refine ⟨r, hsub.nodup hn, ?_, hsub.trans (hs.cons x), ?_⟩
      · rw [List.getLast?_cons_cons, ← hlast, hsplit, List.getLast?_append, List.getLast?_cons]
        rfl
      · have hkeep : pedges (x :: r) ⊆ pedges (b :: u) := by
          rw [hsplit, edges_joint]
          exact Finset.subset_union_right
        exact (hkeep.trans he).trans (by rw [pedges_cons_cons]; exact Finset.subset_insert _ _)
    · refine ⟨b :: u, List.nodup_cons.mpr ⟨hx, hn⟩, ?_, hs.cons_cons x, ?_⟩
      · simpa only [List.getLast?_cons_cons] using hlast
      · simpa only [pedges_cons_cons] using Finset.insert_subset_insert s(x,b) he

variable {e e' : Edges} {allow allow' : Nodes} {x y z d d' : ℕ}

/-- A word satisfying all the short-link conditions except `Nodup` suffices. -/
theorem of_word {p : List ℕ} (hhead : p.head? = some x) (hlast : p.getLast? = some y)
    (hlen : p.length ≤ d + 1) (hverts : p.toFinset ⊆ insert x (insert y allow))
    (hedges : pedges p ⊆ e) : ShortLink e allow x y d := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
  obtain ⟨r, hn, hl, hs, he⟩ := erase_loops x t
  exact ⟨x :: r, hn, rfl, hl.trans hlast, hs.length_le.trans hlen,
    fun _ h => hverts (List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp h))), he.trans hedges⟩

/-- Enlarge the available edges, allowed vertices or length budget. -/
theorem mono (h : ShortLink e allow x y d) (he : e ⊆ e') (ha : allow ⊆ allow') (hd : d ≤ d') :
    ShortLink e' allow' x y d' := by
  obtain ⟨p, hn, hh, hl, hlen, hv, hp⟩ := h
  exact ⟨p, hn, hh, hl, hlen.trans (Nat.add_le_add_right hd 1),
    hv.trans (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ ha)), hp.trans he⟩

theorem mono_length (h : ShortLink e allow x y d) (hd : d ≤ d') : ShortLink e allow x y d' :=
  h.mono Finset.Subset.rfl Finset.Subset.rfl hd

/-- No edge or allowed helper is needed to link a vertex to itself. -/
protected theorem refl (x d : ℕ) : ShortLink e allow x x d :=
  ⟨[x], by simp, rfl, rfl, by simp, by simp, by simp⟩

/-- A single edge is a link with no interior vertices. -/
theorem of_edge (h : s(x,y) ∈ e) : ShortLink e allow x y 1 :=
  of_word (p := [x,y]) rfl rfl (by simp) (by simp) (by simpa)

/-- Concatenate links through an allowed joint and loop-erase; no disjointness is needed. -/
theorem append (h₁ : ShortLink e allow x z d) (h₂ : ShortLink e allow z y d') (hz : z ∈ allow) :
    ShortLink e allow x y (d + d') := by
  obtain ⟨p, _, hh₁, hl₁, hd₁, hv₁, he₁⟩ := h₁
  obtain ⟨q, _, hh₂, hl₂, hd₂, hv₂, he₂⟩ := h₂
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hl₁
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hh₂
  apply of_word (p := l ++ z :: r)
  · simpa only [List.head?_append, List.head?_cons] using hh₁
  · simp [hl₂]
  · simp only [List.length_append, List.length_cons] at hd₁ hd₂ ⊢
    omega
  · rw [List.toFinset_append] at hv₁ ⊢
    rw [Finset.insert_eq_of_mem hz] at hv₁
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (b := y) hz)] at hv₂
    exact Finset.union_subset
      ((Finset.subset_union_left.trans hv₁).trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))
      (hv₂.trans (Finset.subset_insert _ _))
  · rw [edges_joint]
    exact Finset.union_subset he₁ he₂

/-- One-edge extension with automatic truncation if the new endpoint was already visited. -/
theorem extend (h : ShortLink e allow x z d) (hz : z ∈ allow) (hzy : s(z,y) ∈ e) :
    ShortLink e allow x y (d + 1) := h.append (of_edge hzy) hz

end ShortLink

/-- More available edges/helpers, fewer deletions or more steps preserve routing. -/
theorem Routes.mono {v allow allow' : Nodes} {e e' : Edges} {t t' d d' : ℕ}
    (h : Routes v e allow t d) (he : e ⊆ e') (ha : allow ⊆ allow') (ht : t' ≤ t) (hd : d ≤ d') :
    Routes v e' allow' t' d' := by
  intro x hx y hy ban hb gone hg
  exact (h hx hy ban (hb.trans ht) gone (fun z hz => (hg z hz).trans ht)).mono
    (Finset.sdiff_subset_sdiff_left gone he) (Finset.sdiff_subset_sdiff_left ban ha) hd

namespace RankCert

variable {v allow ban : Nodes} {e e' gone : Edges} {m D t x y : ℕ}

/-- Candidates for the last hop into `y`. A seed candidate must retain its direct edge
from `x`; a nonseed candidate need not be adjacent to `x` in the retained graph. -/
abbrev candidates (c : RankCert v e m D x) (e' : Edges) (allow : Nodes) (y : ℕ) : Nodes :=
  (c.pred y).filter fun z => z ∈ allow ∧ s(y,z) ∈ e' ∧ (c.rk z ≤ 1 → s(x,z) ∈ e')

/-- A candidate outside all three bad sets survives: their union has size at most `3*t`.
The final vertex `y` and the start `x` need not avoid `ban`. -/
theorem exists_pred_after_deletions (c : RankCert v e m D x) (hy : y ∈ v)
    (hits : 3 * t < (c.candidates e' allow y).card) (hb : ban.card ≤ t)
    (hxg : (nbrs v gone x).card ≤ t) (hyg : (nbrs v gone y).card ≤ t) :
    ∃ z ∈ c.pred y, z ∈ allow \ ban ∧ s(z,y) ∈ e' \ gone ∧
      (c.rk z ≤ 1 → s(x,z) ∈ e' \ gone) := by
  let bad := ban ∪ nbrs v gone y ∪ nbrs v gone x
  have hbad : bad.card ≤ 3 * t := by
    have h₁ := Finset.card_union_le ban (nbrs v gone y)
    have h₂ := Finset.card_union_le (ban ∪ nbrs v gone y) (nbrs v gone x)
    dsimp only [bad]
    omega
  obtain ⟨z, hz, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbad.trans_lt hits)
  obtain ⟨hzp, hza, hyz, hseed⟩ := Finset.mem_filter.mp hz
  have hzv := c.inside y hy hzp
  simp only [bad, Finset.notMem_union, nbrs, Finset.mem_filter, hzv, true_and] at hnot
  refine ⟨z, hzp, Finset.mem_sdiff.mpr ⟨hza, hnot.1.1⟩, ?_,
    fun hl => Finset.mem_sdiff.mpr ⟨hseed hl, hnot.2⟩⟩
  rw [Sym2.eq_swap (a := z) (b := y)]
  exact Finset.mem_sdiff.mpr ⟨hyz, hnot.1.2⟩

/-- Once live predecessors are available, the rank controls the number of steps.
For the final target only, we may need one extra step from a predecessor of arbitrary
rank (if the target is itself a seed whose direct edge is missing). -/
theorem shortLink_of_pred (c : RankCert v e m D x) (hy : y ∈ v)
    (step : ∀ u ∈ v, x ≠ u → ∃ z ∈ c.pred u, z ∈ allow ∧ s(z,u) ∈ e' ∧
      (c.rk z ≤ 1 → s(x,z) ∈ e')) : ShortLink e' allow x y (max 1 D + 1) := by
  by_cases hxy : x = y
  · subst y
    exact ShortLink.refl _ _
  -- Seed rank may be zero in the abstract API, so a direct edge costs `max 1 r`.
  have reach (r : ℕ) : ∀ u ∈ v, c.rk u = r → (r ≤ 1 → s(x,u) ∈ e') →
      ShortLink e' allow x u (max 1 r) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro u hu hr hseed
      by_cases hxu : x = u
      · subst u
        exact ShortLink.refl _ _
      by_cases hsmall : r ≤ 1
      · exact (ShortLink.of_edge (hseed hsmall)).mono_length (le_max_left _ _)
      obtain ⟨z, hzp, hza, hzu, hs⟩ := step u hu hxu
      have hl : c.rk z < r := hr ▸ c.lower u hu (by omega) z hzp
      have prev := ih (c.rk z) hl z (c.inside u hu hzp) rfl hs
      exact (prev.extend hza hzu).mono_length (by omega)
  obtain ⟨z, hzp, hza, hzy, hs⟩ := step y hy hxy
  have hzv := c.inside y hy hzp
  have prev := reach (c.rk z) z hzv rfl hs
  exact (prev.extend hza hzy).mono_length (Nat.add_le_add_right (max_le_max_left 1 (c.bounded z hzv)) 1)

end RankCert

/-- Robust short paths from ranked certificates and more than `3*t` hits per ordered
pair of distinct endpoints. Only candidate membership matters: neither `e' ⊆ e` nor
`allow ⊆ v` is needed. -/
theorem routes_of_rank_hits {v allow : Nodes} {e e' : Edges} {m D t : ℕ}
    (C : ∀ x ∈ v, RankCert v e m D x)
    (hits : ∀ x (hx : x ∈ v) y, y ∈ v → x ≠ y →
      3 * t < ((C x hx).candidates e' allow y).card) : Routes v e' allow t (D + 2) := by
  intro x hx y hy ban hb gone hg
  apply ShortLink.mono_length ((C x hx).shortLink_of_pred hy ?_) (by omega)
  intro u hu hxu
  exact (C x hx).exists_pred_after_deletions hu (hits x hx u hu hxu) hb (hg x hx) (hg u hu)

/-- Graph-specialized form with the explicit filtered predecessor count. -/
theorem routes_of_rankCert {v allow : Nodes} {e e' : Edges} {m D t : ℕ}
    (_hg : IsGraph v e) (C : ∀ x ∈ v, RankCert v e m D x) (_hallow : allow ⊆ v)
    (hits : ∀ x (hx : x ∈ v) y, y ∈ v → x ≠ y →
      3 * t < (((C x hx).pred y).filter fun z => z ∈ allow ∧ s(y,z) ∈ e' ∧
        ((C x hx).rk z ≤ 1 → s(x,z) ∈ e')).card) : Routes v e' allow t (D + 2) :=
  routes_of_rank_hits C hits

end E184
