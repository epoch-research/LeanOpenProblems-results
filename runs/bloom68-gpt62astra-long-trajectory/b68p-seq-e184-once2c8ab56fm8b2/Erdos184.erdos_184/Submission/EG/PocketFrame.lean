import Submission.EG.PocketPath
import Submission.EG.PocketRotation

/-! # The combinatorial endpoint pocket

Its tips all lie on one closable path segment, and their entire ambient
neighborhood is trapped at cost at most three vertices per tip. -/

namespace EG.Pocket

variable {W T X : Finset ℕ} {E : Edges}

private theorem reach_path {s q t : List ℕ} (hp : Path W E (s ++ t)) (hr : Reach E s q) :
    Path W E (q ++ t) := by
  have h := hr.perm.append_right t
  exact ⟨h.nodup_iff.mpr hp.nodup, fun _ hx => hp.vertices
    (List.mem_toFinset.mpr (h.mem_iff.mp (List.mem_toFinset.mp hx))), hr.chain_append hp.chain⟩

/-- The closed word is allowed to have only two distinct vertices: in that case
`trapped` already gives a small pocket, without using this word as a cycle. -/
structure Frame (W : Finset ℕ) (E : Edges) (a : ℕ) (l : List ℕ) (T A : Finset ℕ) : Prop where
  nodup : (a :: l).Nodup
  vertices : (a :: l).toFinset ⊆ W
  edges : edgesOf ((a :: l) ++ [a]) ⊆ E
  trapped : T ⊆ (a :: l).toFinset
  subset : A ⊆ T
  nonempty : A.Nonempty
  size : T.card ≤ 3 * A.card
  neighbors : ∀ x ∈ A, nbr W E x ⊆ T
  positive : ∀ x ∈ A, 0 < (nbr W E x).card

theorem endpoint_frame (hO : On W E) (hE : E.Nonempty) :
    ∃ a l T A, Frame W E a l T A := by
  obtain ⟨s, t, hc, hp, hlock⟩ := extremal_path hO hE
  have hn := (List.nodup_append.mp hp.nodup).1
  have hv : s.toFinset ⊆ W := fun _ hx => hp.vertices
    (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))
  obtain ⟨T, hTs, hAT, hsize, hbox⟩ := rotation_box (E := E) hn
  have hnb : ∀ x ∈ tips E s, nbr W E x ⊆ T := by
    intro x hx y hy
    obtain ⟨u, hr⟩ := tip_iff.mp hx
    have hyq := hlock x u (reach_path hp hr) hr.perm.length_eq y hy
    have he := (Finset.mem_filter.mp hy).2
    exact hbox x hx y (hr.perm.mem_iff.mp hyq) (fun h => no_loop hO (h ▸ he)) he
  obtain ⟨a, b, r, hs, hab⟩ := hc
  have hlen : 2 ≤ s.length := by simp [hs]
  have hpos : ∀ x ∈ tips E s, 0 < (nbr W E x).card := by
    intro x hx
    obtain ⟨u, hr⟩ := tip_iff.mp hx
    have hlen' := hr.perm.length_eq
    cases u with
    | nil => simp at hlen'; omega
    | cons y u =>
      have hq := reach_path hp hr
      have hy : y ∈ ((x :: y :: u) ++ t).toFinset := by simp
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hq.vertices hy, hq.chain.rel⟩⟩
  subst s
  have hcyc := hp.chain.left_of_append.append (List.isChain_singleton a) (by
    simpa only [List.getLast?_concat, List.head?_cons, Option.mem_some_iff, forall_eq'] using
      (show edge b a ∈ E by rwa [edge_comm]))
  exact ⟨a, r ++ [b], T, _, ⟨hn, hv, chain_edges hcyc, hTs, hAT,
    ⟨a, tip_iff.mpr ⟨_, Reach.start⟩⟩, hsize, hnb, hpos⟩⟩

/-- Pass from a trapped neighborhood to the edge-based interface. -/
theorem hits_inside (hO : On W E) (hXT : X ⊆ T) (hnb : ∀ x ∈ X, nbr W E x ⊆ T) :
    hits X E ⊆ inside T E := by
  intro e he
  obtain ⟨heE, hX⟩ := Finset.mem_filter.mp he
  obtain ⟨h₁, h₂, hlt⟩ := hO e heE
  have he' : edge e.1 e.2 ∈ E := by rwa [canonical hlt]
  refine Finset.mem_filter.mpr ⟨heE, ?_⟩
  rcases hX with hx | hx
  · exact ⟨hXT hx, hnb _ hx (Finset.mem_filter.mpr ⟨h₂, he'⟩)⟩
  · exact ⟨hnb _ hx (Finset.mem_filter.mpr ⟨h₁, by rwa [edge_comm]⟩), hXT hx⟩

/-- For a vertex with trapped neighborhood, restricting the graph preserves its
degree exactly, not just up to a factor. -/
theorem nbr_inside_eq {x : ℕ} (hTW : T ⊆ W) (hx : x ∈ T) (hnb : nbr W E x ⊆ T) :
    nbr T (inside T E) x = nbr W E x := by
  ext y
  constructor
  · intro h
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hTW hy, (Finset.mem_filter.mp he).1⟩
  · intro h
    have hy := hnb h
    refine Finset.mem_filter.mpr ⟨hy, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2, ?_⟩⟩
    rcases le_total x y with hle | hle
    · simpa only [edge, min_eq_left hle, max_eq_right hle] using And.intro hx hy
    · simpa only [edge, min_eq_right hle, max_eq_left hle] using And.intro hy hx

end EG.Pocket
