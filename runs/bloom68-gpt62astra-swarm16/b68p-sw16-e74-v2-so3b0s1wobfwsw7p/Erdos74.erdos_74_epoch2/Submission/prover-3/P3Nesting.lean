import Submission.P2Gap

/-! # Coloring a graph with decreasing local defects

Suppose one is given a set of at most `2*(t+1)` exceptional vertices.
If its large neighborhood has a bipartition with at most `2*t` exceptional
vertices, we can look inside this neighborhood and handle these new exceptions
recursively.  To glue the colorings we use a buffer zone chosen disjoint from
the exceptional vertices. -/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- Closed graph-metric neighborhood of a finite set, with vertices in other
components excluded. -/
def ball (G : SimpleGraph V) (X : Finset V) (r : ℕ) : Set V :=
  {v | ∃ x ∈ X, ∃ p : G.Walk x v, p.length ≤ r}

/-- `c` is a proper labeling of the subgraph induced by `S`. -/
def properOn {α : Type*} (G : SimpleGraph V) (S : Set V) (c : V → α) : Prop :=
  ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → c u ≠ c v

private theorem ball_mono {G : SimpleGraph V} {X : Finset V} {r s : ℕ} (h : r ≤ s) :
    ball G X r ⊆ ball G X s := by
  rintro _ ⟨x, hx, p, hp⟩
  exact ⟨x, hx, p, hp.trans h⟩

private theorem mem_ball_of_mem {G : SimpleGraph V} {X : Finset V} {x : V} {r : ℕ}
    (hx : x ∈ X) : x ∈ ball G X r :=
  ⟨x, hx, Walk.nil, Nat.zero_le _⟩

private theorem ball_spread {G : SimpleGraph V} {X Y : Finset V} {a b : ℕ} {u v : V}
    (h : ∀ y ∈ Y, y ∈ ball G X a) (hu : u ∈ ball G Y b) (huv : G.Adj u v) :
    v ∈ ball G X (a+b+1) := by
  obtain ⟨y, hy, p, hp⟩ := hu
  obtain ⟨x, hx, q, hq⟩ := h y hy
  exact ⟨x, hx, (q.append p).concat huv, by simpa using Nat.add_le_add_right (Nat.add_le_add hq hp) 1⟩

private noncomputable def depth (G : SimpleGraph V) (X : Finset V) (y : V) : ℕ := by
  classical
  exact if h : ∃ d, y ∈ ball G X d then Nat.find h else 0

private theorem depth_spec {G : SimpleGraph V} {X : Finset V} {y : V} {r : ℕ}
    (hy : y ∈ ball G X r) : y ∈ ball G X (depth G X y) ∧ depth G X y ≤ r := by
  classical
  have h : ∃ d, y ∈ ball G X d := ⟨r, hy⟩
  simp only [depth, dif_pos h]
  exact ⟨Nat.find_spec h, Nat.find_min' h hy⟩

private def switch (z : Bool × Bool) : Bool × Bool := (!z.1, z.2)

private theorem switch_inj : Function.Injective switch := by
  rintro ⟨a, b⟩ ⟨e, f⟩ h
  cases a <;> cases e <;> simp_all [switch]

/-- Every finite part can be properly colored if small sets of defects can be
repaired locally. -/
theorem colorable_finset_of_ball (G : SimpleGraph V)
    (hlocal : ∀ (t : ℕ) (X : Finset V), X.card ≤ 2*(t+1) →
      ∃ (Y : Finset V) (c : V → Bool), Y.card ≤ 2*t ∧
        properOn G (ball G X (radius (t+1)) \ (Y : Set V)) c) (S : Finset V) :
    ∃ z : V → Bool × Bool, properOn G (S : Set V) z := by
  classical
  -- The coloring produced by the induction uses just the first pair of colors
  -- away from the neighborhood of the current defect vertices.
  have repair (t : ℕ) : ∀ (X : Finset V) (W : Set V) (c : V → Bool), X.card ≤ 2*t →
      properOn G (W \ (X : Set V)) c →
      ∃ z : V → Bool × Bool, properOn G W z ∧
        ∀ v, v ∉ ball G X (radius t) → z v = (false, c v) := by
    induction t with
    | zero =>
      intro X W c hX hc
      have he : X = ∅ := Finset.card_eq_zero.mp (by omega)
      subst X
      refine ⟨fun v => (false, c v), ?_, fun _ _ => rfl⟩
      intro u v hu hv huv heq
      exact hc (by simpa using hu) (by simpa using hv) huv (congrArg Prod.snd heq)
    | succ t ih =>
      intro X W c hX hc
      obtain ⟨Y, c', hY, hc'⟩ := hlocal t X hX
      obtain ⟨a, ha, hg⟩ := thickGap (Y.image (depth G X)) (Finset.card_image_le.trans hY)
      let A := ball G X (a + radius t + 1)
      let T := Y.filter (· ∈ A)
      have hT : ∀ y ∈ T, y ∈ ball G X a := by
        intro y hy
        obtain ⟨hyY, hyA⟩ := Finset.mem_filter.mp hy
        have hd := depth_spec (G := G) (X := X) (r := a + radius t + 1) hyA
        rcases hg (depth G X y) (Finset.mem_image_of_mem _ hyY) with h | h
        · exact ball_mono h hd.1
        · omega
      have hsub : A ⊆ ball G X (radius (t+1)) := ball_mono ha
      have hA : properOn G (A \ (T : Set V)) c' := by
        intro u v hu hv
        have hclean (x : V) (hx : x ∈ A \ (T : Set V)) : x ∈ ball G X (radius (t+1)) \ (Y : Set V) :=
          ⟨hsub hx.1, fun h => hx.2 (Finset.mem_filter.mpr ⟨h, hx.1⟩)⟩
        exact hc' (hclean u hu) (hclean v hv)
      obtain ⟨z, hz, hzbase⟩ := ih T A c' ((Finset.card_filter_le ..).trans hY) hA
      -- Every vertex adjacent to the exterior of A is far from T.
      have hb {u v : V} (huv : G.Adj u v) (hv : v ∉ A) : z u = (false, c' u) :=
        hzbase u fun hu => hv (ball_spread hT hu huv)
      let z' : V → Bool × Bool := fun v => if v ∈ A then switch (z v) else (false, c v)
      refine ⟨z', ?_, ?_⟩
      · intro u v hu hv huv
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · simpa only [z', if_pos huA, if_pos hvA] using switch_inj.ne (hz huA hvA huv)
        · simp [z', huA, hvA, hb huv hvA, switch]
        · simp [z', huA, hvA, hb huv.symm huA, switch]
        · have hn {x : V} (h : x ∉ A) : x ∉ X := fun hm => h (mem_ball_of_mem hm)
          simpa [z', huA, hvA] using hc ⟨hu, hn huA⟩ ⟨hv, hn hvA⟩ huv
      · intro v hv
        have hvA : v ∉ A := fun h => hv (hsub h)
        simp [z', hvA]
  obtain ⟨z, hz, -⟩ := repair S.card S (S : Set V) (fun _ => false)
    (by omega) (by simp [properOn])
  exact ⟨z, hz⟩

/-- The four-color conclusion for a finite ambient vertex type. -/
theorem colorable_of_ball [Fintype V] (G : SimpleGraph V)
    (hlocal : ∀ (t : ℕ) (X : Finset V), X.card ≤ 2*(t+1) →
      ∃ (Y : Finset V) (c : V → Bool), Y.card ≤ 2*t ∧
        properOn G (ball G X (radius (t+1)) \ (Y : Set V)) c) : G.Colorable 4 := by
  obtain ⟨z, hz⟩ := colorable_finset_of_ball G hlocal Finset.univ
  let C : G.Coloring (Bool × Bool) := Coloring.mk z fun h => hz (Finset.mem_univ _) (Finset.mem_univ _) h
  simpa using C.colorable

end E74
