import Submission.E74Common

/-!
# Coloring by nested bipartite shells

The local hypothesis gives a two-coloring on a large neighborhood of the
current bad edges, with at most one fewer defect. We shrink the neighborhood
to a boundary annulus free of the new defects. A recursive four-coloring of
the interior uses just one palette on this annulus, so it glues to the other
palette used on the exterior.
-/

open SimpleGraph

namespace E74

variable {V : Type*}

/-- At this radius there are more candidate annuli, of width `shellRad m + 1`,
than there can be endpoints among `m` edges. -/
def shellRad : ℕ → ℕ
  | 0 => 0
  | m + 1 => (2*m + 1) * (shellRad m + 1)

private def Supported (G : SimpleGraph V) (D : Set V) (b : V → Fin 2) (B : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ D → y ∈ D → G.Adj x y → b x = b y → x ∈ B

private theorem supported_of_good {G : SimpleGraph V} {D : Set V} {k : ℕ} (h : Good G D k) :
    ∃ b B, B.card ≤ 2*k ∧ Supported G D b B := by
  classical
  rcases h with ⟨b, E, hE, hc⟩
  refine ⟨b, E.biUnion Sym2.toFinset, ?_, ?_⟩
  · calc
      _ ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E, 2 := by
        apply Finset.sum_le_sum
        intro e _
        rw [Sym2.card_toFinset]
        split <;> decide
      _ ≤ 2*k := by simpa [mul_comm] using Nat.mul_le_mul_left 2 hE
  · intro x y hx hy hxy heq
    exact Finset.mem_biUnion.mpr ⟨s(x,y), hc hx hy hxy heq, Sym2.mem_toFinset.mpr (by simp)⟩

private lemma center_near (G : SimpleGraph V) (r : ℕ) {B : Finset V} {v : V} (hv : v ∈ B) :
    v ∈ Near G r B := ⟨v, hv, .nil, Nat.zero_le _⟩

private lemma shell_near_mono (G : SimpleGraph V) {r s : ℕ} (hrs : r ≤ s) (B : Finset V) :
    Near G r B ⊆ Near G s B := by
  rintro x ⟨b, hb, p, hp⟩
  exact ⟨b, hb, p, hp.trans hrs⟩

private lemma shell_join {G : SimpleGraph V} {r s : ℕ} {A B : Finset V}
    (hAB : ∀ a ∈ A, a ∈ Near G s B) {x y : V} (hxy : G.Adj x y) (hx : x ∈ Near G r A) :
    y ∈ Near G (s+(r+1)) B := by
  obtain ⟨a, ha, p, hp⟩ := hx
  obtain ⟨b, hb, q, hq⟩ := hAB a ha
  refine ⟨b, hb, .cons hxy.symm (p.append q), ?_⟩
  simp only [Walk.length_append, Walk.length_cons]
  omega

/-- A chain of subsets bounded in size by `k` cannot strictly grow at each of `k+1` steps. -/
private lemma steady_link {t : ℕ → Finset V} {k : ℕ} (hmono : Monotone t)
    (hbound : ∀ i, (t i).card ≤ k) : ∃ i ≤ k, t (i+1) = t i := by
  by_contra! h
  have hlt (i : ℕ) (hi : i ≤ k) : (t i).card < (t (i+1)).card := by
    exact Finset.card_lt_card <| lt_iff_le_and_ne.mpr ⟨hmono (Nat.le_succ i), Ne.symm (h i hi)⟩
  have hr (i : ℕ) (hi : i ≤ k+1) : i ≤ (t i).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := hlt i (by omega)
      omega
  have := hr (k+1) le_rfl
  have := hbound (k+1)
  omega

private def flipPal (p : Bool × Fin 2) : Bool × Fin 2 := (!p.1, p.2)

private theorem flipPal_inj : Function.Injective flipPal := by
  intro x y h
  simpa [flipPal] using congrArg flipPal h

private def ProperOn (G : SimpleGraph V) (D : Set V) (c : V → Bool × Fin 2) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ D → y ∈ D → G.Adj x y → c x ≠ c y

private theorem shell_coloring (G : SimpleGraph V)
    (h : ∀ (m : ℕ) (B : Finset V), B.card ≤ 2*(m+1) → Good G (Near G (shellRad (m+1)) B) m)
    (k : ℕ) {D : Set V} {b : V → Fin 2} {B : Finset V} (hB : B.card ≤ 2*k)
    (hbad : Supported G D b B) :
    ∃ c, ProperOn G D c ∧ ∀ x ∉ Near G (shellRad k) B, c x = (false, b x) := by
  classical
  induction k generalizing D b B with
  | zero =>
    have h0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨(fun x => (false, b x)), ?_, by simp⟩
    intro x y hx hy hxy heq
    have := hbad hx hy hxy (congrArg Prod.snd heq)
    simp [h0] at this
  | succ k ih =>
    obtain ⟨b', B', hcard, hbad'⟩ := supported_of_good (h k B hB)
    let width := shellRad k + 1
    let T (i : ℕ) := B'.filter (· ∈ Near G (i*width) B)
    have hm : Monotone T := by
      intro i j hij x hx
      obtain ⟨hb', hnear⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hb', shell_near_mono G (Nat.mul_le_mul_right width hij) B hnear⟩
    have ht (i : ℕ) : (T i).card ≤ 2*k := (Finset.card_filter_le _ _).trans hcard
    obtain ⟨i, hi, hgap⟩ := steady_link hm ht
    let I := Near G ((i+1)*width) B
    have hIBig : I ⊆ Near G (shellRad (k+1)) B := by
      apply shell_near_mono
      exact Nat.mul_le_mul_right width (Nat.succ_le_succ hi)
    have hBiSmall (v) (hv : v ∈ T (i+1)) : v ∈ Near G (i*width) B :=
      (Finset.mem_filter.mp (hgap ▸ hv : v ∈ T i)).2
    have hbadI : Supported G (D ∩ I) b' (T (i+1)) := by
      intro x y hx hy hxy heq
      exact Finset.mem_filter.mpr ⟨hbad' (hIBig hx.2) (hIBig hy.2) hxy heq, hx.2⟩
    obtain ⟨d, dprop, dout⟩ := ih (ht (i+1)) hbadI
    have boundary {x y} (hxy : G.Adj x y) (hy : y ∉ I) : d x = (false, b' x) := by
      apply dout
      intro hx
      have hn := shell_join hBiSmall hxy hx
      apply hy
      simpa [I, Nat.succ_mul, width] using hn
    let c (x : V) := if x ∈ I then flipPal (d x) else (false, b x)
    have cross {x y} (hxy : G.Adj x y) (hx : x ∈ I) (hy : y ∉ I) : c x ≠ c y := by
      simp [c, hx, hy, boundary hxy hy, flipPal]
    refine ⟨c, ?_, ?_⟩
    · intro x y hx hy hxy
      by_cases xi : x ∈ I <;> by_cases yi : y ∈ I
      · simpa [c, xi, yi, flipPal_inj.eq_iff] using dprop ⟨hx, xi⟩ ⟨hy, yi⟩ hxy
      · exact cross hxy xi yi
      · exact Ne.symm (cross hxy.symm yi xi)
      · intro heq
        have hbb : b x = b y := by simpa [c, xi, yi] using heq
        exact xi (center_near G _ (hbad hx hy hxy hbb))
    · intro x hx
      exact if_neg fun xi => hx (hIBig xi)

/-- A two-coloring with finitely many defects can be repaired using two palettes
if bounded-radius neighborhoods always admit a coloring with fewer defects. -/
theorem four_of_good (G : SimpleGraph V)
    (h : ∀ (m : ℕ) (B : Finset V), B.card ≤ 2*(m+1) → Good G (Near G (shellRad (m+1)) B) m)
    {W : Set V} {k : ℕ} (hW : Good G W k) :
    ∃ c : V → Bool × Fin 2, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y := by
  obtain ⟨_, _, hs, hb⟩ := supported_of_good hW
  obtain ⟨c, hc, _⟩ := shell_coloring G h k hs hb
  exact ⟨c, hc⟩

end E74
