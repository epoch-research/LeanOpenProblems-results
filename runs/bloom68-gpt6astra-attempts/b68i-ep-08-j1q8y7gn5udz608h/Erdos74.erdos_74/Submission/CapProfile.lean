import Submission.CapDefs
import Submission.Cuts
import Submission.CapCuts

/-!
# Small-profile transfer from an annular cap

On at most `r` vertices, a component containing an apex cannot reach levels zero
or one: a simple path to the apex would have at least `r` edges. Such components
are properly colored by level parity. The remaining components consist entirely
of original vertices, and any cut on those originals extends over the removed
components without introducing additional bad edges.
-/

namespace Erdos74Finite

open SimpleGraph

universe u
variable {V : Type u}

namespace CapProfile

/-- The cap preserves the levelled condition when its apices have level `r + 1`. -/
lemma cap_levelled (G : SimpleGraph V) (level : V → ℕ) (r : ℕ)
    (hlev : Levelled G level) : Levelled (cap G level r) (capLevel G level r) := by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y => exact hlev hxy
    | inr C => exact Or.inr (Or.inl (congrArg (· + 1) hxy.1))
  | inr C =>
    cases y with
    | inl y => exact Or.inr (Or.inr (congrArg (· + 1) hxy.1))
    | inr D => exact hxy.elim

/-- Levels can increase by at most the length of a walk. -/
lemma walk_level_le (G : SimpleGraph V) (level : V → ℕ)
    (hlev : Levelled G level) {x y : V} (p : G.Walk x y) :
    level y ≤ level x + p.length := by
  induction p with
  | nil => simp
  | @cons x z y hxz p ih =>
    have hstep : level z ≤ level x + 1 := by
      rcases hlev hxz with ⟨heq, hlow⟩ | hup | hdown <;> omega
    simp only [Walk.length_cons]
    omega

end CapProfile

/-- Every induced subgraph of a cap on at most `r` vertices transfers to at most
as many original vertices, simultaneously for all cut bounds. Components that
contain an apex are discarded; they admit the proper level-parity coloring. -/
theorem cap_small_transfer [Finite V] (G : SimpleGraph V) (level : V → ℕ) {r : ℕ}
    (hlev : Levelled G level) (hr : 2 ≤ r) (S : Finset (CapVertex G level r))
    (hS : S.card ≤ r) :
    ∃ T : Finset V, T.card ≤ S.card ∧ ∀ k : ℕ,
      Cuts (G.induce (↑T : Set V)) k →
        Cuts ((cap G level r).induce (↑S : Set (CapVertex G level r))) k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let X : Type u := (↑S : Set (CapVertex G level r))
  have card_X : Fintype.card X = S.card := Fintype.card_coe S
  let H : SimpleGraph X := (cap G level r).induce (↑S : Set (CapVertex G level r))
  let l : X → ℕ := fun x => capLevel G level r x.val
  have hlevH : Levelled H l := fun _ _ h => CapProfile.cap_levelled G level r hlev h
  -- `removed` is constant along edges and holds at every apex in `S`.
  let removed : X → Prop := fun x =>
    ∃ (C : (annulus G level r).ConnectedComponent)
      (hC : (Sum.inr C : CapVertex G level r) ∈ S),
        H.Reachable x ⟨Sum.inr C, hC⟩
  have removed_adj {x y : X} (hxy : H.Adj x y) : removed x ↔ removed y := by
    constructor
    · rintro ⟨C, hC, hx⟩
      exact ⟨C, hC, hxy.symm.reachable.trans hx⟩
    · rintro ⟨C, hC, hy⟩
      exact ⟨C, hC, hxy.reachable.trans hy⟩
  have removed_high (x : X) (hx : removed x) : 1 < l x := by
    rcases x with ⟨x, hs⟩
    cases x with
    | inl v =>
      obtain ⟨C, hC, hreach⟩ := hx
      refine hreach.elim_path fun p => ?_
      have hlength : p.val.length < S.card := by
        simpa only [card_X] using p.property.length_lt
      have hbound := CapProfile.walk_level_le H l hlevH p.val
      change r + 1 ≤ level v.val + p.val.length at hbound
      change 1 < level v.val
      omega
    | inr C =>
      change 1 < r + 1
      exact Nat.lt_succ_of_le ((by decide : 1 ≤ 2).trans hr)
  have removed_parity {x y : X} (hxy : H.Adj x y) (hx : removed x) :
      CapCuts.parity (l x) ≠ CapCuts.parity (l y) := by
    have hhigh := removed_high x hx
    have hne : l x % 2 ≠ l y % 2 := by
      rcases hlevH hxy with ⟨heq, hlow⟩ | hup | hdown <;> omega
    by_cases hx0 : l x % 2 = 0
    · have hy0 : l y % 2 ≠ 0 := by omega
      simp [CapCuts.parity, hx0, hy0]
    · have hy0 : l y % 2 = 0 := by omega
      simp [CapCuts.parity, hx0, hy0]
  -- Retain precisely the original vertices in components with no apex.
  let T : Finset V := Finset.univ.filter fun v =>
    ∃ (hv : level v ≤ r)
      (hs : (Sum.inl ⟨v, hv⟩ : CapVertex G level r) ∈ S),
        ¬removed ⟨Sum.inl ⟨v, hv⟩, hs⟩
  have mem_T (v : V) : v ∈ T ↔
      ∃ (hv : level v ≤ r)
        (hs : (Sum.inl ⟨v, hv⟩ : CapVertex G level r) ∈ S),
          ¬removed ⟨Sum.inl ⟨v, hv⟩, hs⟩ := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  let f : (↑T : Set V) → X := fun v =>
    ⟨Sum.inl ⟨v.val, ((mem_T v.val).mp v.property).choose⟩,
      ((mem_T v.val).mp v.property).choose_spec.choose⟩
  have f_injective : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact congrArg (fun z : {v // level v ≤ r} => z.val) (Sum.inl.inj h')
  have f_retained (v : (↑T : Set V)) : ¬removed (f v) :=
    ((mem_T v.val).mp v.property).choose_spec.choose_spec
  have retained_image (x : X) (hx : ¬removed x) :
      ∃ v : (↑T : Set V), f v = x := by
    rcases x with ⟨x, hs⟩
    cases x with
    | inl v =>
      have hvT : v.val ∈ T := (mem_T v.val).mpr ⟨v.property, hs, hx⟩
      exact ⟨⟨v.val, hvT⟩, rfl⟩
    | inr C => exact (hx ⟨C, hs, Reachable.rfl⟩).elim
  have hcard : T.card ≤ S.card := by
    have card_T : Fintype.card (↑T : Set V) = T.card := Fintype.card_coe T
    rw [← card_T, ← card_X]
    exact Fintype.card_le_of_injective f f_injective
  refine ⟨T, hcard, ?_⟩
  intro k hcut
  obtain ⟨c, hc⟩ := hcut
  let d : X → Bool := fun x =>
    if hx : removed x then CapCuts.parity (l x)
    else c (retained_image x hx).choose
  have d_removed (x : X) (hx : removed x) : d x = CapCuts.parity (l x) := by
    simp only [d, dif_pos hx]
  have d_retained (v : (↑T : Set V)) : d (f v) = c v := by
    simp only [d, dif_neg (f_retained v)]
    exact congrArg c (f_injective (retained_image (f v) (f_retained v)).choose_spec)
  have hsub : badEdges H d ⊆
      (badEdges (G.induce (↑T : Set V)) c).image (Sym2.map f) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hxy, hd⟩ := (mem_badEdges H d x y).mp he
      have hx : ¬removed x := by
        intro hx
        have hy := (removed_adj hxy).mp hx
        rw [d_removed x hx, d_removed y hy] at hd
        exact removed_parity hxy hx hd
      have hy : ¬removed y := fun hy => hx ((removed_adj hxy).mpr hy)
      obtain ⟨v, rfl⟩ := retained_image x hx
      obtain ⟨w, rfl⟩ := retained_image y hy
      refine Finset.mem_image.mpr ⟨s(v, w), ?_, rfl⟩
      apply (mem_badEdges (G.induce (↑T : Set V)) c v w).mpr
      exact ⟨hxy, by simpa only [d_retained] using hd⟩
  exact ⟨d, ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hc⟩

end Erdos74Finite
