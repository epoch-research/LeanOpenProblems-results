import Submission.Gap
import Submission.Exponential

/-!
# A protected-anchor bound for local rewiring

This file is independent of `Submission.Spec`.  It proves the sharp binomial
form of the off-diagonal Ramsey bound and then uses it to bound the size of
any prospective new layer when two partially retained opposite-colour anchor
cliques are present.  Nothing here asserts the open multiplicative Ramsey
ratio bound.
-/

open Combinatorics

namespace Erdos812Rewire

/-- Erdős–Szekeres with the sharp `1`-vertex boundary cases. -/
theorem shifted_ramsey_property (s t : ℕ) :
    Diagonal.HasRamseyProperty (Nat.choose (s + t) s) (s + 1) (t + 1) := by
  induction s generalizing t with
  | zero =>
    rw [Nat.zero_add, Nat.choose_zero_right]
    exact Diagonal.hasRamseyProperty_one_left (t + 1)
  | succ s ih =>
    induction t with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_self]
      exact Diagonal.hasRamseyProperty_one_right (s + 2)
    | succ t iht =>
      have h1 : Diagonal.HasRamseyProperty (Nat.choose (s + (t + 1)) s)
          (s + 1) ((t + 1) + 1) := ih (t + 1)
      have h2 : Diagonal.HasRamseyProperty (Nat.choose ((s + 1) + t) (s + 1))
          ((s + 1) + 1) (t + 1) := iht
      have hp : 1 ≤ Nat.choose (s + (t + 1)) s := by
        exact Nat.choose_pos (by omega)
      have hstep : Diagonal.HasRamseyProperty
          (Nat.choose (s + (t + 1)) s + Nat.choose ((s + 1) + t) (s + 1))
          ((s + 1) + 1) ((t + 1) + 1) :=
        Diagonal.HasRamseyProperty.step h1 h2 hp
      have hc : Nat.choose ((s + 1) + (t + 1)) (s + 1) =
          Nat.choose (s + (t + 1)) s + Nat.choose ((s + 1) + t) (s + 1) := by
        have hindex : (s + 1) + (t + 1) = (s + (t + 1)) + 1 := by omega
        rw [hindex, Nat.choose_succ_succ]
        have hid : s + (t + 1) = (s + 1) + t := by omega
        rw [hid]
      rw [hc]
      exact @hstep

/-- A vertex sees an `(n-1)`-clique in the same colour as its incident edges. -/
def Witness {m : ℕ} (F : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (n : ℕ) (y : Fin m) : Prop :=
  ∃ C : Finset (Fin m), C ⊆ V ∧ C.card + 1 = n ∧ F.IsClique C ∧
    ∀ x ∈ C, F.Adj y x

/-- A class of new vertices carrying a given-colour witness must be small if
an opposite-colour anchor clique survives.  The new-layer edges are arbitrary. -/
theorem protected_anchor_bound {m n a : ℕ} (F : SimpleGraph (Fin m))
    (V A S : Finset (Fin m))
    (hA : Fᶜ.IsClique A) (hcard : A.card + a = n)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hAS : Disjoint A S)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1))
    (hW : ∀ y ∈ S, Witness F V n y) :
    S.card < Nat.choose (n + a) a := by
  classical
  have hblue : ∀ y ∈ S, ∀ x ∈ A, Fᶜ.Adj y x := by
    intro y hy x hx
    have hne : y ≠ x := by
      intro h
      subst y
      exact (Finset.disjoint_left.mp hAS) hx hy
    by_contra hnot
    have hred : F.Adj y x := by
      by_contra h
      apply hnot
      simp [SimpleGraph.compl_adj, hne, h]
    obtain ⟨C, hCV, hCcard, hC, hyC⟩ := hW y hy
    have hyn : y ∉ C := by
      intro hyin
      exact F.irrefl (hyC y hyin)
    have hxn : x ∉ C := by
      intro hxin
      exact F.irrefl (hAV x hx x (hCV hxin))
    have hxn' : x ∉ insert y C := by simp [hne.symm, hxn]
    have hC' : F.IsClique (↑(insert y C) : Set (Fin m)) := by
      rw [Finset.coe_insert]
      exact hC.insert (fun z hz _ => hyC z hz)
    have hC'' : F.IsClique (↑(insert x (insert y C)) : Set (Fin m)) := by
      rw [Finset.coe_insert]
      apply hC'.insert
      intro z hz _
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hred.symm
      · exact hAV x hx z (hCV hz)
    have hsize : (insert x (insert y C)).card = n + 1 := by
      rw [Finset.card_insert_of_notMem hxn', Finset.card_insert_of_notMem hyn]
      omega
    exact hfree _ ⟨hC'', hsize⟩
  by_contra hsmall
  have hS : Nat.choose (a + n) a ≤ S.card := by
    simpa only [Nat.add_comm] using (Nat.le_of_not_gt hsmall)
  rcases shifted_ramsey_property a n (Erdos812Gap.graphColor F) S hS with
    ⟨T, hTS, hTcard, hTmono⟩ | ⟨T, hTS, hTcard, hTmono⟩
  · have hT : Fᶜ.IsClique T := by
      have h := (Erdos812Gap.mono_false_iff_clique_compl
        (Erdos812Gap.graphColor F) T).mp hTmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using h
    have hAT : Disjoint A T := hAS.mono_right hTS
    have hU : Fᶜ.IsClique (↑(A ∪ T) : Set (Fin m)) := by
      intro x hx z hz hne
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact hA hx hz hne
        · exact (hblue z (hTS hz) x hx).symm
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact hblue x (hTS hx) z hz
        · exact hT hx hz hne
    have hUcard : (A ∪ T).card = n + 1 := by
      rw [Finset.card_union_of_disjoint hAT, hTcard]
      omega
    exact hfreec _ ⟨hU, hUcard⟩
  · have hT : F.IsClique T := by
      have h := (Erdos812Gap.mono_true_iff_clique
        (Erdos812Gap.graphColor F) T).mp hTmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using h
    exact hfree _ ⟨hT, hTcard⟩

/-- Quantitative obstruction after arbitrary rewiring away from the protected
anchors.  Each new vertex needs a matching witness in the old core; no
restriction is imposed on the edges within the new layer. -/
theorem two_anchor_bound {m n a b : ℕ} (F : SimpleGraph (Fin m))
    (V A B Y : Finset (Fin m))
    (hA : Fᶜ.IsClique A) (hB : F.IsClique B)
    (hcardA : A.card + a = n) (hcardB : B.card + b = n)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hBV : ∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v)
    (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1))
    (hwit : ∀ y ∈ Y, Witness F V n y ∨ Witness Fᶜ V n y) :
    Y.card + 2 ≤ Nat.choose (n + a) a + Nat.choose (n + b) b := by
  classical
  let P : Fin m → Prop := fun y => Witness F V n y
  let S := Y.filter P
  let T := Y.filter (fun y => ¬ P y)
  have hsplit : S.card + T.card = Y.card :=
    Finset.card_filter_add_card_filter_not P
  have hSsub : S ⊆ Y := Finset.filter_subset _ _
  have hTsub : T ⊆ Y := Finset.filter_subset _ _
  have hS : S.card < Nat.choose (n + a) a := by
    apply protected_anchor_bound F V A S hA hcardA hAV (hAY.mono_right hSsub) hfree hfreec
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  have hB' : (Fᶜ)ᶜ.IsClique B := by simpa using hB
  have hfree' : (Fᶜ)ᶜ.CliqueFree (n + 1) := by simpa using hfree
  have hT : T.card < Nat.choose (n + b) b := by
    apply protected_anchor_bound Fᶜ V B T hB' hcardB hBV (hBY.mono_right hTsub)
      hfreec hfree'
    intro y hy
    have hyY : y ∈ Y := hTsub hy
    have hn : ¬ Witness F V n y := (Finset.mem_filter.mp hy).2
    exact (hwit y hyY).resolve_left hn
  omega

/-- Transport a clique from a graph comapped by an injective vertex map. -/
private lemma map_comap_clique {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : SimpleGraph β) (f : α ↪ β) (T : Finset α)
    (h : (F.comap f).IsClique T) : F.IsClique (T.map f) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  have huv : u ≠ v := by
    intro heq
    subst v
    exact hxy rfl
  exact h hu hv huv

/-- The diagonal Ramsey property applies to any labelled vertex set of the
corresponding size, not only to a complete `Fin` vertex type. -/
theorem ramsey_subset {m n : ℕ} (F : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (hcard : S.card = Erdos812Gap.R n) :
    ∃ T : Finset (Fin m), T ⊆ S ∧ T.card = n ∧
      (F.IsClique T ∨ Fᶜ.IsClique T) := by
  classical
  let e : S ≃ Fin (Erdos812Gap.R n) := Finset.equivFinOfCardEq hcard
  let f : Fin (Erdos812Gap.R n) ↪ Fin m :=
    ⟨fun i => (e.symm i).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let K : SimpleGraph (Fin (Erdos812Gap.R n)) := F.comap f
  have hcompl : Kᶜ = Fᶜ.comap f := by
    ext u v
    simp only [K, SimpleGraph.compl_adj, SimpleGraph.comap_adj]
    rw [f.injective.ne_iff]
  obtain ⟨T, hTcard, b, hmono⟩ :=
    Erdos812Gap.good_at_ramsey n (Erdos812Gap.graphColor K)
  have hsub : T.map f ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (e.symm i).property
  refine ⟨T.map f, hsub, by simpa using hTcard, ?_⟩
  cases b with
  | false =>
    apply Or.inr
    have hc : Kᶜ.IsClique T := by
      have hx := (Erdos812Gap.mono_false_iff_clique_compl
        (Erdos812Gap.graphColor K) T).mp hmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using hx
    rw [hcompl] at hc
    exact map_comap_clique Fᶜ f T hc
  | true =>
    apply Or.inl
    have hc : K.IsClique T := by
      have hx := (Erdos812Gap.mono_true_iff_clique
        (Erdos812Gap.graphColor K) T).mp hmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using hx
    exact map_comap_clique F f T hc

/-- One surviving universal vertex rules out an `n`-clique of its colour in
an otherwise arbitrary old core. -/
theorem core_clique_free {m n : ℕ} (F : SimpleGraph (Fin m))
    (V A : Finset (Fin m)) (hA : A.Nonempty)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hfree : F.CliqueFree (n + 1)) :
    ∀ C : Finset (Fin m), C ⊆ V → C.card = n → ¬ F.IsClique C := by
  classical
  intro C hCV hCcard hC
  obtain ⟨x, hx⟩ := hA
  have hxn : x ∉ C := by
    intro hxin
    exact F.irrefl (hAV x hx x (hCV hxin))
  have hc : F.IsClique (↑(insert x C) : Set (Fin m)) := by
    rw [Finset.coe_insert]
    exact hC.insert (fun y hy _ => hAV x hx y (hCV hy))
  have hsz : (insert x C).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hxn, hCcard]
  exact hfree _ ⟨hc, hsz⟩

/-- If the old core has no `n`-clique in this colour, an `n`-clique in the
core plus one new vertex supplies a matching `(n-1)`-witness. -/
theorem witness_from_clique {m n : ℕ} (F : SimpleGraph (Fin m))
    (V T : Finset (Fin m)) (y : Fin m)
    (hfree : ∀ C : Finset (Fin m), C ⊆ V → C.card = n → ¬ F.IsClique C)
    (hTsub : T ⊆ insert y V) (hcard : T.card = n) (hcl : F.IsClique T) :
    Witness F V n y := by
  classical
  have hyT : y ∈ T := by
    by_contra h
    have hTV : T ⊆ V := by
      intro z hz
      rcases Finset.mem_insert.mp (hTsub hz) with hzy | hzV
      · subst z
        exact False.elim (h hz)
      · exact hzV
    exact hfree T hTV hcard hcl
  refine ⟨T.erase y, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' := Finset.mem_erase.mp hz
    rcases Finset.mem_insert.mp (hTsub hz'.2) with hzy | hzV
    · exact False.elim (hz'.1 hzy)
    · exact hzV
  · exact (Finset.card_erase_add_one hyT).trans hcard
  · exact hcl.subset (by exact_mod_cast Finset.erase_subset y T)
  · intro z hz
    have hz' := Finset.mem_erase.mp hz
    exact hcl hyT hz'.2 hz'.1.symm

/-- A critical-size core forced to be `n`-free by two surviving universal
anchors is vertex-saturated, even after arbitrary recolouring of its edges. -/
theorem critical_core_witness {m n : ℕ} (F : SimpleGraph (Fin m))
    (V A B : Finset (Fin m)) (y : Fin m)
    (hV : V.card + 1 = Erdos812Gap.R n) (hyV : y ∉ V)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hBV : ∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1)) :
    Witness F V n y ∨ Witness Fᶜ V n y := by
  classical
  have hr := core_clique_free F V A hA hAV hfree
  have hb := core_clique_free Fᶜ V B hB hBV hfreec
  have hs : (insert y V).card = Erdos812Gap.R n := by
    rw [Finset.card_insert_of_notMem hyV]
    omega
  obtain ⟨T, hTsub, hTcard, hT⟩ := ramsey_subset F (insert y V) hs
  rcases hT with hT | hT
  · exact Or.inl (witness_from_clique F V T y hr hTsub hTcard hT)
  · exact Or.inr (witness_from_clique Fᶜ V T y hb hTsub hTcard hT)

/-- **Protected-anchor rewiring theorem.**  The old core has critical order,
but its edges, the edges between the two protected anchor sets, and all
edges incident to `Y` may be arbitrary.  Keeping at least one anchor of each
colour forces a binomial bound on the number of remaining vertices. -/
theorem critical_anchor_rewire_bound {m n a b : ℕ} (F : SimpleGraph (Fin m))
    (V A B Y : Finset (Fin m))
    (hV : V.card + 1 = Erdos812Gap.R n)
    (hA : Fᶜ.IsClique A) (hB : F.IsClique B)
    (hcardA : A.card + a = n) (hcardB : B.card + b = n)
    (ha : a < n) (hb : b < n)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hBV : ∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v)
    (hVY : Disjoint V Y) (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1)) :
    Y.card + 2 ≤ Nat.choose (n + a) a + Nat.choose (n + b) b := by
  classical
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBn : B.Nonempty := Finset.card_pos.mp (by omega)
  apply two_anchor_bound F V A B Y hA hB hcardA hcardB hAV hBV hAY hBY hfree hfreec
  intro y hy
  have hyV : y ∉ V := fun hv => (Finset.disjoint_left.mp hVY) hv hy
  exact critical_core_witness F V A B y hV hyV hAn hBn hAV hBV hfree hfreec

/-- If only one blue anchor is unprotected and all red anchors are protected,
the total exceptional/new layer has at most `n` vertices. -/
theorem one_anchor_rewire_bound {m n : ℕ} (F : SimpleGraph (Fin m))
    (V A B Y : Finset (Fin m))
    (hn : 2 ≤ n) (hV : V.card + 1 = Erdos812Gap.R n)
    (hA : Fᶜ.IsClique A) (hB : F.IsClique B)
    (hcardA : A.card + 1 = n) (hcardB : B.card = n)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hBV : ∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v)
    (hVY : Disjoint V Y) (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1)) :
    Y.card ≤ n := by
  have h := critical_anchor_rewire_bound (a := 1) (b := 0) F V A B Y hV hA hB
    hcardA (by simpa using hcardB) (by omega) (by omega)
    hAV hBV hVY hAY hBY hfree hfreec
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.choose_one_right] at h
  omega

/-- With both full anchor cliques intact, even arbitrary recolouring inside
the critical core and between the anchor sets cannot accommodate one new vertex. -/
theorem intact_anchors_no_extra {m n : ℕ} (F : SimpleGraph (Fin m))
    (V A B Y : Finset (Fin m))
    (hn : 0 < n) (hV : V.card + 1 = Erdos812Gap.R n)
    (hA : Fᶜ.IsClique A) (hB : F.IsClique B)
    (hcardA : A.card = n) (hcardB : B.card = n)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hBV : ∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v)
    (hVY : Disjoint V Y) (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1)) : Y = ∅ := by
  have h := critical_anchor_rewire_bound (a := 0) (b := 0) F V A B Y hV hA hB
    (by simpa using hcardA) (by simpa using hcardB) hn hn hAV hBV hVY hAY hBY hfree hfreec
  have hz : Y.card = 0 := by
    simp only [Nat.add_zero, Nat.choose_zero_right] at h
    omega
  exact Finset.card_eq_zero.mp hz

open scoped BigOperators

/-- A binomial-tail estimate with rational constants, avoiding asymptotic
notation or numerical approximations. -/
private theorem choose_eleven_tenth (h : ℕ) : Nat.choose (11 * h) h ≤ 30 ^ h := by
  have hh : h ∈ Finset.range (11 * h + 1) := by
    simp only [Finset.mem_range]
    omega
  have hterm : Nat.choose (11 * h) h * 10 ^ (10 * h) ≤ 11 ^ (11 * h) := by
    have hle := Finset.single_le_sum
      (s := Finset.range (11 * h + 1))
      (f := fun i : ℕ => (1 : ℕ) ^ i * 10 ^ (11 * h - i) * Nat.choose (11 * h) i)
      (fun _ _ => Nat.zero_le _) hh
    calc
      Nat.choose (11 * h) h * 10 ^ (10 * h) =
          (1 : ℕ) ^ h * 10 ^ (11 * h - h) * Nat.choose (11 * h) h := by
            have he : 11 * h - h = 10 * h := by omega
            rw [he]
            simp only [one_pow, one_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ Finset.range (11 * h + 1),
          (1 : ℕ) ^ i * 10 ^ (11 * h - i) * Nat.choose (11 * h) i := hle
      _ = (1 + 10 : ℕ) ^ (11 * h) := (add_pow 1 10 (11 * h)).symm
      _ = 11 ^ (11 * h) := by norm_num
  have hb : (11 : ℕ) ^ 11 ≤ 30 * 10 ^ 10 := by norm_num
  have hpow : 11 ^ (11 * h) ≤ 30 ^ h * 10 ^ (10 * h) := by
    calc
      11 ^ (11 * h) = (11 ^ 11) ^ h := by rw [pow_mul]
      _ ≤ (30 * 10 ^ 10) ^ h := Nat.pow_le_pow_left hb h
      _ = 30 ^ h * 10 ^ (10 * h) := by rw [mul_pow, pow_mul]
  exact Nat.le_of_mul_le_mul_right (hterm.trans hpow) (by positivity)

/-- If at most `h` of the anchors are changed and `n ≤ 10h`, the
relevant binomial coefficient is at most `30^h`. -/
private theorem choose_tenth_bound (n a h : ℕ) (ha : a ≤ h) (hn : n ≤ 10 * h) :
    Nat.choose (n + a) a ≤ 30 ^ h := by
  calc
    Nat.choose (n + a) a = Nat.choose (n + a) n :=
      (Nat.choose_symm_add (a := n) (b := a)).symm
    _ ≤ Nat.choose (n + h) n := Nat.choose_le_choose n (by omega)
    _ = Nat.choose (n + h) h := Nat.choose_symm_add
    _ ≤ Nat.choose (11 * h) h := Nat.choose_le_choose h (by omega)
    _ ≤ 30 ^ h := choose_eleven_tenth h

/-- A fully explicit quantitative consequence: if at most a tenth of each
anchor set is altered, the entire exceptional/new layer has order at most
`2 * 30^ceil(n/10) - 2`, which is smaller than the standard Ramsey scale. -/
theorem critical_anchor_tenth_bound {m n a b : ℕ} (F : SimpleGraph (Fin m))
    (V A B Y : Finset (Fin m))
    (hn : 0 < n) (hV : V.card + 1 = Erdos812Gap.R n)
    (hA : Fᶜ.IsClique A) (hB : F.IsClique B)
    (hcardA : A.card + a = n) (hcardB : B.card + b = n)
    (ha : 10 * a ≤ n) (hb : 10 * b ≤ n)
    (hAV : ∀ x ∈ A, ∀ v ∈ V, F.Adj x v)
    (hBV : ∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v)
    (hVY : Disjoint V Y) (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1)) :
    Y.card + 2 ≤ 2 * 30 ^ ((n + 9) / 10) := by
  let h := (n + 9) / 10
  have hnh : n ≤ 10 * h := by dsimp [h]; omega
  have hah : a ≤ h := by dsimp [h]; omega
  have hbh : b ≤ h := by dsimp [h]; omega
  have ha' : a < n := by omega
  have hb' : b < n := by omega
  have hbound := critical_anchor_rewire_bound F V A B Y hV hA hB hcardA hcardB
    ha' hb' hAV hBV hVY hAY hBY hfree hfreec
  have h1 := choose_tenth_bound n a h hah hnh
  have h2 := choose_tenth_bound n b h hbh hnh
  dsimp [h] at h1 h2
  omega

/-- Two cliques joined completely in one colour form a larger clique. -/
private theorem joined_cliques {m : ℕ} (K : SimpleGraph (Fin m))
    (A T : Finset (Fin m)) (hA : K.IsClique A) (hT : K.IsClique T)
    (hcross : ∀ x ∈ A, ∀ y ∈ T, K.Adj x y) :
    K.IsClique (↑(A ∪ T) : Set (Fin m)) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact hA hx hy hxy
    · exact hcross x hx y hy
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact (hcross y hy x hx).symm
    · exact hT hx hy hxy

/-- Conflict bound for any number of inverse-neighbourhood clones, allowing
arbitrary edges between them.  The core itself does not enter the argument:
the two surviving anchor blocks force complementary forbidden cliques in
`Y`. -/
theorem two_block_conflict_bound {m n a b : ℕ} (F : SimpleGraph (Fin m))
    (A B Y : Finset (Fin m))
    (hA : Fᶜ.IsClique A) (hB : F.IsClique B)
    (hcardA : A.card + a = n) (hcardB : B.card + b = n)
    (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hAYcross : ∀ y ∈ Y, ∀ x ∈ A, Fᶜ.Adj y x)
    (hBYcross : ∀ y ∈ Y, ∀ x ∈ B, F.Adj y x)
    (hfree : F.CliqueFree (n + 2)) (hfreec : Fᶜ.CliqueFree (n + 2)) :
    Y.card < Nat.choose (a + b + 2) (a + 1) := by
  classical
  by_contra hbad
  have hsize : Nat.choose ((a + 1) + (b + 1)) (a + 1) ≤ Y.card := by
    have heq : (a + 1) + (b + 1) = a + b + 2 := by omega
    rw [heq]
    exact Nat.le_of_not_gt hbad
  rcases shifted_ramsey_property (a + 1) (b + 1) (Erdos812Gap.graphColor F) Y hsize with
    ⟨T, hTY, hTcard, hTmono⟩ | ⟨T, hTY, hTcard, hTmono⟩
  · have hT : Fᶜ.IsClique T := by
      have h := (Erdos812Gap.mono_false_iff_clique_compl
        (Erdos812Gap.graphColor F) T).mp hTmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using h
    have hAT : Disjoint A T := hAY.mono_right hTY
    have hU : Fᶜ.IsClique (↑(A ∪ T) : Set (Fin m)) := by
      apply joined_cliques Fᶜ A T hA hT
      intro x hx y hy
      exact (hAYcross y (hTY hy) x hx).symm
    have hUcard : (A ∪ T).card = n + 2 := by
      rw [Finset.card_union_of_disjoint hAT, hTcard]
      omega
    exact hfreec _ ⟨hU, hUcard⟩
  · have hT : F.IsClique T := by
      have h := (Erdos812Gap.mono_true_iff_clique
        (Erdos812Gap.graphColor F) T).mp hTmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using h
    have hBT : Disjoint B T := hBY.mono_right hTY
    have hU : F.IsClique (↑(B ∪ T) : Set (Fin m)) := by
      apply joined_cliques F B T hB hT
      intro x hx y hy
      exact (hBYcross y (hTY hy) x hx).symm
    have hUcard : (B ∪ T).card = n + 2 := by
      rw [Finset.card_union_of_disjoint hBT, hTcard]
      omega
    exact hfree _ ⟨hU, hUcard⟩


open Filter
open scoped Topology

/-- The explicit budget is exponentially small relative to the critical core. -/
theorem tenth_budget_ratio_le (n : ℕ) (hn : 3 ≤ n) :
    (2 * (30 : ℝ) ^ ((n + 9) / 10)) /
        ((Erdos812Gap.R n - 1 : ℕ) : ℝ) ≤
      60 * ((15 : ℝ) / 16) ^ (n / 10) := by
  let k := n / 10
  have hceil : (n + 9) / 10 ≤ k + 1 := by dsimp [k]; omega
  have hhalf : 5 * k ≤ n / 2 := by dsimp [k]; omega
  have h30 : (30 : ℝ) ^ ((n + 9) / 10) ≤ (30 : ℝ) ^ (k + 1) :=
    pow_le_pow_right₀ (by norm_num) hceil
  have h2 : (2 : ℝ) ^ (5 * k) ≤ (2 : ℝ) ^ (n / 2) :=
    pow_le_pow_right₀ (by norm_num) hhalf
  have hR := ExponentialRamsey.two_pow_half_lt_ramsey n hn
  have hRnat : 2 ^ (n / 2) ≤ Erdos812Gap.R n - 1 := by
    change 2 ^ (n / 2) < Combinatorics.hypergraphRamsey 2 n at hR
    change 2 ^ (n / 2) ≤ Combinatorics.hypergraphRamsey 2 n - 1
    omega
  have hRreal : (2 : ℝ) ^ (n / 2) ≤ ((Erdos812Gap.R n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hRnat
  have hcmp : (2 * (30 : ℝ) ^ ((n + 9) / 10)) /
        ((Erdos812Gap.R n - 1 : ℕ) : ℝ) ≤
      (2 * (30 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (5 * k) := by
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h30 (by norm_num))
      (by positivity) (h2.trans hRreal)
  calc
    (2 * (30 : ℝ) ^ ((n + 9) / 10)) / ((Erdos812Gap.R n - 1 : ℕ) : ℝ) ≤
        (2 * (30 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (5 * k) := hcmp
    _ = 60 * ((15 : ℝ) / 16) ^ k := by
      have hc : ((15 : ℝ) / 16) = 30 / 32 := by norm_num
      rw [hc, div_pow, pow_succ, pow_mul]
      norm_num only [show (2 : ℝ) ^ 5 = 32 by norm_num]
      ring
    _ = 60 * ((15 : ℝ) / 16) ^ (n / 10) := rfl

/-- In particular, changing a tenth of each anchor set cannot produce a fixed
positive fraction of a critical core, regardless of the rewiring of the core. -/
theorem tenth_budget_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => (2 * (30 : ℝ) ^ ((n + 9) / 10)) /
      ((Erdos812Gap.R n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hk : Tendsto (fun n : ℕ => n / 10) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨10 * b, ?_⟩
    intro n hn
    omega
  have hp : Tendsto (fun n : ℕ => ((15 : ℝ) / 16) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgeom : Tendsto (fun n : ℕ => 60 * ((15 : ℝ) / 16) ^ (n / 10)) atTop (𝓝 0) := by
    simpa using (hp.comp hk).const_mul 60
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact tenth_budget_ratio_le n hn
  · exact hgeom

/-- Uniformly over all core and anchor rewiring, a tenth of each protected
anchor set cannot be traded for a positive fraction of the critical core. -/
theorem eventually_no_linear_tenth_rewire (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (m a b : ℕ) (F : SimpleGraph (Fin m)) (V A B Y : Finset (Fin m)),
        V.card + 1 = Erdos812Gap.R n →
        Fᶜ.IsClique A → F.IsClique B →
        A.card + a = n → B.card + b = n →
        10 * a ≤ n → 10 * b ≤ n →
        (∀ x ∈ A, ∀ v ∈ V, F.Adj x v) →
        (∀ x ∈ B, ∀ v ∈ V, Fᶜ.Adj x v) →
        Disjoint V Y → Disjoint A Y → Disjoint B Y →
        F.CliqueFree (n + 1) → Fᶜ.CliqueFree (n + 1) →
        (Y.card : ℝ) < ε * ((Erdos812Gap.R n - 1 : ℕ) : ℝ) := by
  have hratio := tenth_budget_ratio_tendsto_zero.eventually_lt_const hε
  filter_upwards [hratio, eventually_ge_atTop 3] with n hratio hn
  intro m a b F V A B Y hV hA hB hcardA hcardB ha hb hAV hBV hVY hAY hBY hfree hfreec
  have hbound := critical_anchor_tenth_bound F V A B Y (by omega) hV hA hB
    hcardA hcardB ha hb hAV hBV hVY hAY hBY hfree hfreec
  have hnumNat : Y.card ≤ 2 * 30 ^ ((n + 9) / 10) := by omega
  have hnum : (Y.card : ℝ) ≤ 2 * (30 : ℝ) ^ ((n + 9) / 10) := by
    exact_mod_cast hnumNat
  have hRN : 0 < Erdos812Gap.R n - 1 := by
    have hnR := Erdos812Gap.ramsey_lower n
    omega
  have hR : (0 : ℝ) < ((Erdos812Gap.R n - 1 : ℕ) : ℝ) := by exact_mod_cast hRN
  exact hnum.trans_lt ((div_lt_iff₀ hR).mp hratio)

end Erdos812Rewire

#print axioms Erdos812Rewire.shifted_ramsey_property
#print axioms Erdos812Rewire.protected_anchor_bound
#print axioms Erdos812Rewire.two_anchor_bound
#print axioms Erdos812Rewire.critical_core_witness
#print axioms Erdos812Rewire.critical_anchor_rewire_bound
#print axioms Erdos812Rewire.one_anchor_rewire_bound
#print axioms Erdos812Rewire.intact_anchors_no_extra
#print axioms Erdos812Rewire.critical_anchor_tenth_bound
#print axioms Erdos812Rewire.two_block_conflict_bound
#print axioms Erdos812Rewire.tenth_budget_ratio_le
#print axioms Erdos812Rewire.tenth_budget_ratio_tendsto_zero
#print axioms Erdos812Rewire.eventually_no_linear_tenth_rewire
