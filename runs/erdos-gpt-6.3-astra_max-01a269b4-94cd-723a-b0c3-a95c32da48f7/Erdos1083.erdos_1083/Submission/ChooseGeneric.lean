import Submission.Generic
/-! # Choosing generic edges and their base field -/

noncomputable section
namespace Erdos1083
open Filter

variable {E : Type} {U : Ultrafilter ℕ} {s : ℕ → Finset E} {V : Ultrafilter (ℕ × E)}

private theorem mass_of_subset {A B : Set (ℕ × E)} (h : Mass U s A) (hAB : A ⊆ B) :
    Mass U s B := by
  classical
  obtain ⟨c, hc, ha⟩ := h
  refine ⟨c, hc, ha.mono fun n hn => hn.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨hes, hea⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hes, hAB hea⟩

/-- The union of two sets of negligible relative size is still negligible. -/
private theorem mass_union_or {A B C : Set (ℕ × E)} (h : Mass U s C) (hsub : C ⊆ A ∪ B) :
    Mass U s A ∨ Mass U s B := by
  classical
  obtain ⟨c, hc, hab⟩ := h
  have hsplit : ∀ᶠ n in (U : Filter ℕ),
      c / 2 * (s n).card ≤ ((s n).filter fun e => (n,e) ∈ A).card ∨
      c / 2 * (s n).card ≤ ((s n).filter fun e => (n,e) ∈ B).card := by
    refine hab.mono fun n hn => ?_
    have hsize : ((s n).filter fun e => (n,e) ∈ C).card ≤
        ((s n).filter fun e => (n,e) ∈ A).card + ((s n).filter fun e => (n,e) ∈ B).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro e he
      obtain ⟨hes, hec⟩ := Finset.mem_filter.mp he
      rcases hsub hec with hea | heb
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hes, hea⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hes, heb⟩))
    have hsum := hn.trans (Nat.cast_le (α := ℝ) |>.mpr hsize)
    rw [Nat.cast_add] at hsum
    by_contra! hlt
    linarith only [hsum, hlt.1, hlt.2]
  rcases Ultrafilter.eventually_or.mp hsplit with ha | hb
  · exact .inl ⟨c / 2, half_pos hc, ha⟩
  · exact .inr ⟨c / 2, half_pos hc, hb⟩

private theorem mass_meets {A : Set (ℕ × E)} (h : Mass U s A)
    (hs : ∀ᶠ n in (U : Filter ℕ), (s n).Nonempty) :
    ∀ᶠ n in (U : Filter ℕ), ∃ e ∈ s n, (n,e) ∈ A := by
  classical
  obtain ⟨c, hc, ha⟩ := h
  filter_upwards [ha, hs] with n hn hsn
  have hpos : (0 : ℝ) < (s n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hsn)
  have hnonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hc hpos).trans_le hn))
  obtain ⟨e, he⟩ := hnonempty
  exact ⟨e, Finset.mem_filter.mp he⟩

/-- Extend the filter of sets covering all but a negligible part of `S`. -/
theorem Mass.exists_wide {S : Set (ℕ × E)} (h : Mass U s S)
    (hs : ∀ᶠ n in (U : Filter ℕ), (s n).Nonempty) :
    ∃ V, Wide U s V ∧ S ∈ (V : Filter (ℕ × E)) := by
  have cover {T : Set (ℕ × E)}
      (ht : ∀ᶠ n in (U : Filter ℕ), ∀ e ∈ s n, (n,e) ∈ S → (n,e) ∈ T) :
      ¬ Mass U s (S \ T) := by
    intro hm
    obtain ⟨n, htn, e, hes, heS, heT⟩ := (ht.and (mass_meets hm hs)).exists
    exact heT (htn e hes heS)
  let F : Filter (ℕ × E) := {
    sets := {T | ¬ Mass U s (S \ T)}
    univ_sets := cover (Eventually.of_forall fun _ _ _ _ => Set.mem_univ _)
    sets_of_superset := fun ht htr hm => ht (mass_of_subset hm (Set.sdiff_subset_sdiff le_rfl htr))
    inter_sets := by
      intro T R ht hr hm
      rw [Set.sdiff_inter] at hm
      exact (mass_union_or hm le_rfl).elim ht hr }
  have : F.NeBot := by
    rw [neBot_iff, ne_eq, ← empty_mem_iff_bot]
    change ¬ ¬ Mass U s (S \ ∅)
    simpa using h
  obtain ⟨V, hV⟩ := Ultrafilter.exists_le F
  refine ⟨V, ⟨Ultrafilter.eq_of_le ?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    change Prod.fst ⁻¹' A ∈ (V : Filter (ℕ × E))
    exact hV (cover (T := Prod.fst ⁻¹' A) (mem_of_superset hA fun _ hn _ _ _ => hn))
  · exact hV (cover (T := {i | i.2 ∈ s i.1}) (Eventually.of_forall fun _ _ he _ => he))
  · intro T ht
    by_contra hn
    have hcompl : Tᶜ ∈ F := by
      change ¬ Mass U s (S \ Tᶜ)
      rw [Set.sdiff_compl]
      exact fun hm => hn (mass_of_subset hm Set.inter_subset_right)
    exact Ultrafilter.compl_notMem_iff.mpr ht (hV hcompl)
  · exact hV (cover (T := S) (Eventually.of_forall fun _ _ _ he => he))

/-- A wide ultrafilter lifts eventual facts about the first coordinate. -/
theorem Wide.eventually (h : Wide U s V) {p : ℕ → Prop}
    (hp : ∀ᶠ n in (U : Filter ℕ), p n) : ∀ᶠ i in (V : Filter (ℕ × E)), p i.1 := by
  rw [← h.proj, Ultrafilter.coe_map, eventually_map] at hp
  exact hp

/-- Choose a wide ultrafilter of least possible rank. -/
theorem exists_generic (U : Ultrafilter ℕ) (s : ℕ → Finset E)
    (hs : ∀ᶠ n in (U : Filter ℕ), (s n).Nonempty) {J : Type} [Fintype J]
    (f : ℕ × E → J → ℝ) : ∃ V, GenericEdge U s f V := by
  classical
  have h : Mass U s Set.univ := ⟨1, zero_lt_one, Eventually.of_forall fun n => by simp⟩
  obtain ⟨V, hV, _⟩ := h.exists_wide hs
  have hex : ∃ d : ℕ, ∃ W, Wide U s W ∧ dg W f = d := ⟨_, V, hV, rfl⟩
  obtain ⟨W, hW, hd⟩ := Nat.find_spec hex
  refine ⟨W, hW, fun W' hW' => ?_⟩
  rw [hd]
  exact Nat.find_min' hex ⟨W', hW', rfl⟩

open Polynomial

/-- Pull a sequence back along the projection to the first coordinate. -/
private def pullSeq (E : Type) : (ℕ → ℝ) →+* (ℕ × E → ℝ) :=
  RingHom.pi fun i => Pi.evalRingHom (fun _ : ℕ => ℝ) i.1

private def baseSeq (V : Ultrafilter (ℕ × E)) : (ℕ → ℝ) →+* base V :=
  ((Germ.coeRingHom (V : Filter (ℕ × E))).comp (pullSeq E)).codRestrict
    (base V) fun x => ⟨x, rfl⟩

private theorem baseSeq_surjective (V : Ultrafilter (ℕ × E)) :
    Function.Surjective (baseSeq V) := by
  rintro ⟨z, u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

/-- Polynomial equations over `base V` are evaluated pointwise on representatives. -/
private theorem eval_baseSeq_eq_zero_iff (V : Ultrafilter (ℕ × E))
    (p : Polynomial (ℕ → ℝ)) (x : ℕ × E → ℝ) :
    aeval (star V x) (p.map (baseSeq V)) = 0 ↔
      ∀ᶠ i in (V : Filter (ℕ × E)), p.eval₂ (Pi.evalRingHom (fun _ : ℕ => ℝ) i.1) (x i) = 0 := by
  let ρ : (ℕ × E → ℝ) →+* Star V := Germ.coeRingHom (V : Filter (ℕ × E))
  rw [aeval_def, eval₂_map]
  change p.eval₂ (ρ.comp (pullSeq E)) (ρ x) = 0 ↔ _
  rw [← hom_eval₂]
  have heval : p.eval₂ (pullSeq E) x =
      fun i => p.eval₂ (Pi.evalRingHom (fun _ : ℕ => ℝ) i.1) (x i) := by
    funext i
    exact p.hom_eval₂ (pullSeq E) (Pi.evalRingHom (fun _ : ℕ × E => ℝ) i) x
  rw [heval]
  exact Germ.coe_eq

/-- If an equation has a root in the ultrapower, choose one real root for each
first coordinate where possible. This gives a root already in the base. -/
private theorem base_has_root {p : Polynomial (base V)} {z : Star V} (hz : aeval z p = 0) :
    ∃ y, p.IsRoot y := by
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (baseSeq V) (baseSeq_surjective V) p
  obtain ⟨x, rfl⟩ : ∃ x, star V x = z := Germ.inductionOn z fun x => ⟨x, rfl⟩
  have hev := (eval_baseSeq_eq_zero_iff V q x).mp hz
  let P (n : ℕ) (a : ℝ) := q.eval₂ (Pi.evalRingHom (fun _ : ℕ => ℝ) n) a = 0
  let r (n : ℕ) := Classical.epsilon (P n)
  refine ⟨baseSeq V r, isRoot_of_eval₂_map_eq_zero (algebraMap (base V) (Star V)).injective ?_⟩
  apply (eval_baseSeq_eq_zero_iff V q (fun i => r i.1)).mpr
  exact hev.mono fun i hi => Classical.epsilon_spec (p := P i.1) ⟨x i, hi⟩

/-- The first-coordinate base is relatively algebraically closed in the ultrapower. -/
theorem base_acl (V : Ultrafilter (ℕ × E)) : acl (base V) = base V := by
  apply le_antisymm
  · intro z hz
    have hint : IsIntegral (base V) z := mem_algebraicClosure_iff'.mp hz
    obtain ⟨y, hy⟩ := base_has_root (minpoly.aeval (base V) z)
    have hdeg := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hy
    obtain ⟨w, rfl⟩ := minpoly.degree_eq_one_iff.mp hdeg
    exact w.property
  · intro z hz
    exact (algebraicClosure (base V) (Star V)).algebraMap_mem ⟨z, hz⟩

/-- The constant real sequences embed in the base. -/
theorem base_uncountable (V : Ultrafilter (ℕ × E)) : Uncountable (base V) := by
  let f : ℝ → base V := fun x => ⟨star V (fun _ => x), fun _ => x, rfl⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Germ.const_inj.mp (congrArg Subtype.val h)
  exact hf.uncountable

end Erdos1083
