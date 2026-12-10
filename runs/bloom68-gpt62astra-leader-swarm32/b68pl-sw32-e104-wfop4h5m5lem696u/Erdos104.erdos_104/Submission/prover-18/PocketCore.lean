import Submission.RobustHeight

/-! # Selection of a pocket-critical induced core -/

namespace Erdos104.HeightFrame
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def induced (T : Finset (Finset V)) (U : Finset V) : Finset (Finset U) := by
  classical exact univ.filter fun t ↦ t.map (Function.Embedding.subtype (· ∈ U)) ∈ T

@[simp] lemma mem_induced {T : Finset (Finset V)} {U : Finset V} {t : Finset U} :
    t∈induced T U ↔ t.map (Function.Embedding.subtype (·∈U))∈T := by classical simp [induced]

lemma induced_card (T : Finset (Finset V)) (U : Finset V) : (induced T U).card=(contained T U).card := by
  classical
  let f := Function.Embedding.subtype (·∈U)
  have hs : (induced T U).image (map f) = contained T U := by
    ext t
    constructor
    · rintro ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      refine mem_filter.mpr ⟨mem_induced.mp hs,?_⟩
      rintro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.2
    · intro ht; obtain ⟨ht,hu⟩ := mem_filter.mp ht
      refine mem_image.mpr ⟨t.subtype (·∈U),mem_induced.mpr ?_,subtype_map_of_mem hu⟩
      rwa [subtype_map_of_mem hu]
  rw [←hs,card_image_of_injective _ (map_injective f)]

lemma inside_induced_card (T : Finset (Finset V)) (U : Finset V) (S : Finset U) :
    (contained (induced T U) S).card ≤ (contained T (S.map (Function.Embedding.subtype (·∈U)))).card := by
  classical
  let f := Function.Embedding.subtype (·∈U)
  refine card_le_card_of_injOn (map f) ?_ (map_injective f).injOn
  intro t ht
  obtain ⟨ht,hs⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_induced.mp ht,map_subset_map.mpr hs⟩

lemma induced_linear (T : Finset (Finset V)) (U : Finset V) (hl : Linear T) : Linear (induced T U) := by
  classical
  let f := Function.Embedding.subtype (·∈U)
  intro t ht e he hte i hi j hj
  apply Subtype.ext
  apply hl (mem_induced.mp ht) (mem_induced.mp he) ((map_injective f).ne hte)
    ⟨mem_map.mpr ⟨i,hi.1,rfl⟩,mem_map.mpr ⟨i,hi.2,rfl⟩⟩ ⟨mem_map.mpr ⟨j,hj.1,rfl⟩,mem_map.mpr ⟨j,hj.2,rfl⟩⟩

private lemma pair_bound (T : Finset (Finset V)) (hl : Linear T) (hc : ∀t∈T,1<t.card) :
    T.card ≤ Fintype.card V ^ 2 := by
  classical
  have ex (t : T) : ∃i∈(t:Finset V),∃j∈(t:Finset V),i≠j := one_lt_card.mp (hc t t.2)
  choose i hi j hj hne using ex
  let f (t : T) := (i t,j t)
  have h : Function.Injective f := by
    intro t e he
    by_contra! hne'
    have hx := hl t.2 e.2 (Subtype.val_injective.ne hne')
    have a : i t=i e := congrArg Prod.fst he
    have b : j t=j e := congrArg Prod.snd he
    exact hne t (hx ⟨hi t,a ▸ hi e⟩ ⟨hj t,b ▸ hj e⟩)
  simpa [Fintype.card_prod,sq] using Fintype.card_le_of_injective f h

/-- In a dense linear triple system there exists a pocket-critical induced subsystem of
linear size and at least the same quadratic density. Its choice depends on triples only. -/
theorem exists_core (T : Finset (Finset V)) (d : ℕ) (hn : 0 < Fintype.card V)
    (hl : Linear T) (h3 : ∀t∈T,t.card=3) (hden : Fintype.card V ^ 2 ≤ d*T.card) :
    ∃ U : Finset V, Fintype.card V ≤ d^2*U.card ∧ U.card^2 ≤ d*(induced T U).card ∧
      Linear (induced T U) ∧ (∀ t∈induced T U,t.card=3) ∧ Pocket (induced T U) := by
  classical
  let val (S : Finset V) := ((contained T S).card:ℝ)^2/(S.card:ℝ)^3
  have he : (univ : Finset (Finset V)).Nonempty := ⟨∅,mem_univ _⟩
  obtain ⟨U,_,hU⟩ := univ.exists_max_image val he
  have ht : contained T univ = T := by ext; simp [contained]
  have ht' : 0<T.card := by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at hden; nlinarith [Nat.pow_pos hn (n:=2)]
  have hp0 : 0<val univ := by dsimp [val]; rw [ht]; positivity
  have hp := hp0.trans_le (hU _ (mem_univ _))
  have hu : 0<U.card := by by_contra! h; simp [val,Nat.le_zero.mp h] at hp
  have hh (S : Finset V) : ((contained T S).card:ℝ)^2 * (U.card:ℝ)^3 ≤
      ((contained T U).card:ℝ)^2*(S.card:ℝ)^3 := by
    by_cases hs : S.Nonempty
    · apply (div_le_div_iff₀ (by positivity [card_pos.mpr hs]) (by positivity [hu])).mp
      exact hU _ (mem_univ _)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      have h0 : contained T ∅=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht; obtain ⟨ht,hs⟩ := mem_filter.mp ht
        have hh := h3 t ht
        rw [subset_empty.mp hs] at hh; simp at hh
      simp [h0]
  have hp' : Pocket (induced T U) := by
    intro S
    have h := hh (S.map (Function.Embedding.subtype (·∈U)))
    rw [card_map,←induced_card T U] at h
    simpa only [Fintype.card_coe] using (show ((contained (induced T U) S).card:ℝ)^2*(U.card:ℝ)^3 ≤ _ from
      le_trans (by gcongr; exact_mod_cast inside_induced_card T U S) h)
  have hc (t : Finset U) (ht : t∈induced T U) : t.card=3 := by
    simpa only [card_map] using h3 _ (mem_induced.mp ht)
  have hb : (induced T U).card ≤ U.card^2 := by
    simpa only [Fintype.card_coe] using pair_bound _ (induced_linear T U hl) (fun t ht ↦ by rw [hc t ht]; decide)
  have hg := hh univ
  rw [ht,←induced_card,card_univ] at hg
  have hg' : T.card^2 * U.card^3 ≤ (induced T U).card^2 * Fintype.card V ^ 3 := by exact_mod_cast hg
  have hgd := Nat.mul_le_mul_right (U.card^3) (Nat.pow_le_pow_left hden 2)
  have hnat : Fintype.card V * U.card^3 ≤ d^2 * (induced T U).card^2 := by
    apply Nat.le_of_mul_le_mul_right (c:= Fintype.card V^3) _ (Nat.pow_pos hn)
    calc
      _ = (Fintype.card V^2)^2*U.card^3 := by ring
      _ ≤ (d*T.card)^2*U.card^3 := hgd
      _ = d^2*(T.card^2*U.card^3) := by ring
      _ ≤ d^2*((induced T U).card^2*Fintype.card V^3) := Nat.mul_le_mul_left _ hg'
      _ = _ := by ring
  refine ⟨U,?_,?_,induced_linear T U hl,hc,hp'⟩
  · apply Nat.le_of_mul_le_mul_right (c:=U.card^3) _ (Nat.pow_pos hu)
    calc
      _ ≤ d^2*((U.card^2)^2) := hnat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
      _ = _ := by ring
  · apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc
      (U.card^2)^2 = U.card * U.card^3 := by ring
      _ ≤ Fintype.card V * U.card^3 := Nat.mul_le_mul_right _ (card_le_univ U)
      _ ≤ _ := hnat
      _ = _ := by ring

end Erdos104.HeightFrame
