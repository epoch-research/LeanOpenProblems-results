import Submission.CCGrowth

/-! Finite counting over **all** functions to `Fin 3`. No independence of the
various lists (or their blocks) is required. -/
namespace EG.CC
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I]

/-- Colorings in which `a` is missing from `S`. -/
private def miss (S : Finset V) (a : Fin 3) : Finset (V → Fin 3) :=
  Fintype.piFinset fun v => if v ∈ S then univ.erase a else univ

private theorem miss_count (S : Finset V) (a : Fin 3) :
    (miss S a).card = 2^S.card * 3^(Fintype.card V - S.card) := by
  classical
  rw [miss, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  rw [prod_ite, filter_mem_eq_inter, ← sdiff_eq_filter]
  simp [card_sdiff_of_subset (subset_univ _)]

/-- The union of the missing-color events cannot cover the space of colorings. -/
private theorem hit_blocks {d : ℕ} (B : I → Finset V) (hd : ∀ i, (B i).card = d)
    (hprob : Fintype.card I * 3 * 2^d < 3^d) :
    ∃ c : V → Fin 3, ∀ i a, ∃ v ∈ B i, c v = a := by
  classical
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨fun _ => 0, fun i => isEmptyElim i⟩
  | inr hi =>
    have hdV : d ≤ Fintype.card V := (hd hi.some) ▸ card_le_univ (B hi.some)
    let J := I × Fin 3
    let bad (j : J) := miss (B j.1) j.2
    let D := (univ : Finset J).biUnion bad
    have less : D.card < (univ : Finset (V → Fin 3)).card := calc
      _ ≤ ∑ j : J, (bad j).card := card_biUnion_le
      _ = (Fintype.card I * 3 * 2^d) * 3^(Fintype.card V-d) := by
        simp [J,bad,miss_count,hd,Nat.mul_assoc]
      _ < 3^d * 3^(Fintype.card V-d) := Nat.mul_lt_mul_of_pos_right hprob (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hdV]; simp
    obtain ⟨c,_,hg⟩ := exists_mem_notMem_of_card_lt_card less
    refine ⟨c,fun i a => ?_⟩
    by_contra! h
    apply hg (mem_biUnion.mpr ⟨(i,a),mem_univ _,?_⟩)
    apply Fintype.mem_piFinset.mpr
    intro v
    by_cases hv : v ∈ B i <;> simp [hv, h v]

/-- Carve `m` disjoint blocks of `d` points out of each of the lists. One hit
of color `a` per block gives `m` *distinct* choices of that color. -/
theorem label_lists {m d : ℕ} (R : I → Finset V) (hsize : ∀ i, m*d ≤ (R i).card)
    (hprob : Fintype.card I * m * 3 * 2^d < 3^d) :
    ∃ c : V → Fin 3, ∀ i a, m ≤ ((R i).filter (fun v => c v = a)).card := by
  classical
  have em (i : I) : Nonempty ((Fin m × Fin d) ↪ ↥(R i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize i)
  let f (i : I) := (em i).some
  let block (j : I × Fin m) : Fin d ↪ V :=
    ⟨fun l => (f j.1 (j.2,l)).val, fun a b h => congr_arg Prod.snd ((f j.1).injective (Subtype.ext h))⟩
  let B (j : I × Fin m) := univ.map (block j)
  obtain ⟨c,hc⟩ := hit_blocks (d := d) B (fun j => by simp [B]) (by simpa using hprob)
  refine ⟨c,fun i a => ?_⟩
  have each (k : Fin m) : ∃ l : Fin d, c (f i (k,l)).val = a := by
    obtain ⟨v,hv,hva⟩ := hc (i,k) a
    obtain ⟨l,_,rfl⟩ := mem_map.mp hv
    exact ⟨l,hva⟩
  choose l hl using each
  let e : Fin m ↪ ↥((R i).filter (fun v => c v = a)) :=
    ⟨fun k => ⟨(f i (k,l k)).val, mem_filter.mpr ⟨(f i (k,l k)).property,hl k⟩⟩,
     fun k k' h => by
       have he : f i (k,l k) = f i (k',l k') := Subtype.ext (congr_arg (fun u : ↥((R i).filter (fun v => c v = a)) => u.val) h)
       exact congr_arg Prod.fst ((f i).injective he)⟩
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding e

/-- The two types of lists needed by the search: start at any neighbor, then
use only predecessors of the chosen root. -/
structure Rich (G : SimpleGraph V) {t : ℝ} {L : ℕ} (R : Layers G t L) (c : V → Fin 3) (m : ℕ) : Prop where
  start : ∀ v a, m ≤ ((G.neighborFinset v).filter (fun z => c z = a)).card
  pred : ∀ r v a, m ≤ ((R.pred r v).filter (fun z => c z = a)).card

theorem color_layers {G : SimpleGraph V} {t : ℝ} {L m d : ℕ} (R : Layers G t L)
    (hs : ∀ v, t ≤ ((G.neighborFinset v).card : ℝ)) (ht : (m*d : ℕ) ≤ t)
    (hprob : (Fintype.card V + Fintype.card V * Fintype.card V) * m * 3 * 2^d < 3^d) :
    ∃ c, Rich G R c m := by
  let lists : V ⊕ (V × V) → Finset V := Sum.elim (fun v => G.neighborFinset v) (fun p => R.pred p.1 p.2)
  obtain ⟨c,hc⟩ := label_lists lists (m := m) (d := d) (fun i => by
    cases i with
    | inl v => exact_mod_cast ht.trans (hs v)
    | inr p => exact_mod_cast ht.trans (R.large p.1 p.2)) (by simpa using hprob)
  exact ⟨c,⟨fun v => hc (.inl v),fun r v => hc (.inr (r,v))⟩⟩

end
end EG.CC
