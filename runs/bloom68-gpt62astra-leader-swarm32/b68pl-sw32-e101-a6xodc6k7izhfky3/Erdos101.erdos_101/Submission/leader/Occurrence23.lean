import Submission.FrequencyPrime23

/-! Reindex a four-row ordinal event by its lattice position and its four actual occurrences.
Only slots at occupied positions contribute. No choice of relative frame or stationary norm
is assumed in this deterministic transport. -/

namespace Erdos101.FrequencyPrime23
open Finset
open scoped Classical
noncomputable section

variable {Z E L : Type*}

/-- The four slots of the lattice site `z`. -/
def slot (z : Z) : Finset (Z × Fin 4) := univ.map ⟨fun s => (z,s),fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_slot {z : Z} {p : Z × Fin 4} : p ∈ slot z ↔ p.1=z := by
  simp only [slot, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨_,h⟩ => (congrArg Prod.fst h).symm, fun h => ⟨p.2,by simp [← h]⟩⟩

/-- An occurrence mask is the pullback of a label mask to all slots of all occupied sites.
A cold site's four formal slots are in no pullback mask. -/
def pullMask (A : E → Finset L) (site : E ↪ Z) (row : (e : E) → Fin 4 ≃ (A e))
    (M : Set L) : Set (Z×Fin 4) := {p | ∃ e : E, site e=p.1 ∧ (row e p.2).val ∈ M}

theorem label_filter (A : E → Finset L) (site : E ↪ Z) (row : (e : E) → Fin 4 ≃ (A e))
    (M : Set L) (e : E) :
    ((slot (site e)).filter (· ∈ pullMask A site row M)).card = ((A e).filter (· ∈ M)).card := by
  let φ (p : Z × Fin 4) := (row e p.2).val
  apply card_bij (fun p _ => φ p)
  · rintro p hp
    obtain ⟨hsite,f,hf,hM⟩ := mem_filter.mp hp
    have hfe : f=e := site.injective (hf.trans (mem_slot.mp hsite))
    subst f
    exact mem_filter.mpr ⟨(row e p.2).property,hM⟩
  · rintro p hp q hq h
    exact Prod.ext ((mem_slot.mp (mem_filter.mp hp).1).trans (mem_slot.mp (mem_filter.mp hq).1).symm)
      ((row e).injective (Subtype.ext h))
  · rintro l hl
    obtain ⟨hl,hlM⟩ := mem_filter.mp hl
    let s : Fin 4 := (row e).symm ⟨l,hl⟩
    have hs : (row e s).val=l := congrArg Subtype.val ((row e).apply_symm_apply ⟨l,hl⟩)
    refine ⟨(site e,s),mem_filter.mpr ⟨mem_slot.mpr rfl,e,rfl,?_⟩,hs⟩
    exact hs ▸ hlM

/-- The two observation windows use the same lattice membership test on genuine events;
`B` itself may contain cold sites. The identity holds even for unboundedly many occurrences
per label, since occurrences at different events are not identified. -/
theorem incs_slots (A : E → Finset L) (site : E ↪ Z) (row : (e : E) → Fin 4 ≃ (A e))
    (Q : Finset E) (B : Finset Z) (hq : ∀ e, e ∈ Q ↔ site e ∈ B) (M : Set L) :
    incs slot B (pullMask A site row M) = incs A Q M := by
  unfold incs
  let f (z : Z) := ((slot z).filter (· ∈ pullMask A site row M)).card
  have hsub : Q.map site ⊆ B := by rintro _ hz; obtain ⟨e,he,rfl⟩ := mem_map.mp hz; exact (hq _).mp he
  have hzero (z : Z) (hz : z∈B) (h : z ∉ Q.map site) : f z=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hsite, e, he, _⟩ := mem_filter.mp hp
    have he' : site e=z := he.trans (mem_slot.mp hsite)
    exact h (mem_map.mpr ⟨e,(hq _).mpr (he' ▸ hz),he'⟩)
  rw [show (∑ x∈B, f x) = ∑ x∈ Q.map site, f x from (sum_subset hsub hzero).symm, sum_map]
  exact sum_congr rfl fun e _ => label_filter A site row M e

/-- At an occupied site the pullback only tests that site's actual label. -/
@[simp] theorem mem_pull_at (A : E → Finset L) (site : E ↪ Z) (row : (e : E) → Fin 4 ≃ (A e))
    (M : Set L) (e : E) (s : Fin 4) :
    (site e,s) ∈ pullMask A site row M ↔ (row e s).val ∈ M := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain rfl := site.injective hf
    exact h
  · exact fun h => ⟨e,rfl,h⟩

/-- Mixed events are transferred exactly as well, at every scale and mask. -/
theorem mixed_slots (A : E → Finset L) (site : E ↪ Z) (row : (e : E) → Fin 4 ≃ (A e))
    (Q : Finset E) (B : Finset Z) (hq : ∀ e, e ∈ Q ↔ site e ∈ B) (M : Set L) :
    mixed slot B (pullMask A site row M) = (mixed A Q M).map site := by
  ext z
  simp only [mixed,mem_map,mem_filter,mem_slot]
  constructor
  · rintro ⟨hB,⟨a,s⟩,rfl,⟨b,t⟩,rfl,⟨e,he,hs⟩,ht⟩
    change site e = _ at he
    subst_vars
    have ht' : (row e t).val ∉ M := fun h => ht ((mem_pull_at A site row M e t).mpr h)
    exact ⟨e,⟨(hq e).mpr hB,_,(row e s).prop,_,(row e t).prop,hs,ht'⟩,rfl⟩
  · rintro ⟨e,⟨he,a,ha,b,hb,haM,hbM⟩,rfl⟩
    let s := (row e).symm ⟨a,ha⟩
    let t := (row e).symm ⟨b,hb⟩
    have hs : (row e s).val=a := congrArg Subtype.val ((row e).apply_symm_apply ⟨a,ha⟩)
    have ht : (row e t).val=b := congrArg Subtype.val ((row e).apply_symm_apply ⟨b,hb⟩)
    exact ⟨(hq e).mp he,⟨site e,s⟩,rfl,⟨site e,t⟩,rfl,
      (mem_pull_at A site row M e s).mpr (hs ▸ haM), mt (mem_pull_at A site row M e t).mp (ht ▸ hbM)⟩

/-- A complete uniform Gap is transported without changing its slack or its horizon.
Lattice-level masks can alternatively be presented by their literal membership criterion. -/
theorem gap_slots {ι : Type*} (A : E → Finset L) (site : E ↪ Z) (row : (e : E) → Fin 4 ≃ (A e))
    (Q : ℕ → Finset E) (B : ℕ → Finset Z) (hq : ∀ n e, e ∈ Q n ↔ site e ∈ B n)
    (area : ℕ → ℝ) (U : Set L) (M : ι → Set L) (U' : Set (Z×Fin 4)) (M' : ι → Set (Z×Fin 4))
    (hU : U'= pullMask A site row U) (hM : ∀ i, M' i = pullMask A site row (M i)) :
    Gap area (fun n => incs slot (B n) U') (fun n i => incs slot (B n) (M' i)) ↔
      Gap area (fun n => incs A (Q n) U) (fun n i => incs A (Q n) (M i)) := by
  simp only [hU, hM, incs_slots A site row _ _ (hq _)]

end
end Erdos101.FrequencyPrime23
