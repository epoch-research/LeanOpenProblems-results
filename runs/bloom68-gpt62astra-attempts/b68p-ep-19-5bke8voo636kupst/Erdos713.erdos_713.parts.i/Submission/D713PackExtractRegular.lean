import Submission.D713RouteSample

/-! Partitization and minimum-incidence pruning, for an arbitrary fixed set of roles. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Extract
open Finset Function
open scoped Classical
noncomputable section
variable {R V : Type*} [Fintype R]

/-- Sample on pairs (name, role). For a surviving tuple, exactly the tag at
its own role is allowed at each of its names. -/
theorem partitize (P : Finset (R → V)) (inj : ∀ f ∈ P, Injective f) :
    ∃ Q ⊆ P, P.card ≤ 2^(Fintype.card R * Fintype.card R) * Q.card ∧
      ∀ f ∈ Q, ∀ g ∈ Q, ∀ i j, f i = g j → i = j := by
  classical
  let yes (f : R → V) := univ.image (fun i ↦ (f i,i))
  let tags (f : R → V) := (univ.image f) ×ˢ (univ : Finset R)
  let no (f : R → V) := tags f \ yes f
  have hy f : yes f ⊆ tags f := by
    intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩
  obtain ⟨u,hu⟩ := Route.half_set P yes no (fun _ _ ↦ disjoint_sdiff_self_right)
    (k := Fintype.card R * Fintype.card R) fun f _ ↦
      (card_le_card (union_subset (hy f) (sdiff_subset : no f ⊆ tags f))).trans (by
        dsimp only [tags]; rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_univ)))
  refine ⟨_,filter_subset ..,hu,?_⟩
  intro f hf g hg i j eqn
  have inU := (mem_filter.mp hf).2.1 (mem_image_of_mem (fun k ↦ (f k,k)) (mem_univ i))
  have inT : (f i,i) ∈ tags g := mem_product.mpr ⟨eqn ▸ mem_image_of_mem g (mem_univ j),mem_univ _⟩
  have inY : (f i,i) ∈ yes g := by
    by_contra hn; exact Finset.disjoint_left.mp (mem_filter.mp hg).2.2 (mem_sdiff.mpr ⟨inT,hn⟩) inU
  obtain ⟨k,_,e⟩ := mem_image.mp inY
  obtain ⟨eki,rfl⟩ := Prod.mk.inj e
  exact inj g (mem_filter.mp hg).1 (eki.trans eqn)

/-- Maximize the number of retained tuples minus a linear charge for live names. -/
theorem prune [Fintype V] (P : Finset (R → V)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ Q ⊆ P, (P.card:ℝ) - Fintype.card V * d ≤ Q.card ∧
      ∀ x : V, (Q.filter fun f ↦ x ∈ Set.range f).Nonempty → d ≤ ((Q.filter fun f ↦ x ∈ Set.range f).card:ℝ) := by
  classical
  let keep (s : Finset V) := P.filter fun f ↦ ∀ i, f i ∈ s
  let val (s : Finset V) := ((keep s).card:ℝ) - s.card*d
  obtain ⟨s,_,hm⟩ := (univ : Finset (Finset V)).exists_max_image val univ_nonempty
  have h₀ := hm univ (mem_univ _)
  have hu : keep univ = P := by simp [keep]
  simp only [val,hu,card_univ] at h₀
  refine ⟨keep s,filter_subset ..,by linarith only [h₀,mul_nonneg (Nat.cast_nonneg s.card) hd],?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hx
  obtain ⟨hK,hx'⟩ := mem_filter.mp hf
  obtain ⟨i,rfl⟩ := hx'
  have hxs := (show ∀ j, f j ∈ s from (mem_filter.mp hK).2) i
  have hc := hm (s.erase (f i)) (mem_univ _)
  have eqn : keep (s.erase (f i)) = (keep s).filter fun g ↦ f i ∉ Set.range g := by
    ext g; simp only [keep,mem_filter,mem_erase,Set.mem_range]; grind
  have ht := card_filter_add_card_filter_not (s := keep s) (fun g ↦ f i ∈ Set.range g)
  rw [← eqn] at ht
  have h' : (((keep s).filter fun g ↦ f i ∈ Set.range g).card:ℝ) + (keep (s.erase (f i))).card = (keep s).card := by exact_mod_cast ht
  have h'' : ((s.erase (f i)).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hxs
  dsimp only [val] at hc
  linarith only [h',hc,congrArg (· * d) h'']

end
end D713.Pack.Extract
