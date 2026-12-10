import Submission.Compiler713.Template

/-! # Compiling actual disjoint witnesses in ordinary graphs
Robustness is formulated by avoidance of a finite forbidden set. Its direct
input is a *single* injective assignment of all hubs, ports and line labels.
This makes no assumption that copies of different gadgets are preselected
compatibly. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713

/-- Reserve arbitrary different private witnesses in a family of requests, each
of which can be served avoiding a forbidden set of the indicated bounded size. -/
theorem greedy_reservations {ι K V : Type*} [Fintype ι] [Fintype K]
    (C : Finset V) (Good : ι → (K → V) → Prop)
    (fresh : ∀ i (Z : Finset V), Z.card ≤ C.card + Fintype.card ι * Fintype.card K →
      ∃ v : K → V, Good i v ∧ Function.Injective v ∧ ∀ k, v k ∉ Z) :
    ∃ f : ι → K → V, (∀ i, Good i (f i)) ∧ Function.Injective (Function.uncurry f) ∧
      ∀ i k, f i k ∉ C := by
  classical
  choose g₀ _ using fun i => fresh i ∅ (by simp)
  have aux (U : Finset ι) : ∃ f : ι → K → V, (∀ i∈U, Good i (f i)) ∧
      (∀ i∈U, ∀ j∈U, ∀ k l, f i k = f j l → i=j ∧ k=l) ∧ ∀ i∈U, ∀k, f i k ∉ C := by
    induction U using Finset.induction_on with
    | empty => exact ⟨g₀, by simp, by simp, by simp⟩
    | @insert a U ha ih =>
      obtain ⟨f,h1,h2,h3⟩ := ih
      let used := (U ×ˢ (univ : Finset K)).image (Function.uncurry f)
      obtain ⟨v,hv,hvi,hfresh⟩ := fresh a (C∪used) (calc
        _ ≤ C.card + used.card := card_union_le ..
        _ ≤ C.card + (U ×ˢ (univ : Finset K)).card := Nat.add_le_add_left card_image_le _
        _ ≤ _ := by simpa only [card_product,card_univ] using
          Nat.add_le_add_left (Nat.mul_le_mul_right (Fintype.card K) U.card_le_univ) C.card)
      have hne {i} (hi : i∈U) (k l : K) : v k ≠ f i l := by
        intro heq
        apply hfresh k
        rw [heq]
        exact mem_union_right _ (mem_image.mpr ⟨(i,l),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩)
      let g (i : ι) := if i=a then v else f i
      refine ⟨g,?_,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · simpa [g] using hv
        · simpa [g,ne_of_mem_of_not_mem hi ha] using h1 i hi
      · intro i hi j hj k l h
        by_cases ei : i=a <;> by_cases ej : j=a
        · exact ⟨ei.trans ej.symm, hvi (by simpa [g,ei,ej] using h)⟩
        · exact False.elim (hne ((mem_insert.mp hj).resolve_left ej) k l (by simpa [g,ei,ej] using h))
        · exact False.elim (hne ((mem_insert.mp hi).resolve_left ei) l k (by simpa [g,ei,ej] using h.symm))
        · exact h2 _ ((mem_insert.mp hi).resolve_left ei) _ ((mem_insert.mp hj).resolve_left ej) _ _
            (by simpa [g,ei,ej] using h)
      · intro i hi k
        rcases mem_insert.mp hi with rfl|hi
        · exact fun h => hfresh k (mem_union_left _ (by simpa [g] using h))
        · simpa [g, ne_of_mem_of_not_mem hi ha] using h3 i hi k
  obtain ⟨f,hp,hi,hc⟩ := aux univ
  refine ⟨f,fun i => hp _ (mem_univ _),?_,fun i => hc i (mem_univ _)⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  obtain ⟨rfl,rfl⟩ := hi i (mem_univ _) j (mem_univ _) k l h
  rfl

variable {P L F V B : Type*} {d u t : ℕ}

structure BusFlags (G : SimpleGraph V) (x y : V) (f : Bus u → V) : Prop where
  xr : ∀ s, G.Adj x (f (.corner s))
  yr : ∀ s, G.Adj y (f (.corner s))
  wr : G.Adj (f .helper) (f (.corner false))
  wM : ∀ k, G.Adj (f .helper) (f (.midL k))
  zM : ∀ k, G.Adj (f (.midP k)) (f (.midL k))
  zs : ∀ k, G.Adj (f (.midP k)) (f (.corner true))

/-- Avoiding all labels in `Z`, which is allowed to include either terminal. -/
def Robust (G : SimpleGraph V) (u cutoff : ℕ) (x y : V) : Prop := ∀ Z : Finset V,
  Z.card ≤ cutoff → ∃ f : Bus u → V, BusFlags G x y f ∧ Function.Injective f ∧ ∀ k, f k∉Z

abbrev Core (P L F : Type*) (d : ℕ) := (P ⊕ F) ⊕ (L × Fin (d+1))

def cutoff (P L F : Type*) [Fintype P] [Fintype L] [Fintype F] (d u : ℕ) :=
  Fintype.card (Core P L F d) + Fintype.card F * Fintype.card (Bus u)

def LineFlag (H : Template P L F) (z : F) (l : L) (k : Fin (d+1)) : Prop :=
  (k=0 ∧ H.carrier z=some l) ∨ z=H.a l ∨ z=H.b l

private def place (f : Core P L F d → V) (b : F → Bus u → V) : Node P L F d u → V
  | .hub p => f (.inl (.inl p))
  | .port z => f (.inl (.inr z))
  | .line l k => f (.inr (l,k))
  | .bus z pos => b z pos

private lemma place_injective {f : Core P L F d → V} {b : F → Bus u → V}
    (hi : Function.Injective f) (hb : Function.Injective (Function.uncurry b))
    (hd : ∀ j i z, b j i ≠ f z) : Function.Injective (place f b) := by
  let tag : Node P L F d u → Core P L F d ⊕ (F × Bus u)
    | .hub p => .inl (.inl (.inl p))
    | .port z => .inl (.inl (.inr z))
    | .line l k => .inl (.inr (l,k))
    | .bus z pos => .inr (z,pos)
  have ti : Function.Injective tag := by rintro x y h; cases x <;> cases y <;> simp_all [tag]
  have se : Function.Injective (Sum.elim f (Function.uncurry b)) := by
    rintro (a|p) (a'|q) h
    · exact congrArg Sum.inl (hi h)
    · exact False.elim (hd q.1 q.2 a h.symm)
    · exact False.elim (hd p.1 p.2 a' h)
    · exact congrArg Sum.inr (hb h)
  intro x y h
  apply ti; apply se
  cases x <;> cases y <;> exact h

private lemma flag_place {H : Template P L F} {f : Core P L F d → V} {b : F → Bus u → V}
    {G : SimpleGraph V} (hl : ∀ {z l k}, LineFlag H z l k → G.Adj (f (.inl (.inr z))) (f (.inr (l,k))))
    (hb : ∀ z, BusFlags G (f (.inl (.inl (H.group z)))) (f (.inl (.inr z))) (b z))
    {x y : Node P L F d u} (h : flag H x y) : G.Adj (place f b x) (place f b y) := by
  cases x <;> cases y
  all_goals try casesm* Bus _
  all_goals try casesm* Bool
  all_goals simp_all [flag,place]
  all_goals first | exact hl h | exact (hb _).xr _ | exact (hb _).yr _ | exact (hb _).wr | exact (hb _).wM _ | exact (hb _).zM _ | exact (hb _).zs _

/-- Injectively place all the hard labels and have robustness for each private
bus. Then the complete ordinary compiled graph is present in the host. -/
theorem contains_of_core [Fintype P] [Fintype L] [Fintype F]
    (H : Template P L F) (G : SimpleGraph V) (f : Core P L F d → V)
    (hi : Function.Injective f)
    (hl : ∀ {z l k}, LineFlag H z l k → G.Adj (f (.inl (.inr z))) (f (.inr (l,k))))
    (hr : ∀ z, Robust G u (cutoff P L F d u) (f (.inl (.inl (H.group z)))) (f (.inl (.inr z)))) :
    graph H d u ⊑ G := by
  classical
  let C := (univ : Finset (Core P L F d)).image f
  have hC : C.card ≤ Fintype.card (Core P L F d) := card_image_le.trans_eq card_univ
  obtain ⟨b,hb,hbi,hbd⟩ := greedy_reservations C (fun z => BusFlags G (f (.inl (.inl (H.group z)))) (f (.inl (.inr z))))
    (fun i Z hZ => hr i Z (hZ.trans (Nat.add_le_add_right hC _)))
  refine ⟨⟨⟨place f b, ?_⟩, ?_⟩⟩
  · rintro x y (h|h)
    · exact flag_place hl hb h
    · exact (flag_place hl hb h).symm
  · apply place_injective hi hbi
    intro j i z h
    exact hbd j i (h ▸ mem_image_of_mem _ (mem_univ z))

/-- `bag` gives all sheets as actual vertices of G. Only the cross-neighbor
edges needed by the candidate core are requested; bag-pair robustness always
refers to G itself, not merely the surviving complete blowup subgraph. -/
theorem lift_table [Fintype P] [Fintype L] [Fintype F] (H : Template P L F)
    (G : SimpleGraph V) (base : SimpleGraph B) (bag : B × Fin t ↪ V)
    (cross : ∀ {i j : B × Fin t}, base.Adj i.1 j.1 → G.Adj (bag i) (bag j))
    (rob : ∀ {i j : B × Fin t}, i.1=j.1 → i≠j → Robust G u (cutoff P L F d u) (bag i) (bag j))
    (f : Core P L F d ↪ B × Fin t)
    (hl : ∀ {z l k}, LineFlag H z l k → base.Adj (f (.inl (.inr z))).1 (f (.inr (l,k))).1)
    (same : ∀ z, (f (.inl (.inl (H.group z)))).1=(f (.inl (.inr z))).1) : graph H d u ⊑ G := by
  apply contains_of_core H G (bag ∘ f) (bag.injective.comp f.injective) (fun h => cross (hl h))
  exact fun z => rob (same z) (f.injective.ne (by simp))

end Compiler713
