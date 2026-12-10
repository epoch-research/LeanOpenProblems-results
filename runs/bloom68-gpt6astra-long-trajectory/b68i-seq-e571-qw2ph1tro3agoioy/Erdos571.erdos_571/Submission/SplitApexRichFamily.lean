import Submission.SplitApexRichReference

/-! # A single role-separated initial family with fixed packed fibres -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Rich
open Finset SimpleGraph OrientedTheta
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exactly `Q` actual admissible paths at every selected physical pair.
All role labels, reference exclusions, and endpoint domains belong to this
one family. No goodness is recomputed in a restricted graph. -/
structure InitialFamily (F : ℕ → ℕ) (a Δ Q C d : ℕ) where
  reference : V
  colour : V → Fin (a+2)
  pairs : Finset (V × V)
  pair_ne : ∀ e ∈ pairs, e.1 ≠ e.2
  first_adj : ∀ e ∈ pairs, G.Adj reference e.1
  last_card : (pairs.image Prod.snd).card ≤ Δ^a
  mass : d^(a+1) ≤ C*pairs.card
  path : pairs → Fin Q → Path G (a+1)
  endpoints : ∀ e i, (path e i).first = e.val.1 ∧ (path e i).last = e.val.2
  admissible : ∀ e i, Admissible G F (a+1) (path e i)
  avoids : ∀ e i, reference ∉ (path e i).support
  roles : ∀ e i, roleGood G colour (path e i)
  packed : ∀ e, Pairwise (fun i k => Disjoint (path e i).interior (path e k).interior)

/-- The entire probabilistic extraction, including the endpoint bit split and
conditional pairwise-independent role tests. The denominator uses only `F a`.
The current threshold is allowed to dominate this expression arbitrarily. -/
theorem initial_family [Nonempty V] (F : ℕ → ℕ) (hF : F 1 = 1)
    (a Δ Q T d : ℕ) (ha : 0 < a) (hQ : 0 < Q) (hT : 0 < T)
    (hmax : ∀ v, G.degree v ≤ Δ)
    (hthreshold : a^2*(4*Q*(a+2)^a+1)*previousProduct F (a+1) ≤ F (a+1))
    (hlarge : Fintype.card V*d^(a+1) ≤ T*(univ.filter (Bad G F (a+1))).card) :
    Nonempty (InitialFamily G F a Δ Q (8*T*F a*(a+2)^2) d) := by
  obtain ⟨w,hw⟩ := reference_vertex_many_pairs G F hF a T d ha hT hlarge
  let E0 := referencePairs G F a w
  obtain ⟨β,hβ⟩ := directed_endpoint_partition E0
    (fun e he => (reference_pair_properties G F a ha w e he).1)
  let E1 := E0.filter (fun e => β e.1 = false ∧ β e.2 = true)
  have hE1 (e : E1) : e.val ∈ referencePairs G F a w := (mem_filter.mp e.property).1
  let L := 4*Q*(a+2)^a
  have hp (e : E1) : ∃ p : Fin L → Path G (a+1),
      (∀ i, (p i).first = e.val.1 ∧ (p i).last = e.val.2 ∧
        Admissible G F (a+1) (p i) ∧ w ∉ (p i).support) ∧
      Pairwise (fun i k => Disjoint (p i).interior (p k).interior) :=
    reference_pair_packing G F hF a L ha hthreshold w e.val (hE1 e)
  choose p hp hd using hp
  have hne (e : E1) : e.val.1 ≠ e.val.2 :=
    (reference_pair_properties G F a ha w e.val (hE1 e)).1
  obtain ⟨χ,hχ⟩ := role_colouring_many_pairs G (by omega : 1 ≤ Q) le_rfl E1 p hne
    (fun e i => ⟨(hp e i).1,(hp e i).2.1⟩) hd
  let eligible (e : E1) := χ e.val.1 = 0 ∧ χ e.val.2 = Fin.last (a+1) ∧
    Q ≤ (univ.filter (fun i => roleGood G χ (p e i))).card
  let J := univ.filter eligible
  let E2 := J.image (Subtype.val : E1 → V × V)
  have hE2 : E2 ⊆ E1 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact f.property
  let lift (e : E2) : E1 := ⟨e.val,hE2 e.property⟩
  have hlift (e : E2) : eligible (lift e) := by
    obtain ⟨f,hf,he⟩ := mem_image.mp e.property
    have hh : f = lift e := Subtype.ext he
    rw [hh] at hf
    exact (mem_filter.mp hf).2
  have hecard : E2.card = J.card := card_image_of_injective _ Subtype.val_injective
  have hsel (e : E2) : Nonempty (Fin Q ↪
      (univ.filter (fun i => roleGood G χ (p (lift e) i)))) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin,Fintype.card_coe] using (hlift e).2.2)
  let sel (e : E2) := Classical.choice (hsel e)
  let p' := fun (e : E2) (i : Fin Q) => p (lift e) (sel e i).val
  refine ⟨{
    reference := w
    colour := χ
    pairs := E2
    pair_ne := fun e he => (reference_pair_properties G F a ha w e
      ((mem_filter.mp (hE2 he)).1)).1
    first_adj := fun e he => (reference_pair_properties G F a ha w e
      ((mem_filter.mp (hE2 he)).1)).2.2.2.1
    last_card := ?_
    mass := ?_
    path := p'
    endpoints := fun e i => ⟨(hp (lift e) _).1,(hp (lift e) _).2.1⟩
    admissible := fun e i => (hp (lift e) _).2.2.1
    avoids := fun e i => (hp (lift e) _).2.2.2
    roles := fun e i => (mem_filter.mp (sel e i).property).2
    packed := ?_ }⟩
  · exact (card_le_card (image_subset_image (hE2.trans (filter_subset _ _)))).trans
      (reference_domains G F a Δ hmax w).2
  · have hcol : E1.card ≤ 2*(a+2)^2*E2.card := by
      rw [hecard]
      exact hχ
    calc
      d^(a+1) ≤ T*F a*E0.card := hw
      _ ≤ T*F a*(4*E1.card) := Nat.mul_le_mul_left _ hβ
      _ ≤ T*F a*(4*(2*(a+2)^2*E2.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hcol)
      _ = (8*T*F a*(a+2)^2)*E2.card := by ring
  · intro e i k hik
    apply hd (lift e)
    intro he
    apply hik
    exact (sel e).injective (Subtype.ext he)

/-- The actual endpoint fibre of a selected path family. -/
def pairFibre {n : ℕ} (H : Finset (Path G n)) (e : V × V) : Finset (Path G n) :=
  H.filter (fun p => p.first = e.1 ∧ p.last = e.2)

@[simp] theorem mem_pairFibre {n : ℕ} (H : Finset (Path G n)) (e : V × V) (p : Path G n) :
    p ∈ pairFibre G H e ↔ p ∈ H ∧ p.first = e.1 ∧ p.last = e.2 := by
  simp [pairFibre]

namespace InitialFamily
variable {G} {F : ℕ → ℕ} {a Δ Q C d : ℕ}
variable (H : InitialFamily G F a Δ Q C d)

def paths : Finset (Path G (a+1)) :=
  univ.image (fun ei : H.pairs × Fin Q => H.path ei.1 ei.2)

@[simp] theorem mem_paths (p : Path G (a+1)) :
    p ∈ H.paths ↔ ∃ e i, H.path e i = p := by
  simp [paths,Prod.exists]

theorem paths_admissible (p : Path G (a+1)) (hp : p ∈ H.paths) :
    Admissible G F (a+1) p := by
  obtain ⟨e,i,rfl⟩ := (H.mem_paths p).mp hp
  exact H.admissible e i

theorem paths_roles (p : Path G (a+1)) (hp : p ∈ H.paths) : roleGood G H.colour p := by
  obtain ⟨e,i,rfl⟩ := (H.mem_paths p).mp hp
  exact H.roles e i

theorem paths_avoids (p : Path G (a+1)) (hp : p ∈ H.paths) : H.reference ∉ p.support := by
  obtain ⟨e,i,rfl⟩ := (H.mem_paths p).mp hp
  exact H.avoids e i

theorem paths_pair (p : Path G (a+1)) (hp : p ∈ H.paths) : (p.first,p.last) ∈ H.pairs := by
  obtain ⟨e,i,rfl⟩ := (H.mem_paths p).mp hp
  simpa only [(H.endpoints e i).1,(H.endpoints e i).2,Prod.eta] using e.property

theorem path_injective (ha : 0 < a) (e : H.pairs) : Function.Injective (H.path e) :=
  packing_injective G (by omega) _ (H.packed e)

theorem array_injective (ha : 0 < a) :
    Function.Injective (fun ei : H.pairs × Fin Q => H.path ei.1 ei.2) := by
  rintro ⟨e,i⟩ ⟨f,k⟩ h
  have hef : e = f := by
    apply Subtype.ext
    exact Prod.ext (by simpa only [(H.endpoints e i).1,(H.endpoints f k).1] using congrArg Path.first h)
      (by simpa only [(H.endpoints e i).2,(H.endpoints f k).2] using congrArg Path.last h)
  subst f
  exact Prod.ext rfl (H.path_injective ha e h)

theorem card_paths (ha : 0 < a) : H.paths.card = H.pairs.card*Q := by
  rw [paths,card_image_of_injective _ (H.array_injective ha),card_univ,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_fin]

theorem pairFibre_eq (e : H.pairs) :
    pairFibre G H.paths e.val = univ.image (H.path e) := by
  ext p
  simp only [mem_pairFibre,mem_paths,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨f,i,rfl⟩,h0,h1⟩
    have hef : f = e := Subtype.ext (Prod.ext ((H.endpoints f i).1.symm.trans h0)
      ((H.endpoints f i).2.symm.trans h1))
    subst f
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨e,i,rfl⟩,(H.endpoints e i).1,(H.endpoints e i).2⟩

theorem pairFibre_card (ha : 0 < a) (e : H.pairs) :
    (pairFibre G H.paths e.val).card = Q := by
  rw [H.pairFibre_eq,card_image_of_injective _ (H.path_injective ha e),card_univ,Fintype.card_fin]

theorem pairFibre_packed (e : H.pairs) :
    ∀ p ∈ pairFibre G H.paths e.val, ∀ q ∈ pairFibre G H.paths e.val,
      p ≠ q → Disjoint p.interior q.interior := by
  intro p hp q hq hpq
  rw [H.pairFibre_eq] at hp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  exact H.packed e (fun he => hpq (he ▸ rfl))

end InitialFamily
end Erdos571.SplitApex.Rich
