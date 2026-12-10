import Submission.Targets

/-! Exclusive choices of at least half the incidences (rounded down) at every vertex.
The matching is on *actual unordered edges*, so the choices can be thinned independently
at all tails later on. -/

namespace EG
open Finset

variable {V : Type*} [DecidableEq V]

/-- Thinning the lists of an exclusive assignment preserves exclusivity. -/
theorem Fans.mono {E : Ed V} {A B : V → Finset V} (h : Fans E A) (hsub : ∀ v, B v ⊆ A v) :
    Fans E B :=
  ⟨fun v w hw => h.1 v w (hsub v hw), fun v w hw hv => h.2 v w (hsub v hw) (hsub w hv)⟩

variable [Fintype V]

/-- A balanced partial orientation. Pair neighbours locally, then match each pair to
one of its two edges. An unused edge need not be oriented. -/
theorem exists_balanced_fans (E : Ed V) (hs : Simple E) :
    ∃ A : V → Finset V, Fans E A ∧ (∀ v, A v ⊆ nbr E v) ∧
      ∀ v, (A v).card = (nbr E v).card / 2 := by
  classical
  let d := fun v => (nbr E v).card / 2
  have room (v : V) : Nonempty ((Fin (d v) × Bool) ↪ ↥(nbr E v)) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simp [d]; omega
  let pair := fun v => (room v).some
  let head := fun (v : V) (p : Fin (d v) × Bool) => (pair v p : V)
  have hinj (v : V) : Function.Injective (head v) := Subtype.val_injective.comp (pair v).injective
  -- A demand is a tail together with a pair number at that tail.
  let D := (v : V) × Fin (d v)
  let offer := fun p : D => univ.image (fun b : Bool => s(p.1, head p.1 (p.2, b)))
  have offer_card (p : D) : (offer p).card = 2 := by
    have inj : Function.Injective (fun b : Bool => s(p.1, head p.1 (p.2, b))) := by
      intro a b hab
      exact congrArg Prod.snd (hinj _ (Sym2.congr_right.mp hab))
    simp only [offer, card_image_of_injective _ inj, card_univ, Fintype.card_bool]
  -- In the fibre over a physical edge the tail map is injective: at a fixed
  -- endpoint no incidence was put in two pairs. The fibre thus has size ≤ 2.
  have fibre (T : Finset D) (e : Sym2 V) : (T.filter (fun p => e ∈ offer p)).card ≤ 2 := by
    calc
      _ ≤ e.toFinset.card := by
        apply card_le_card_of_injOn (fun p : D => p.1)
        · intro p hp
          obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_filter.mp hp).2
          exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)
        · rintro ⟨v, i⟩ hi ⟨w, j⟩ hj heq
          change v = w at heq
          subst w
          obtain ⟨a, _, ha⟩ := mem_image.mp (mem_filter.mp hi).2
          obtain ⟨b, _, hb⟩ := mem_image.mp (mem_filter.mp hj).2
          have hij : i = j := congrArg Prod.fst (hinj v (Sym2.congr_right.mp (ha.trans hb.symm)))
          cases hij; rfl
      _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  have hall (T : Finset D) : T.card ≤ (T.biUnion offer).card := by
    have hc : T.card * 2 ≤ (T.biUnion offer).card * 2 := by
      apply card_mul_le_card_mul (fun p e => e ∈ offer p)
      · intro p hp
        rw [← offer_card p]
        apply card_le_card
        intro e he
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hp, he⟩, he⟩
      · exact fun e _ => fibre T e
    omega
  obtain ⟨pick, hpick, hoff⟩ := (all_card_le_biUnion_card_iff_existsInjective' offer).mp hall
  choose bit _ hbit using fun p => mem_image.mp (hoff p)
  let out := fun (v : V) (i : Fin (d v)) => head v (i, bit ⟨v, i⟩)
  have hrep (v : V) (i : Fin (d v)) : s(v, out v i) = pick ⟨v, i⟩ := hbit ⟨v, i⟩
  let A := fun v => univ.image (out v)
  have hsub (v : V) : A v ⊆ nbr E v := by
    rintro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact (pair v (i, bit ⟨v, i⟩)).property
  have hmem (v w : V) (hw : w ∈ A v) : s(v,w) ∈ E := (mem_filter.mp (hsub v hw)).2
  refine ⟨A, ⟨hmem, ?_⟩, hsub, ?_⟩
  · intro v w hw hv
    obtain ⟨i, _, hi⟩ := mem_image.mp hw
    obtain ⟨j, _, hj⟩ := mem_image.mp hv
    have eq : pick ⟨v, i⟩ = pick ⟨w, j⟩ := by rw [← hrep, ← hrep, hi, hj]; exact Sym2.eq_swap
    have hvw : v = w := congrArg Sigma.fst (hpick eq)
    exact hs v (hvw ▸ hmem v w hw)
  · intro v
    have inj : Function.Injective (out v) := fun i j h => congrArg Prod.fst (hinj v h)
    simp [A, card_image_of_injective _ inj, d]

/-- If an orientation of *all* edges is desired, give every unmatched edge an
arbitrary tail. This keeps the half-degree lower bound; no upper bound is needed. -/
theorem exists_orientation_with_half_outdegree (E : Ed V) (hs : Simple E) :
    ∃ B : V → Finset V, Fans E B ∧ (∀ v, B v ⊆ nbr E v) ∧
      (∀ v, (nbr E v).card / 2 ≤ (B v).card) ∧
      ∀ v w, s(v,w) ∈ E → w ∈ B v ∨ v ∈ B w := by
  classical
  obtain ⟨A, hA, ha, hc⟩ := exists_balanced_fans E hs
  let tail := fun e : Sym2 V => e.out.1
  let B := fun v => (nbr E v).filter (fun w => w ∈ A v ∨ (v ∉ A w ∧ tail s(v,w) = v))
  have memB (v w : V) : w ∈ B v ↔ s(v,w) ∈ E ∧ (w ∈ A v ∨ (v ∉ A w ∧ tail s(v,w) = v)) := by
    simp [B,nbr]
  have hab (v : V) : A v ⊆ B v := fun w hw => mem_filter.mpr ⟨ha v hw, .inl hw⟩
  refine ⟨B, ⟨fun v w hw => ((memB v w).mp hw).1, ?_⟩, fun _ => filter_subset ..,
    fun v => (hc v).symm.le.trans (card_le_card (hab v)), ?_⟩
  · intro v w hw hv
    obtain ⟨he, p⟩ := (memB v w).mp hw
    have q := ((memB w v).mp hv).2
    rcases p with a | ⟨na, h⟩ <;> rcases q with b | ⟨nb, h'⟩
    · exact hA.2 v w a b
    · exact nb a
    · exact na b
    · have hvw : v = w := h.symm.trans ((congrArg tail Sym2.eq_swap).trans h')
      exact hs v (hvw ▸ he)
  · intro v w he
    by_cases hw : w ∈ A v
    · exact .inl (hab v hw)
    by_cases hv : v ∈ A w
    · exact .inr (hab w hv)
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(v,w)) with h | h
    · exact .inl ((memB v w).mpr ⟨he, .inr ⟨hv, h⟩⟩)
    · exact .inr ((memB w v).mpr ⟨Sym2.eq_swap ▸ he, .inr ⟨hw, (congrArg tail Sym2.eq_swap).trans h⟩⟩)

end EG
