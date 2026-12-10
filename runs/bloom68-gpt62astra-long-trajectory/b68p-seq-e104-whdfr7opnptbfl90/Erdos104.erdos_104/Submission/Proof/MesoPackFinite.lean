import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # A finite packing lemma for marked hyperedges

All incidence here means membership in the *assigned* key. Visits are summed,
not unioned: a pin may occur in several conflict lists. Thresholds are real,
so no integrality/rounding assumption is needed by the peeling step.
-/
namespace MesoPack
noncomputable section
open Finset
open scoped Classical
variable {E V I : Type*}

def used (key : E → Finset V) (s : Finset E) : Finset V := s.biUnion key

def degree (key : E → Finset V) (s : Finset E) (v : V) : ℕ :=
  (s.filter (fun e => v ∈ key e)).card

theorem used_mono (key : E → Finset V) {s t : Finset E} (h : s ⊆ t) : used key s ⊆ used key t :=
  fun _ hx => by obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨e,h he,hx⟩

/-- Only two different assigned pins are needed for the crude quadratic cap. -/
structure PairSparse (key : E → Finset V) (s : Finset E) : Prop where
  different : ∀ e ∈ s, 1 < (key e).card
  pair : ∀ p q : V, p ≠ q → (s.filter (fun e => p ∈ key e ∧ q ∈ key e)).card ≤ 2

theorem PairSparse.mono {key : E → Finset V} {s t : Finset E} (h : PairSparse key t) (hs : s ⊆ t) :
    PairSparse key s := ⟨fun e he => h.different e (hs he), fun p q hn =>
      (card_le_card (filter_subset_filter _ hs)).trans (h.pair p q hn)⟩

theorem PairSparse.square {key : E → Finset V} {s : Finset E} (h : PairSparse key s) :
    s.card ≤ (used key s).card ^ 2 := by
  let v := used key s
  let r (e : E) (z : V × V) := z.1 ≠ z.2 ∧ z.1 ∈ key e ∧ z.2 ∈ key e
  have upper (z : V × V) (_ : z ∈ v ×ˢ v) : (s.bipartiteBelow r z).card ≤ 2 := by
    by_cases hn : z.1 = z.2
    · simp [bipartiteBelow,r,hn]
    · simpa [bipartiteBelow,r,hn] using h.pair z.1 z.2 hn
  have lower (e : E) (he : e ∈ s) : 2 ≤ ((v ×ˢ v).bipartiteAbove r e).card := by
    obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp (h.different e he)
    have mem {p : V} (hp : p ∈ key e) : p ∈ v := mem_biUnion.mpr ⟨e,he,hp⟩
    apply one_lt_card.mpr
    refine ⟨(p,q), mem_filter.mpr ⟨mem_product.mpr ⟨mem hp,mem hq⟩,hn,hp,hq⟩,
      (q,p), mem_filter.mpr ⟨mem_product.mpr ⟨mem hq,mem hp⟩,hn.symm,hq,hp⟩, ?_⟩
    exact fun eq => hn (congrArg Prod.fst eq)
  have hc := card_mul_le_card_mul r lower upper
  rw [card_product] at hc
  simpa [sq,v] using (Nat.le_of_mul_le_mul_right hc (by decide : 0 < 2))

/-- Iterative *current*-degree pruning. A removed pin is charged only once,
including when other pins disappear simultaneously. -/
theorem prune (key : E → Finset V) (s : Finset E) (d : ℝ) (hd : 0 ≤ d) :
    ∃ t ⊆ s, (s.card : ℝ) - t.card ≤ d * (used key s).card ∧
      ∀ p ∈ used key t, d ≤ degree key t p := by
  by_cases h : ∀ p ∈ used key s, d ≤ degree key s p
  · exact ⟨s,Subset.rfl,by simpa using mul_nonneg hd (Nat.cast_nonneg _),h⟩
  push Not at h
  obtain ⟨p,hp,hsmall⟩ := h
  let t := s.filter (fun e => p ∉ key e)
  have hts : t ⊆ s := filter_subset ..
  have hn : p ∉ used key t := by
    intro h; obtain ⟨e,he,hk⟩ := mem_biUnion.mp h; exact (mem_filter.mp he).2 hk
  have hlt : (used key t).card < (used key s).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨used_mono key hts, fun eq => hn (eq ▸ hp)⟩)
  obtain ⟨u,hu,hl,hh⟩ := prune key t d hd
  have eq : degree key s p + t.card = s.card := card_filter_add_card_filter_not _
  have eq' : (degree key s p : ℝ) + t.card = s.card := by exact_mod_cast eq
  have hv : ((used key t).card : ℝ) + 1 ≤ (used key s).card := by exact_mod_cast hlt
  exact ⟨u,hu.trans hts,by nlinarith only [eq',hl,hsmall,mul_le_mul_of_nonneg_left hv hd],hh⟩
termination_by (used key s).card

/-- A pruned family of marked-site sets. Families may overlap on **pins**. -/
structure Pieces (key : E → Finset V) (s : Finset E) (mass d width loss : ℝ) where
  sets : Finset (Finset E)
  subset : ∀ t ∈ sets, t ⊆ s
  disjoint : (sets : Set (Finset E)).PairwiseDisjoint id
  size : ∀ t ∈ sets, mass ≤ t.card
  width_le : ∀ t ∈ sets, ((used key t).card : ℝ) ≤ width
  minimum : ∀ t ∈ sets, ∀ p ∈ used key t, d ≤ degree key t p
  missed : ((s \ sets.biUnion id).card : ℝ) ≤ loss

/-- A pointwise ledger. Discard sparse bins (`m < c²`) or wide bins (`width < v`),
then prune at `d`. Each operation costs at most `L*v` in its own bin, so
these prices take a maximum, not a sum. No bound on the number of bins. -/
theorem finite_pack (key : E → Finset V) (s : Finset E) (hpair : PairSparse key s)
    [Fintype I] (cell : I → Finset E) (hsub : ∀ i, cell i ⊆ s)
    (hdis : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (c d width cap L : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcL : c ≤ L) (hdL : d ≤ L)
    (hcap : ∀ i, ((cell i).card : ℝ) ≤ cap) (hprice : cap ≤ L * width) :
    Nonempty (Pieces key s (c^2 - d*width) d width
      (((s \ univ.biUnion cell).card : ℝ) + L * ∑ i, ((used key (cell i)).card : ℝ))) := by
  let v (i : I) : ℝ := (used key (cell i)).card
  let m (i : I) : ℝ := (cell i).card
  have v0 (i : I) : 0 ≤ v i := Nat.cast_nonneg _
  let ok (i : I) := c^2 ≤ m i ∧ v i ≤ width
  choose t ht htLoss htMin using fun i => prune key (cell i) d hd
  let J := univ.filter ok
  have ok_of {i : I} (hi : i ∈ J) : ok i := (mem_filter.mp hi).2
  have childDis (i j : I) (hne : i ≠ j) := (hdis i j hne).mono (ht i) (ht j)
  let F := J.image t
  have sub {u : Finset E} (hu : u ∈ F) : u ⊆ s := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact (ht i).trans (hsub i)
  have union_eq : F.biUnion id = J.biUnion t := by ext e; simp [F]
  have incl {K : Finset I} {u : I → Finset E} (h : ∀ i, u i ⊆ s) : K.biUnion u ⊆ s := by
    intro e he; obtain ⟨i,_,hi⟩ := mem_biUnion.mp he; exact h i hi
  have loss (i : I) : m i - (if ok i then ((t i).card : ℝ) else 0) ≤ L*v i := by
    by_cases good : ok i
    · rw [if_pos good]; exact (htLoss i).trans (mul_le_mul_of_nonneg_right hdL (v0 i))
    rw [if_neg good,sub_zero]
    by_cases small : m i < c^2
    · have sqb : m i ≤ (v i)^2 := by dsimp [m,v]; exact_mod_cast (hpair.mono (hsub i)).square
      apply le_trans _ (mul_le_mul_of_nonneg_right hcL (v0 i))
      rcases le_total (v i) c with h | h
      · nlinarith only [sqb,mul_le_mul_of_nonneg_right h (v0 i)]
      · nlinarith only [small,mul_le_mul_of_nonneg_left h hc]
    · have big : width ≤ v i := le_of_not_ge (fun h => good ⟨le_of_not_gt small,h⟩)
      exact (hcap i).trans (hprice.trans (mul_le_mul_of_nonneg_left big (hc.trans hcL)))
  refine ⟨⟨F,fun _ => sub,?_,?_,?_,?_,?_⟩⟩
  · intro u hu z hz hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu; obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact childDis i j (fun h => hne (congrArg t h))
  · intro u hu; obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have g := ok_of hi; have h := htLoss i
    change m i - _ ≤ d*v i at h
    linarith [g.1, mul_le_mul_of_nonneg_left g.2 hd]
  · intro u hu; obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (Nat.cast_le.mpr (card_le_card (used_mono key (ht i)))).trans (ok_of hi).2
  · intro u hu; obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact htMin i
  · rw [union_eq,card_sdiff_of_subset (incl (fun i => (ht i).trans (hsub i))),
        card_sdiff_of_subset (incl hsub)]
    rw [Nat.cast_sub (card_le_card (incl (fun i => (ht i).trans (hsub i)))),
        Nat.cast_sub (card_le_card (incl hsub)),card_biUnion (fun i _ j _ h => childDis i j h),
        card_biUnion (fun i _ j _ h => hdis i j h), Nat.cast_sum,Nat.cast_sum]
    have hh := sum_le_sum (s := univ) (fun i _ => loss i)
    rw [sum_sub_distrib,← mul_sum] at hh
    rw [show J = univ.filter ok from rfl,sum_filter]
    change _ ≤ _ + L * ∑ i, v i
    dsimp only [m] at hh
    linarith

end
end MesoPack
