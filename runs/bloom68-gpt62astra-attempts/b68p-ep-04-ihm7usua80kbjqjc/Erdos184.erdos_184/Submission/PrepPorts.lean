import Submission.Base

/-! Numbering the incident edges at each site. Hall's theorem selects one member
of every consecutive pair simultaneously for two different numberings. -/

namespace EG.Prep
open Function Finset
variable {I V W : Type*}

/-- The ports at a site are numbered from zero with no gaps. -/
structure Ports (I V : Type*) where
  size : V → ℕ
  addr : I ≃ (Σ v, Fin (size v))

namespace Ports
variable (P : Ports I V)

abbrev site (i : I) := (P.addr i).1
abbrev num (i : I) : ℕ := (P.addr i).2.val

theorem num_lt (i : I) : P.num i < P.size (P.site i) := (P.addr i).2.isLt

def atNum (v : V) (n : ℕ) (h : n < P.size v) : I := P.addr.symm ⟨v, ⟨n, h⟩⟩

@[simp] theorem site_atNum (v : V) (n : ℕ) (h) : P.site (P.atNum v n h) = v := by
  simp only [site, atNum, Equiv.apply_symm_apply]

@[simp] theorem num_atNum (v : V) (n : ℕ) (h) : P.num (P.atNum v n h) = n := by
  unfold num atNum
  rw [Equiv.apply_symm_apply]

theorem ext_port {i j : I} (hs : P.site i = P.site j) (hn : P.num i = P.num j) : i = j := by
  apply P.addr.injective
  unfold site at hs; unfold num at hn
  generalize P.addr i = x at hs hn ⊢
  generalize P.addr j = y at hs hn ⊢
  rcases x with ⟨v, k⟩; rcases y with ⟨w, l⟩
  change v = w at hs; subst w
  congr 1; exact Fin.ext hn

/-- No repeated color within a pair of consecutive ports. -/
def Balanced (c : I → Bool) := ∀ ⦃i j⦄, P.site i = P.site j → P.num i / 2 = P.num j / 2 →
  c i = c j → i = j

/-- Sort each fiber of `a` by its distinct labels `b`. -/
theorem exists_sorted [Fintype I] [LinearOrder W] (a : I → V) (b : I → W)
    (hi : ∀ i j, a i = a j → b i = b j → i = j) :
    ∃ P : Ports I V, (∀ i, P.site i = a i) ∧
      ∀ i j, a i = a j → P.num i < P.num j → b i < b j := by
  classical
  let N (v : V) := (univ.filter fun i => a i = v).image b
  have hb (i) : b i ∈ N (a i) := mem_image_of_mem b (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  let f (i : I) : Σ v, ↥(N v) := ⟨a i, ⟨b i, hb i⟩⟩
  have bij : Bijective f := by
    constructor
    · intro i j h; exact hi i j (congrArg Sigma.fst h) (congrArg (fun z => z.2.val) h)
    · rintro ⟨v, w, hw⟩
      obtain ⟨i, him, his⟩ := mem_image.mp hw
      obtain rfl := (mem_filter.mp him).2; subst w; exact ⟨i, rfl⟩
  let q (v : V) := (N v).orderIsoOfFin rfl
  let P : Ports I V := ⟨fun v => (N v).card,
    (Equiv.ofBijective f bij).trans (Equiv.sigmaCongrRight fun v => (q v).symm.toEquiv)⟩
  refine ⟨P, fun i => rfl, fun i j h hn => ?_⟩
  change ((q (a i)).symm ⟨b i, hb i⟩).val < ((q (a j)).symm ⟨b j, hb j⟩).val at hn
  have aux {v w : V} (x : N v) (y : N w) (he : v = w)
      (hxy : ((q v).symm x).val < ((q w).symm y).val) : x.val < y.val := by
    subst w; exact (q v).symm.lt_iff_lt.mp hxy
  exact aux ⟨b i, hb i⟩ ⟨b j, hb j⟩ h hn

/-- Put a second copy after every list, so it can always be partitioned
completely into pairs. Name a pair by the port with index half its position. -/
private def index₂ (p : I × Fin 2) : ℕ :=
  P.num p.1 + (if p.2 = 0 then 0 else P.size (P.site p.1))

private theorem half_lt (p : I × Fin 2) : P.index₂ p / 2 < P.size (P.site p.1) := by
  have := P.num_lt p.1
  unfold index₂; split <;> omega

private def pack₂ (p : I × Fin 2) : I × Fin 2 :=
  (P.atNum (P.site p.1) (P.index₂ p / 2) (P.half_lt p), ⟨P.index₂ p % 2, by omega⟩)

private theorem pack₂_inj : Injective P.pack₂ := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hv := congrArg (fun p : I × Fin 2 => P.site p.1) h
  have hk := congrArg (fun p : I × Fin 2 => P.num p.1) h
  have ht := congrArg (fun p : I × Fin 2 => p.2.val) h
  simp only [pack₂, site_atNum, num_atNum] at hv hk ht
  have hh : P.index₂ (i,s) = P.index₂ (j,t) := by omega
  have h1 := P.num_lt i; have h2 := P.num_lt j
  simp only [index₂, hv] at hh
  rw [hv] at h1
  fin_cases s <;> fin_cases t <;> simp at hh <;> first | omega | (congr 1; apply P.ext_port hv; omega)

private noncomputable def pairs [Finite I] : I × Fin 2 ≃ I × Fin 2 :=
  Equiv.ofBijective P.pack₂ (Finite.injective_iff_bijective.mp P.pack₂_inj)

private theorem key_eq [Finite I] {i j : I} (hv : P.site i = P.site j)
    (hn : P.num i / 2 = P.num j / 2) : (P.pairs (i,0)).1 = (P.pairs (j,0)).1 := by
  apply P.ext_port
  · simpa only [pairs, Equiv.ofBijective_apply, pack₂, site_atNum] using hv
  · simpa only [pairs, Equiv.ofBijective_apply, pack₂, num_atNum, index₂, ↓reduceIte, Nat.add_zero]
      using hn

end Ports

/-- A common transversal of two partitions into pairs, viewed as a two-coloring. -/
private theorem color_pairs {X : Type*} [Fintype I] (l r : X ≃ I × Fin 2) :
    ∃ c : X → Bool, Injective (fun x => ((l x).1, c x)) ∧
                    Injective (fun x => ((r x).1, c x)) := by
  classical
  let f := l.symm.trans r
  let T (i : I) := univ.image fun s : Fin 2 => (f (i,s)).1
  have hall (S : Finset I) : S.card ≤ (S.biUnion T).card := by
    have h : (S ×ˢ (univ : Finset (Fin 2))).card ≤ ((S.biUnion T) ×ˢ (univ : Finset (Fin 2))).card := by
      apply card_le_card_of_injOn f _ f.injective.injOn
      rintro ⟨i,t⟩ hp
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨i, (mem_product.mp hp).1, mem_image_of_mem _ (mem_univ t)⟩,
        mem_univ _⟩
    simp only [card_product, card_univ, Fintype.card_fin] at h; omega
  obtain ⟨g, hig, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hig)
  have hslot (i : I) : ∃ t : Fin 2, (f (i,t)).1 = e i := by
    obtain ⟨t, _, ht⟩ := mem_image.mp (hg i); exact ⟨t, ht⟩
  choose t ht using hslot
  let s (i : I) := l.symm (i,t i)
  let c (x : X) := decide (x ∈ Set.range s)
  have key (p : X ≃ I × Fin 2) (z : I → X) (hz : ∀ i, (p (z i)).1 = i)
      (hr : Set.range z = Set.range s) : Injective (fun x => ((p x).1, c x)) := by
    have mem (x : X) : x ∈ Set.range s ↔ (p x).2 = (p (z (p x).1)).2 := by
      rw [← hr]; constructor
      · rintro ⟨i, rfl⟩; simp only [hz]
      · intro h; exact ⟨(p x).1, p.injective (Prod.ext (hz _) h.symm)⟩
    intro x y h
    change ((p x).1, c x) = ((p y).1, c y) at h
    have h1 : (p x).1 = (p y).1 := (Prod.mk.inj h).1
    have h2 : c x = c y := congrArg Prod.snd h
    simp only [c, decide_eq_decide, mem, h1] at h2
    apply p.injective; apply Prod.ext h1
    have hx := (p x).2.isLt; have hy := (p y).2.isLt; have hz' := (p (z (p y).1)).2.isLt
    simp only [Fin.ext_iff] at h2 ⊢; omega
  refine ⟨c, key l s (fun i => by simp [s]) rfl, key r (s ∘ e.symm) ?_ (e.symm.surjective.range_comp s)⟩
  intro i
  exact (ht (e.symm i)).trans (e.apply_symm_apply i)

/-- Orient the real edges by restricting the coloring to the first copy. Only
the last port at an odd-degree site need not belong to a complete pair. -/
theorem balanced_orientation [Fintype I] (L R : Ports I V) :
    ∃ c : I → Bool, L.Balanced c ∧ R.Balanced c := by
  obtain ⟨c, hl, hr⟩ := color_pairs L.pairs R.pairs
  have aux (P : Ports I V) (h : Injective fun x => ((P.pairs x).1, c x)) :
      P.Balanced (fun i => c (i,0)) := by
    intro i j hv hn hc
    exact congrArg Prod.fst (h (Prod.ext (P.key_eq hv hn) hc))
  exact ⟨_, aux L hl, aux R hr⟩

end EG.Prep
