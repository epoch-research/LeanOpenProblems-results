import Submission.Defs

/-! # Pasting many regular and exceptional words by sparse random bit flips. -/

namespace E138.SpliceAux
open Finset
open scoped BigOperators

/-- All tags queried by a word. -/
def tags {α τ : Type*} [Fintype τ] [DecidableEq α] (lab : τ → α) : Finset α :=
  univ.image lab

/-- The tags queried at slots whose baseline bit is opposite `c`. -/
def opposite {α τ : Type*} [Fintype τ] [DecidableEq α] (lab : τ → α) (bit : τ → Bool)
    (c : Bool) : Finset α := (univ.filter fun t => bit t ≠ c).image lab

private lemma cylinder {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (allowed : α → Finset β) (s : Finset α) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {L : ℕ} (hl : L ≤ s.card) (hc : 0 < Fintype.card β)
    (h : ∀ i ∈ s, ((allowed i).card : ℝ) ≤ Fintype.card β * q) :
    ((Fintype.piFinset allowed).card : ℝ) ≤ Fintype.card (α → β) * q^L := by
  classical
  have hc' : 0 < (Fintype.card β : ℝ) := by exact_mod_cast hc
  rw [Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow]
  calc ∏ i, ((allowed i).card : ℝ) ≤
        ∏ i, (Fintype.card β : ℝ) * (if i ∈ s then q else 1) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
          split_ifs with hi
          · exact h i hi
          · simpa using (show ((allowed i).card : ℝ) ≤ Fintype.card β by
              exact_mod_cast (allowed i).card_le_univ)
    _ = (Fintype.card β : ℝ) ^ Fintype.card α * q ^ s.card := by
          rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem s (fun _ => q)]
          simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq' hl) (by positivity)

private def allowed {α τ : Type*} [Fintype τ] [DecidableEq α] {r : ℕ}
    (lab : τ → α) (bit : τ → Bool) (c : Bool) (i : α) : Finset (Fin r) :=
  univ.filter fun u => ∀ t, lab t = i → (bit t ^^ decide (u.val = 0)) = c

private lemma allowed_le {α τ : Type*} [Fintype τ] [DecidableEq α] {r : ℕ} (hr : 2 ≤ r)
    (lab : τ → α) (bit : τ → Bool) (c : Bool) {i : α} (hi : i ∈ tags lab) :
    (allowed (r:=r) lab bit c i).card ≤ r-1 := by
  classical
  obtain ⟨t, _, rfl⟩ := mem_image.mp hi
  have h0 : (0:ℕ)<r := by omega
  have h1 : (1:ℕ)<r := by omega
  let bad : Fin r := if bit t = c then ⟨0, h0⟩ else ⟨1,h1⟩
  have hb : bad ∉ allowed (r:=r) lab bit c (lab t) := by
    intro hx
    have hh := (Finset.mem_filter.mp hx).2 t rfl
    dsimp [bad] at hh
    cases hb' : bit t <;> cases c <;> simp [hb'] at hh
  have hs : allowed (r:=r) lab bit c (lab t) ⊆ univ.erase bad :=
    fun z hz => Finset.mem_erase.mpr ⟨fun he => hb (he ▸ hz), mem_univ _⟩
  simpa [Finset.card_erase_of_mem (Finset.mem_univ bad)] using Finset.card_le_card hs

private lemma allowed_one {α τ : Type*} [Fintype τ] [DecidableEq α] {r : ℕ} (hr : 2 ≤ r)
    (lab : τ → α) (bit : τ → Bool) (c : Bool) {i : α} (hi : i ∈ opposite lab bit c) :
    (allowed (r:=r) lab bit c i).card ≤ 1 := by
  classical
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  have hne : bit t ≠ c := (Finset.mem_filter.mp ht).2
  let zero : Fin r := ⟨0,by omega⟩
  suffices h : allowed (r:=r) lab bit c (lab t) ⊆ {zero} by
    simpa using Finset.card_le_card h
  intro u hu
  have hh := (Finset.mem_filter.mp hu).2 t rfl
  apply mem_singleton.mpr; apply Fin.ext
  change u.val = 0
  by_contra h
  simp [h] at hh
  exact hne hh

private lemma mono_iff {α τ : Type*} [Fintype τ] [Fintype α] [DecidableEq α] {r : ℕ}
    (lab : τ → α) (bit : τ → Bool) (c : Bool) (f : α → Fin r) :
    f ∈ Fintype.piFinset (allowed lab bit c) ↔ ∀ t, (bit t ^^ decide ((f (lab t)).val = 0)) = c := by
  classical
  simp only [Fintype.mem_piFinset, allowed, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h t => h _ t rfl
  · rintro h i t rfl; exact h t

private theorem union_bound {α I : Type*} [Fintype I] [DecidableEq α] {q : ℝ}
    (f : I → Finset α) (h : ∀ i, ((f i).card : ℝ) ≤ q) :
    ((univ.biUnion f).card : ℝ) ≤ Fintype.card I * q := by
  calc ((univ.biUnion f).card : ℝ) ≤ ∑ i, ((f i).card : ℝ) := by
           exact_mod_cast (Finset.card_biUnion_le (s:=univ) (t:=f))
       _ ≤ ∑ _ : I, q := Finset.sum_le_sum (fun i _ => h i)
       _ = _ := by simp

/-- A single sparse perturbation prevents all constant words. In the first family only
    the number of distinct tags matters; the second family is already balanced on tags. -/
theorem exists_color {α τ I J : Type*} [DecidableEq α] [Fintype α] [Fintype τ] [Fintype I] [Fintype J]
    (r L U : ℕ) (hr : 2 ≤ r)
    (labelI : I → τ → α) (bitI : I → τ → Bool) (labelJ : J → τ → α) (bitJ : J → τ → Bool)
    (near : ∀ i, L ≤ (tags (labelI i)).card)
    (far : ∀ j c, U ≤ (opposite (labelJ j) (bitJ j) c).card)
    (budget : 2 * (Fintype.card I : ℝ) * (((r:ℝ) - 1) / r)^L
      + 2 * (Fintype.card J : ℝ) * (1 / (r:ℝ))^U < 1) :
    ∃ flip : α → Bool, (∀ i c, ∃ t, (bitI i t ^^ flip (labelI i t)) ≠ c) ∧
                       (∀ j c, ∃ t, (bitJ j t ^^ flip (labelJ j t)) ≠ c) := by
  classical
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  let total := Fintype.card (α → Fin r)
  have htot : 0 < (total : ℝ) := by simp [total]; positivity
  let fI : I × Bool → Finset (α → Fin r) := fun (i,c) =>
    Fintype.piFinset (allowed (labelI i) (bitI i) c)
  let fJ : J × Bool → Finset (α → Fin r) := fun (j,c) =>
    Fintype.piFinset (allowed (labelJ j) (bitJ j) c)
  have hI : ∀ z, ((fI z).card : ℝ) ≤ total * (((r:ℝ)-1)/r)^L := by
    rintro ⟨i,c⟩
    refine cylinder _ _ _ (div_nonneg (by linarith) hp.le) ((div_le_one hp).2 (by linarith)) (near i)
        (by simp; omega) (fun x hx => ?_)
    rw [Fintype.card_fin]
    have hc := allowed_le hr (labelI i) (bitI i) c hx
    have hh : ((allowed (r:=r) (labelI i) (bitI i) c x).card : ℝ) + 1 ≤ (r:ℝ) := by
      exact_mod_cast (show (allowed (r:=r) (labelI i) (bitI i) c x).card + 1 ≤ r by omega)
    rw [mul_div_cancel₀ _ hp.ne']
    linarith
  have hJ : ∀ z, ((fJ z).card : ℝ) ≤ total * (1/(r:ℝ))^U := by
    rintro ⟨j,c⟩
    refine cylinder _ _ _ (by positivity) ((div_le_one hp).2 (by linarith)) (far j c)
        (by simp; omega) (fun x hx => ?_)
    rw [Fintype.card_fin, mul_one_div, div_self hp.ne']
    exact_mod_cast allowed_one hr (labelJ j) (bitJ j) c hx
  let bad := (univ.biUnion fI) ∪ (univ.biUnion fJ)
  have b1 := union_bound fI hI
  have b2 := union_bound fJ hJ
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at b1 b2
  have hb : bad.card < total := by
    have hsum : (bad.card : ℝ) ≤ ((univ.biUnion fI).card : ℝ) + ((univ.biUnion fJ).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have : (bad.card : ℝ) < (total : ℝ) := by
      linarith only [hsum, b1,b2, (mul_lt_mul_of_pos_left budget htot)]
    exact_mod_cast this
  have hne : ¬(Finset.univ ⊆ bad) := fun hh => by
    have := Finset.card_le_card hh
    simp [total] at hb this
    omega
  obtain ⟨F,hF⟩ := Finset.sdiff_nonempty.mpr hne
  have hF' := (Finset.mem_sdiff.mp hF).2
  refine ⟨fun i => decide ((F i).val = 0), ?_, ?_⟩
  · intro i c
    by_contra! hm
    apply hF'
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨(i,c), Finset.mem_univ _, (mono_iff _ _ _ _).2 hm⟩
  · intro j c
    by_contra! hm
    apply hF'
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(j,c), Finset.mem_univ _, (mono_iff _ _ _ _).2 hm⟩

end E138.SpliceAux

namespace E138
open Finset

private lemma subset_card_le_two {α τ : Type*} [Fintype τ] [DecidableEq α]
    (s : Finset τ) (f : τ → α) (hf : ∀ y, (univ.filter fun t => f t = y).card ≤ 2) :
    s.card ≤ (s.image f).card * 2 := by
  classical
  by_contra! h
  obtain ⟨y,_,hh⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun x hx => Finset.mem_image_of_mem f hx) h
  have : (s.filter fun t => f t = y).card ≤ (univ.filter fun t => f t = y).card :=
    card_le_card (fun t ht => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp ht).2⟩)
  have := hf y
  omega

/-- Given regular words with balanced baseline bits and exceptional words with
    few templates, a single table of bit flips avoids every monochromatic word. -/
theorem splice {α : Type*} [DecidableEq α] {k s : ℕ} (hs : 2 ≤ s)
    (G E : Finset ((Fin k → Bool) × (Fin k → α)))
    (mult : ∀ w ∈ G ∪ E, ∀ x, (Finset.univ.filter (fun t : Fin k => w.2 t = x)).card ≤ 2)
    (bal : ∀ w ∈ G, Balanced w.1)
    (budget : 2*(G.card:ℝ)*(1/(s:ℝ))^(k/16) + 2*(E.card:ℝ)*(1-1/(s:ℝ))^(k/2) < 1) :
    ∃ flip : α → Bool, ∀ w ∈ G ∪ E, ∀ c : Bool, ∃ t, (w.1 t ^^ flip (w.2 t)) ≠ c := by
  classical
  let S : Finset α := (G ∪ E).biUnion fun w => univ.image w.2
  have supp (w) (hw : w ∈ G ∪ E) (t : Fin k) : w.2 t ∈ S :=
    mem_biUnion.mpr ⟨w,hw,mem_image_of_mem _ (mem_univ t)⟩
  let word' (w) (hw : w ∈ G ∪ E) (t : Fin k) : S := ⟨w.2 t, supp w hw t⟩
  have mult' (w) (hw : w ∈ G ∪ E) (x : S) :
      (univ.filter (fun t => word' w hw t = x)).card ≤ 2 := by
    simpa [word', Subtype.ext_iff] using mult w hw x.val
  let near (w : E) := word' w.val (mem_union_right _ w.property)
  let far (w : G) := word' w.val (mem_union_left _ w.property)
  have hN (w : E) : k/2 ≤ (SpliceAux.tags (near w)).card := by
    have hh := subset_card_le_two univ (near w) (mult' _ (mem_union_right _ w.property))
    simp only [card_univ,Fintype.card_fin] at hh
    have hh' : k ≤ (SpliceAux.tags (near w)).card * 2 := by simpa only [SpliceAux.tags] using hh
    omega
  have hF (w : G) (c : Bool) : k/16 ≤ (SpliceAux.opposite (far w) w.val.1 c).card := by
    have hh := subset_card_le_two (univ.filter fun t => w.val.1 t ≠ c) (far w) (mult' _ (mem_union_left _ w.property))
    have hcount := bal w.val w.property (!c)
    have he : (univ.filter fun t => w.val.1 t = !c) = (univ.filter fun t => w.val.1 t ≠ c) := by
      ext t; cases hh' : w.val.1 t <;> cases c <;> simp [hh']
    rw [he] at hcount
    have hh' : (univ.filter fun t => w.val.1 t ≠ c).card ≤ (SpliceAux.opposite (far w) w.val.1 c).card * 2 := by
      simpa only [SpliceAux.opposite] using hh
    omega
  have hbud : 2*(Fintype.card E : ℝ)*(((s:ℝ)-1)/s)^(k/2) +
      2*(Fintype.card G : ℝ)*(1/(s:ℝ))^(k/16) < 1 := by
    have hp : (s:ℝ) ≠ 0 := by norm_cast; omega
    rw [sub_div, div_self hp, add_comm]
    simpa using budget
  obtain ⟨flip,hg,hh⟩ := SpliceAux.exists_color s (k/2) (k/16) hs near (fun w => w.val.1)
    far (fun w => w.val.1) hN hF hbud
  let lifted (x : α) : Bool := if hx : x ∈ S then flip ⟨x,hx⟩ else false
  refine ⟨lifted, ?_⟩
  rintro w hw c
  rcases mem_union.mp hw with hwG | hwE
  · obtain ⟨t,ht⟩ := hh ⟨w,hwG⟩ c
    exact ⟨t, by simpa [lifted, supp w hw t, far, word'] using ht⟩
  · obtain ⟨t,ht⟩ := hg ⟨w,hwE⟩ c
    exact ⟨t, by simpa [lifted, supp w hw t, near, word'] using ht⟩

end E138
