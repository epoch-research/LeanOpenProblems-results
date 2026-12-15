import Submission.Alteration

/-!
Constant-factor conversion from four-distinct-freeness to Sidonicity.
The key observation is that, in a weak Sidon set, every middle value is the
center of at most one nontrivial 3-term progression.  Hence there are at
most as many progression edges as vertices, and finite alteration at
probability 1/2 loses only a constant factor.  This does not construct a
large four-distinct-free set or prove Erdős 773.
-/

namespace Erdos773ConstantTransfer

open Erdos773Diagonal

/-- In a four-distinct-free set, equality of two sums of distinct entries
    determines the unordered pair. -/
theorem unordered_distinct_pair_unique (S : Finset ℕ)
    (h4 : FourDistinctFree (S : Set ℕ))
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hac : a ≠ c) (hbd : b ≠ d) (heq : a+c=b+d) :
    (a=b ∧ c=d) ∨ (a=d ∧ c=b) := by
  by_cases hab : a=b
  · left; constructor <;> omega
  by_cases had : a=d
  · right; constructor <;> omega
  have hcb : c≠b := by intro h; apply had; omega
  have hcd : c≠d := by intro h; apply hab; omega
  exact ((h4 a ha c hc b hb d hd hac hab had hcb hcd hbd) heq).elim

/-- The nontrivial 3APs of a weak Sidon set form a 3-uniform hypergraph
    with at most one edge per center, hence at most `S.card` edges. -/
theorem sparse_ap_edges (S : Finset ℕ)
    (h4 : FourDistinctFree (S : Set ℕ)) :
    ∃ E : Finset (Finset {x // x ∈ S}),
      (∀ e ∈ E, e.card=3) ∧ E.card ≤ S.card ∧
      (∀ a b c : {x // x ∈ S}, a≠b → b≠c → a≠c →
        a.val+c.val=b.val+b.val → ({a,b,c} : Finset {x // x ∈ S}) ∈ E) := by
  classical
  let α := {x // x ∈ S}
  let P : Finset α := Finset.univ.filter fun b =>
    ∃ a c : α, a≠b ∧ c≠b ∧ a≠c ∧ a.val+c.val=b.val+b.val
  have hwit (b : {x // x ∈ P}) :
      ∃ a c : α, a≠b.val ∧ c≠b.val ∧ a≠c ∧ a.val+c.val=b.val.val+b.val.val := by
    exact (Finset.mem_filter.mp b.property).2
  let left (b : {x // x ∈ P}) : α := Classical.choose (hwit b)
  let right (b : {x // x ∈ P}) : α := Classical.choose (Classical.choose_spec (hwit b))
  have hprop (b : {x // x ∈ P}) :
      left b≠b.val ∧ right b≠b.val ∧ left b≠right b ∧
        (left b).val+(right b).val=b.val.val+b.val.val :=
    Classical.choose_spec (Classical.choose_spec (hwit b))
  let E : Finset (Finset α) := P.attach.image fun b => {left b, b.val, right b}
  have h3 : ∀ e ∈ E, e.card=3 := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    have h := hprop b
    simp [h.1,h.2.2.1,Ne.symm h.2.1]
  have hcard : E.card ≤ S.card := by
    calc
      E.card ≤ P.attach.card := Finset.card_image_le
      _ = P.card := Finset.card_attach
      _ ≤ Fintype.card α := Finset.card_le_univ P
      _ = S.card := by simp [α]
  refine ⟨E,h3,hcard,?_⟩
  intro a b c hab hbc hac heq
  have hbP : b ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a,c,hab,hbc.symm,hac,heq⟩
  let b' : {x // x ∈ P} := ⟨b,hbP⟩
  have hh := hprop b'
  have heq' : (left b').val+(right b').val=a.val+c.val := by
    rw [hh.2.2.2, heq]
  have hne1 : (left b').val≠(right b').val := by
    intro h
    exact hh.2.2.1 (Subtype.ext h)
  have hne2 : a.val≠c.val := by intro h; exact hac (Subtype.ext h)
  rcases unordered_distinct_pair_unique S h4
      (left b').property a.property (right b').property c.property hne1 hne2 heq' with h | h
  · have hl : left b'=a := Subtype.ext h.1
    have hr : right b'=c := Subtype.ext h.2
    apply Finset.mem_image.mpr
    refine ⟨b',Finset.mem_attach P b',?_⟩
    simp [hl,hr,b']
  · have hl : left b'=c := Subtype.ext h.1
    have hr : right b'=a := Subtype.ext h.2
    apply Finset.mem_image.mpr
    refine ⟨b',Finset.mem_attach P b',?_⟩
    ext x
    simp [hl,hr,b',or_comm,or_left_comm]

/-- Every four-distinct-free finite set of natural numbers contains a Sidon
    subset of size at least three eighths of its cardinality. -/
theorem fourfree_to_sidon_constant (S : Finset ℕ)
    (h4 : FourDistinctFree (S : Set ℕ)) :
    ∃ T : Finset ℕ, T ⊆ S ∧ IsSidon (T : Set ℕ) ∧ 3*S.card ≤ 8*T.card := by
  classical
  let α := {x // x ∈ S}
  obtain ⟨E,hE3,hEcard,hcover⟩ := sparse_ap_edges S h4
  obtain ⟨I,havoid,_havoid4,hscore⟩ :=
    Erdos773Alteration.alteration_three_four (α := α) 2 (by decide) E ∅ hE3 (by simp)
  let T : Finset ℕ := I.image Subtype.val
  have hTcard : T.card=I.card := by
    dsimp [T]
    exact Finset.card_image_of_injective I Subtype.val_injective
  have hTsub : T ⊆ S := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    exact x.property
  have hT4 : FourDistinctFree (T : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact h4 a (hTsub ha) b (hTsub hb) c (hTsub hc) d (hTsub hd)
  have hT3 : ThreeAPFree (T : Set ℕ) := by
    intro a ha b hb c hc heq
    obtain ⟨aa,haa,hae⟩ := Finset.mem_image.mp ha
    obtain ⟨bb,hbb,hbe⟩ := Finset.mem_image.mp hb
    obtain ⟨cc,hcc,hce⟩ := Finset.mem_image.mp hc
    by_cases hab : a=b
    · exact hab
    have hbc : b≠c := by intro h; apply hab; omega
    have hac : a≠c := by intro h; apply hab; omega
    have hab' : aa≠bb := by intro h; apply hab; simpa [← hae,← hbe] using congrArg Subtype.val h
    have hbc' : bb≠cc := by intro h; apply hbc; simpa [← hbe,← hce] using congrArg Subtype.val h
    have hac' : aa≠cc := by intro h; apply hac; simpa [← hae,← hce] using congrArg Subtype.val h
    have heq' : aa.val+cc.val=bb.val+bb.val := by simpa [hae,hbe,hce] using heq
    have hedge : ({aa,bb,cc} : Finset α) ∈ E := hcover aa bb cc hab' hbc' hac' heq'
    have hsubset : ({aa,bb,cc} : Finset α) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haa
      · exact hbb
      · exact hcc
    exact (havoid _ hedge hsubset).elim
  have hcardq : (E.card : ℚ) ≤ S.card := by exact_mod_cast hEcard
  have hscore' : (3 : ℚ)*S.card ≤ 8*I.card := by
    have hα : Fintype.card α=S.card := by simp [α]
    rw [hα] at hscore
    norm_num at hscore
    linarith
  have hcardn : 3*S.card ≤ 8*I.card := by exact_mod_cast hscore'
  exact ⟨T,hTsub,sidon_of_fourDistinctFree_threeAPFree hT4 hT3,by simpa [hTcard] using hcardn⟩

/-- The two finite extremal functions differ by at most the explicit
    absolute factor `8/3`, for every finite ambient set. -/
theorem maxFourDistinctFree_le_sidon_constant (S : Finset ℕ) :
    3*maxFourDistinctFreeCard S ≤ 8*Finset.maxSidonSubsetCard S := by
  classical
  let P := S.powerset.filter fun T : Finset ℕ => FourDistinctFree (T : Set ℕ)
  have he : (∅ : Finset ℕ) ∈ P := by dsimp [P, FourDistinctFree]; simp
  obtain ⟨U,hUP,hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅,he⟩ Finset.card
  have hsub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hUP).1
  have h4 : FourDistinctFree (U : Set ℕ) := (Finset.mem_filter.mp hUP).2
  obtain ⟨T,hTU,hTsid,hcard⟩ := fourfree_to_sidon_constant U h4
  have hTmax : T.card ≤ Finset.maxSidonSubsetCard S := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTU.trans hsub),hTsid⟩
  have hmax' : maxFourDistinctFreeCard S = U.card := by
    change P.sup Finset.card = U.card
    exact hmax
  rw [hmax']
  exact hcard.trans (Nat.mul_le_mul_left 8 hTmax)

/-- The constant-factor transfer in the root formulation used for the
    Sidon-squares problem.  The square map is injective on natural roots. -/
theorem roots_fourfree_to_sidon_constant (A : Finset ℕ)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a^2+b^2≠c^2+d^2) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      IsSidon (((B.image (fun n : ℕ => n^2)) : Finset ℕ) : Set ℕ) ∧
      3*A.card ≤ 8*B.card := by
  classical
  let sq : ℕ → ℕ := fun n => n^2
  let S := A.image sq
  have hinj : Function.Injective sq := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  have hS4 : FourDistinctFree (S : Set ℕ) := by
    intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw heq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    have hab : a≠b := by intro h; exact hxy (congrArg sq h)
    have hac : a≠c := by intro h; exact hxz (congrArg sq h)
    have had : a≠d := by intro h; exact hxw (congrArg sq h)
    have hbc : b≠c := by intro h; exact hyz (congrArg sq h)
    have hbd : b≠d := by intro h; exact hyw (congrArg sq h)
    have hcd : c≠d := by intro h; exact hzw (congrArg sq h)
    exact (hroot a ha b hb c hc d hd hab hac had hbc hbd hcd) heq
  obtain ⟨T,hTS,hTsid,hTcard⟩ := fourfree_to_sidon_constant S hS4
  let B : Finset ℕ := A.filter fun n => sq n ∈ T
  have hBT : B.image sq = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp (hTS hy)
      apply Finset.mem_image.mpr
      refine ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,hxy⟩
      simpa [hxy] using hy
  have hScard : S.card=A.card := Finset.card_image_of_injective A hinj
  have hBcard : T.card=B.card := by
    rw [← hBT, Finset.card_image_of_injective B hinj]
  refine ⟨B,Finset.filter_subset _ _,?_,?_⟩
  · simpa [sq,hBT] using hTsid
  · simpa [hScard,hBcard] using hTcard

end Erdos773ConstantTransfer
