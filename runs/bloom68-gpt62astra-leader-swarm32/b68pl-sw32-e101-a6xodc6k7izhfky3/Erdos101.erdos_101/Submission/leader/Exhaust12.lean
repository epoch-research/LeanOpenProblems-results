import FormalConjecturesUtil

/-! One minimum-degree core of each finite window, exhausting every fixed
well-supported label in the limit. A global density-only pruning estimate
would not suffice for the eventual presence of an individually specified
label. The second charge below uses pair-linearity to control every link of
that individual, uniformly over arbitrary optimizing subsets of the host. -/
namespace Erdos101.Exhaust12
open Finset

variable {E L : Type*} [DecidableEq L] [DecidableEq E]
variable (A : E→Finset L)

def induced (O : Finset E) (V : Finset L) := O.filter fun e=>A e ⊆ V
def star (O : Finset E) (l : L) := O.filter fun e=>l∈A e
def degree (O : Finset E) (l : L) := (star A O l).card
noncomputable def score (O : Finset E) (k : ℕ) (C : Finset L) : ℤ :=
  (induced A O C).card - (k:ℤ)*C.card

/-- Integer energy makes removal give minimum-degree, addition enforce
the individual retention certificate, and comparison with the ambient
catalog give the small exceptional mass. -/
structure Core (O : Finset E) (V : Finset L) (k : ℕ) where
  sites : Finset L
  sub : sites⊆V
  opt : ∀ B⊆V, score A O k B ≤ score A O k sites

omit [DecidableEq E] in
theorem exists_core (O : Finset E) (V : Finset L) (k : ℕ) : Nonempty (Core A O V k) := by
  classical
  obtain ⟨C,hC,hh⟩ := V.powerset.exists_max_image (score A O k) ⟨V,by simp⟩
  exact ⟨⟨C,Finset.mem_powerset.mp hC,fun B h => hh B (Finset.mem_powerset.mpr h)⟩⟩

variable {A}
namespace Core
variable {O : Finset E} {V : Finset L} {k : ℕ} (C : Core A O V k)

abbrev marks := induced A O C.sites
abbrev loss := O \ C.marks

theorem lost : C.loss.card ≤ (O \ induced A O V).card + k*V.card := by
  have h := C.opt V (Finset.Subset.rfl)
  unfold score at h
  change (O \ induced A O C.sites).card ≤ (O \ induced A O V).card + k*V.card
  have hc : induced A O C.sites ⊆ O := Finset.filter_subset _ _
  have hV : induced A O V ⊆ O := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hc,Finset.card_sdiff_of_subset hV]
  have c := Finset.card_le_card hc
  have t := Finset.card_le_card hV
  change (induced A O C.sites).card≤O.card at c
  change (induced A O V).card≤O.card at t
  zify at h ⊢
  push_cast [Nat.cast_sub c,Nat.cast_sub t] at *
  nlinarith only [h,Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg C.sites.card)]

theorem min_degree {l : L} (hl : l∈C.sites) : k ≤ degree A C.marks l := by
  have h := C.opt (C.sites.erase l) ((Finset.erase_subset _ _).trans C.sub)
  have eq : induced A O (C.sites.erase l) = C.marks \ star A C.marks l := by
    ext e; simp only [induced,Finset.mem_filter,star,Finset.mem_sdiff]; constructor
    · rintro ⟨he,hs⟩; have hs1 : A e⊆C.sites := hs.trans (Finset.erase_subset _ _)
      exact ⟨⟨he,hs1⟩,fun q => (Finset.mem_erase.mp (hs q.2)).1 rfl⟩
    · rintro ⟨⟨he,hs⟩,no⟩; refine ⟨he,?_⟩; intro p hp
      exact Finset.mem_erase.mpr ⟨fun eq => no ⟨⟨he,hs⟩,eq ▸ hp⟩,hs hp⟩
  have ht : star A C.marks l ⊆ C.marks := Finset.filter_subset _ _
  have hl1 : 1≤C.sites.card := Finset.card_pos.mpr ⟨l,hl⟩
  simp only [score,eq,Finset.card_sdiff_of_subset ht,Finset.card_erase_of_mem hl,
    Nat.cast_sub (Finset.card_le_card ht),Nat.cast_sub hl1,Nat.cast_one] at h
  change k≤(star A C.marks l).card; zify
  change (↑C.marks.card-↑(star A C.marks l).card) - (k:ℤ)*(C.sites.card-1) ≤ ↑C.marks.card-k*C.sites.card at h
  nlinarith

/-- A site outside the optimizing set cannot support more than k distinct
marks whose other labels are all already in it. -/
theorem insert_bound {l : L} (hv : l∈V) (hn : l∉C.sites) :
    (induced A O (insert l C.sites) \ C.marks).card≤k := by
  have h := C.opt (insert l C.sites) (Finset.insert_subset hv C.sub)
  have sub : C.marks ⊆ induced A O (insert l C.sites) := by
    rintro e he; obtain ⟨a,b⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨a,b.trans (Finset.subset_insert _ _)⟩
  rw [Finset.card_sdiff_of_subset sub]
  rw [score, score, Finset.card_insert_of_notMem hn, Nat.cast_add,Nat.cast_one] at h
  zify; push_cast [Nat.cast_sub (Finset.card_le_card sub)]; change _ ≤ (k:ℤ); nlinarith

def excluded (a : ℕ) := (O.biUnion A).filter (fun l=>l∉C.sites ∧ a≤degree A O l)

omit [DecidableEq E] in
private theorem incident_sum (F : Finset E) (U : Finset L) (m : ℕ) (cap : ∀ e∈F,(A e).card ≤ m) :
    ∑p∈U,degree A F p ≤ m*F.card := by
  simp only [degree,star,Finset.card_filter]
  rw [Finset.sum_comm]
  rw [show m*F.card=∑_e∈F,m from by simp [Nat.mul_comm]]
  apply Finset.sum_le_sum; intro e he
  rw [←Finset.card_filter]
  exact (Finset.card_le_card (show U.filter (·∈A e) ⊆ A e from fun _ h=> (Finset.mem_filter.mp h).2)).trans (cap e he)

theorem excluded_bound {m : ℕ} (cap : ∀ e∈O,(A e).card ≤ m) (a : ℕ) :
    a*(C.excluded a).card ≤ m*((O \ induced A O V).card + k*V.card) := by
  have eq (l) (hl : l∈C.excluded a) : degree A O l=degree A C.loss l := by
    apply congrArg Finset.card; ext e
    constructor
    · intro he
      obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he,fun h => ((Finset.mem_filter.mp hl).2.1) ((Finset.mem_filter.mp h).2 hy)⟩,hy⟩
    · intro h; obtain ⟨h,g⟩ := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,g⟩
  calc a*(C.excluded a).card = ∑_p∈C.excluded a,a := by simp [Nat.mul_comm]
       _ ≤ ∑p∈C.excluded a,degree A C.loss p := Finset.sum_le_sum fun p hp => eq p hp ▸ (Finset.mem_filter.mp hp).2.2
       _ ≤ m*C.loss.card := incident_sum C.loss _ m fun e h=>cap e (Finset.mem_sdiff.mp h).1
       _ ≤ _ := Nat.mul_le_mul_left _ C.lost

/-- Each *other* excluded partner can spoil at most one witness at a fixed
query label. Thus this estimate is simultaneous for arbitrary labels, and
not merely an average loss among high-frequency labels. -/
theorem high_links {l : L} (hv : l∈V) (hn : l∉C.sites) (S : Finset E) (sO : S⊆O) (a : ℕ)
    (ss : ∀e∈S,l∈A e) (freq : ∀e∈S,∀p∈A e,p≠l → a≤degree A O p)
    (pair : ∀⦃e f⦄,e∈O→f∈O → ∀p,p≠l → l∈A e → p∈A e → l∈A f → p∈A f → e=f) :
    S.card ≤ k + (C.excluded a).card := by
  classical
  let G := S.filter (fun e=>A e⊆insert l C.sites)
  let B := S \ G
  have sub : G⊆induced A O (insert l C.sites) \ C.marks := by
    intro e he; obtain ⟨h,w⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨sO h,w⟩,fun hr=>hn ((Finset.mem_filter.mp hr).2 (ss e h))⟩
  have cert (e : B) : ∃ p : C.excluded a,p.val ≠ l ∧ p.val∈A e := by
    obtain ⟨he,no⟩ := Finset.mem_sdiff.mp e.2
    have fail : ¬ A e⊆insert l C.sites := fun h=>no (Finset.mem_filter.mpr ⟨he,h⟩)
    obtain ⟨p,hp,hn⟩ := Finset.not_subset.mp fail
    have h : p ≠ l ∧ p∉C.sites := by simpa only [Finset.mem_insert,not_or] using hn
    refine ⟨⟨p,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,sO he,hp⟩,h.2,freq _ he p hp h.1⟩⟩,h.1,hp⟩
  choose p hp using cert
  have key : Function.Injective p := by
    intro e f h; have he := (Finset.mem_sdiff.mp e.2).1; have hf := (Finset.mem_sdiff.mp f.2).1
    exact Subtype.ext (pair (sO he) (sO hf) (p e) (hp e).1 (ss _ he) (hp e).2 (ss _ hf) (by rw [h]; exact (hp f).2))
  have hB : B.card ≤ (C.excluded a).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ key
  have hG := (Finset.card_le_card sub).trans (C.insert_bound hv hn)
  rw [show B.card=S.card-G.card from Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hB
  omega

/-- Finite retention certificate for the *same* k-core, for every query
label with enough all-frequent witnesses, using only quadratic error and
linear catalog bounds. -/
theorem retain {l : L} (hv : l∈V) (S : Finset E) (sO : S⊆O) (a m : ℕ) (cap : ∀e∈O,(A e).card ≤ m)
    (ss : ∀e∈S,l∈A e) (freq : ∀e∈S,∀p∈A e,p≠l → a≤degree A O p)
    (pair : ∀⦃e f⦄,e∈O→f∈O → ∀p,p≠l → l∈A e → p∈A e → l∈A f → p∈A f → e=f)
    (gap : a*k+m*((O \ induced A O V).card + k*V.card)<a*S.card) : l∈C.sites := by
  by_contra hn
  have h := Nat.mul_le_mul_left a (C.high_links hv hn S sO a ss freq pair)
  rw [Nat.mul_add] at h
  exact gap.not_ge (h.trans <| Nat.add_le_add_left (C.excluded_bound cap _) _)

end Core
end Erdos101.Exhaust12
