import Submission.E66ProfileRows

/-! Canonical raw sector of a real two-snapshot chart, including both
shifted sets, every extra read on both sides, and a guard for the wide tag. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66Cohort E66CarryProduct E66PrimeChart Finset
open scoped Classical

structure Atlas where
  P : SitePlan
  l : ℕ
  r : ℕ

namespace Atlas
variable (A : Atlas)

def lg (s : ℕ) := 2*(A.P.layout s).half
def topBits := max (A.lg A.l) (A.lg A.r)

def tagBits := max (A.P.tagMod A.l).log2 (A.P.tagMod A.r).log2
def M := 2^A.tagBits
theorem Mpos : 0<A.M := pow_pos (by decide) _

def safe (u : Slot) := A.tagBits ≤ u.start ∧ ∀ v∈A.P.extra A.l ∪ A.P.extra A.r, ∀ j, u.contains j → ¬v.contains j

def stable := ((A.P.layout A.l).links ∩ (A.P.layout A.r).links).filter fun e =>
  e∉A.P.active A.l ∧ e∉A.P.active A.r ∧ A.safe e.xs ∧ A.safe e.ys

def ends (e : Link) : Bool → Slot | false => e.xs | true => e.ys

def port (p : A.stable × Bool) := ends p.1.val p.2
def slots := univ.image A.port
def raw := rawBits A.topBits A.slots

theorem stable_left {e : Link} (h : e∈A.stable) : e∈(A.P.layout A.l).links := (mem_inter.mp (mem_filter.mp h).1).1
theorem stable_right {e : Link} (h : e∈A.stable) : e∈(A.P.layout A.r).links := (mem_inter.mp (mem_filter.mp h).1).2
theorem port_mem (p : A.stable × Bool) : A.port p∈A.slots := mem_image_of_mem _ (mem_univ _)

theorem port_in {L : Layout} (hL : A.stable ⊆ L.links) (p : A.stable × Bool) : A.port p∈L.slots := by
  obtain ⟨⟨e,he⟩,b⟩ := p
  cases b
  · exact mem_union_left _ (mem_image_of_mem _ (hL he))
  · exact mem_union_right _ (mem_image_of_mem _ (hL he))

theorem slots_in {L : Layout} (hL : A.stable ⊆ L.links) : A.slots ⊆ L.slots := by
  intro u hu; obtain ⟨p,_,rfl⟩ := mem_image.mp hu; exact A.port_in hL p

theorem safe_slot {u : Slot} (hu : u∈A.slots) : A.safe u := by
  obtain ⟨⟨⟨e,he⟩,b⟩,_,rfl⟩ := mem_image.mp hu
  have H := (mem_filter.mp he).2.2.2
  cases b; exacts [H.1,H.2]

theorem disjoint_raw {L : Layout} (R : L.Regular) (hs : A.stable ⊆ L.links)
    {e : Link} (he : e∈L.links) (hn : e∉A.stable) (b : Bool) : ∀ j, (ends e b).contains j → ∀ u∈A.slots, ¬u.contains j := by
  intro j hj u hu hit
  obtain ⟨⟨⟨f,hf⟩,v⟩,_,rfl⟩ := mem_image.mp hu
  have h₁ : ends e b ∈ L.slots := by cases b; exacts [mem_union_left _ (mem_image_of_mem _ he),mem_union_right _ (mem_image_of_mem _ he)]
  have h₂ := A.port_in hs (⟨f,hf⟩,v)
  have ht := R.slots_tiling
  have eq := (ht.2 j (Nat.zero_le _) (hj.2.trans_le (ht.1 _ h₁).2.2)).unique ⟨h₁,hj⟩ ⟨h₂,hit⟩
  have a₁ : e.xs∈L.xslots := mem_image_of_mem _ he
  have a₂ : e.ys∈L.yslots := mem_image_of_mem _ he
  have b₁ : f.xs∈L.xslots := mem_image_of_mem _ (hs hf)
  have b₂ : f.ys∈L.yslots := mem_image_of_mem _ (hs hf)
  cases b <;> cases v
  · exact hn ((R.xmono he (hs hf) eq) ▸ hf)
  · change e.xs=f.ys at eq; exact disjoint_left.mp R.disjoint_slots a₁ (eq ▸ b₂)
  · change e.ys=f.xs at eq; exact disjoint_left.mp R.disjoint_slots b₁ (eq ▸ a₂)
  · exact hn ((R.ymono he (hs hf) eq) ▸ hf)

theorem port_injective (R : (A.P.layout A.l).Regular) : Function.Injective A.port := by
  rintro ⟨⟨e,he⟩,b⟩ ⟨⟨f,hf⟩,v⟩ eq
  have hL := A.stable_left he; have hF := A.stable_left hf
  cases b <;> cases v
  · exact Prod.ext (Subtype.ext (R.xmono hL hF eq)) rfl
  · change e.xs=f.ys at eq; exact False.elim (disjoint_left.mp R.disjoint_slots (mem_image_of_mem _ hL) (eq ▸ mem_image_of_mem _ hF))
  · change e.ys=f.xs at eq; exact False.elim (disjoint_left.mp R.disjoint_slots (mem_image_of_mem _ hF) (eq ▸ mem_image_of_mem _ hL))
  · exact Prod.ext (Subtype.ext (R.ymono hL hF eq)) rfl

/-- Recover every digit in a non-stable actual link, not just in the
common tiling. This works across splits, promotions, and in the period gap. -/
theorem raw_values {L : Layout} (R : L.Regular) (hs : A.stable ⊆ L.links)
    {e : Link} (he : e∈L.links) (hn : e∉A.stable) {a c : ℕ} (h : Off A.slots a c) :
    e.xs.value a=e.xs.value c ∧ e.ys.value a=e.ys.value c :=
  ⟨h.value _ (A.disjoint_raw R hs he hn false),h.value _ (A.disjoint_raw R hs he hn true)⟩

theorem extra_eq {a c : ℕ} (h : Off A.slots a c) {v : Slot} (hv : v∈A.P.extra A.l ∪ A.P.extra A.r) : v.value a=v.value c :=
  h.value _ (fun j hj _ hu hit => (A.safe_slot hu).2 v hv j hit hj)

theorem wide_eq {a c : ℕ} (h : Off A.slots a c) : a%A.M=c%A.M := h.mod (fun _ hu => (A.safe_slot hu).1)

theorem idx_eq {a c s : ℕ} (h : Off A.slots a c) (reg : (A.P.layout s).Regular) (hs : A.stable ⊆ (A.P.layout s).links) : A.P.idx s a=A.P.idx s c :=
  h.div (i:=2*(A.P.layout s).half) (fun u hu => (reg.slots_tiling.1 u (A.slots_in hs hu)).2.2)

theorem tiling (reg : (A.P.layout A.l).Regular) : Layout.IsTiling (tiles A.topBits A.slots) 0 A.topBits :=
  tiling_tiles reg.slots_tiling (A.slots_in (fun _ => A.stable_left)) (le_max_left ..)

theorem own_boundaries {s : ℕ} (hs : A.stable ⊆ (A.P.layout s).links) (hh : A.lg s≤A.topBits)
    (rl : (A.P.layout A.l).Regular) (reg : (A.P.layout s).Regular) {u : Slot} (hu : u∈(A.P.layout s).slots) :
    u.start∈boundaries (tiles A.topBits A.slots) A.topBits ∧ u.stop∈boundaries (tiles A.topBits A.slots) A.topBits := by
  have h := in_tiling_cut reg.slots_tiling (A.slots_in hs) hu
  have hstop := ((reg.slots_tiling.1 u hu).2.2).trans hh
  exact ⟨tile_boundary (A.tiling rl) ((Nat.le_add_right ..).trans hstop) (fun i hi => (h i hi).1),
    tile_boundary (A.tiling rl) hstop (fun i hi => (h i hi).2)⟩

end Atlas
end E66ProfilePhysical
