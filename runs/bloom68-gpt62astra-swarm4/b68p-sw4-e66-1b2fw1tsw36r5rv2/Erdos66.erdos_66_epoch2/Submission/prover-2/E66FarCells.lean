import Submission.E66FarTail
import Submission.E66Medium

/-! # Actual address cells for raw-count estimates

Reindex the right-address fibers of a deterministic set of pairs as a single far batch.
Empty cells cost zero, so the raw cap of one old row is its **actual degree** times the
cell cap. The central part needs no independence at all: a direct fiber count works
also when old and new read the very same row.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Far Finset
namespace E66FarGlobal
attribute [local instance low] Classical.propDecidable

abbrev Deletion := Address → Address → Finset Link

/-- Only a change of index type for `Batch.kinds`; there is no enumeration of old eras. -/
def addrCode : Address ≃ ℕ := ((Equiv.refl ℕ).prodCongr Nat.pairEquiv).trans Nat.pairEquiv

/-- One piece for each *represented right address*, not one piece for each old era. -/
def cellBatch (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Deletion) (B : ℕ) : Batch where
  kinds := (rights P n S).image addrCode
  piece i := S.filter fun a ↦ P.addr (n-a) = addrCode.symm i
  del d i := del d (addrCode.symm i)
  limit d i := C_B P n S B d (addrCode.symm i)

variable {P : SitePlan} {n B M : ℕ} {S : Finset ℕ} {del : Deletion}

@[simp] theorem cellBatch_sites : (cellBatch P n S del B).sites = S := by
  ext a
  constructor
  · intro h
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp h
    exact (mem_filter.mp ha).1
  · intro ha
    refine mem_biUnion.mpr ⟨addrCode (P.addr (n-a)),mem_image_of_mem _ (mem_image_of_mem _ ha),?_⟩
    exact mem_filter.mpr ⟨ha,(addrCode.symm_apply_apply _).symm⟩

@[simp] theorem cellBatch_old : (cellBatch P n S del B).old P = lefts P S := by
  simp only [Batch.old,cellBatch_sites,lefts]

@[simp] theorem cellBatch_hubs : (cellBatch P n S del B).hubs P n = rights P n S := by
  simp only [Batch.hubs,cellBatch_sites,rights]

/-- Fixing the whole right table in `Batch.right` reads exactly the one indicated row. -/
theorem cellBatch_right (d e : Address) (y : P.Master) :
    (cellBatch P n S del B).right P n d (addrCode e) y = rightSites P n S d e (y e) := by
  ext a
  simp only [Batch.right,cellBatch,Equiv.symm_apply_apply,mem_filter,P.mem_carrier_shift,rightSites,mem_cell]
  constructor
  · rintro ⟨⟨ha,rfl⟩,hd,hp⟩; exact ⟨⟨ha,hd,rfl⟩,hp⟩
  · rintro ⟨⟨ha,hd,rfl⟩,hp⟩; exact ⟨⟨ha,rfl⟩,hd,hp⟩

theorem cellBatch_geometry (h : Cap P n S del (C_B P n S B)) : (cellBatch P n S del B).Geometry P n := by
  intro d hd i hi y r
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  rw [cellBatch_right]
  simpa only [cellBatch,Equiv.symm_apply_apply] using h d (cellBatch_old ▸ hd) e he r (y e)

theorem cellBatch_units (h : Units P n S del) : (cellBatch P n S del B).Units P := by
  intro i _ a ha
  obtain ⟨hs,he⟩ := mem_filter.mp ha
  change P.DenomsNonzero _ _ (del (P.addr a) (addrCode.symm i) ∩ _)
  simpa only [← he] using h a hs

theorem cellBatch_rowCap (d : Address) : (cellBatch P n S del B).rowCap d = (rowNbr P n S d).card * B := by
  simp only [Batch.rowCap,cellBatch,sum_image addrCode.injective.injOn,Equiv.symm_apply_apply,rowNbr,C_B]
  rw [← sum_const_nat (m := B) (by intros; rfl),sum_filter]

/-- Either end of an actual pool pair satisfies its own realized gate. Restricting the
pool to one deterministic address cell thus costs at most the unpriced cell cap. -/
theorem card_pool_le_addrPairs (h : Cap P n S del (C_B P n S B)) (x : P.Master) :
    (((P.host (P.shift x)).pool n) ∩ S).card ≤ B * (S.image fun a ↦ (P.addr a,P.addr (n-a))).card := by
  let f (a : ℕ) := (P.addr a,P.addr (n-a))
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ ha ↦ mem_image_of_mem _ (mem_inter.mp ha).2)
  rintro ⟨d,e⟩ hde
  obtain ⟨a,ha,he⟩ := mem_image.mp hde
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine (card_le_card ?_).trans ((K_le h (mem_image_of_mem _ ha) (mem_image_of_mem _ ha)
    (x (P.addr a)) (x (P.addr (n-a)))).trans ?_)
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hpool,hS⟩ := mem_inter.mp hz
    obtain ⟨_,_,hl,hr⟩ := mem_filter.mp hpool
    obtain ⟨hl',hr'⟩ := Prod.mk.inj hz'
    have h₁ := (P.mem_carrier_shift x z).mp hl
    have h₂ := (P.mem_carrier_shift x (n-z)).mp hr
    change P.PassAt (P.addr z).1 z (x (P.addr z)) at h₁
    change P.PassAt (P.addr (n-z)).1 (n-z) (x (P.addr (n-z))) at h₂
    rw [hl'] at h₁; rw [hr'] at h₂
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_cell.mpr ⟨hS,hl',hr'⟩,h₂⟩,h₁⟩
  · unfold C_B; split <;> omega

/-- With divisibility a single tag encodes *both* endpoints, as in the near cut. -/
theorem card_central_of_dvd (hm : Monotone P.era) {T : Finset ℕ} (hM : 0 < M)
    (hl : P.tagMod (midEra P n) ∣ M) (ht : ∀ a ∈ central P n, P.era (n-a) ∈ T)
    (hr : ∀ a ∈ central P n, P.tagMod (P.era (n-a)) ∣ M)
    (hQ : ∀ a ∈ central P n, midQ P n ≤ (P.layout (P.era (n-a))).period)
    (hc : Cap P n (central P n) del (C_B P n (central P n) B)) (x : P.Master) :
    (((P.host (P.shift x)).pool n) ∩ central P n).card ≤ B * (T.card * (2*M)) :=
  (card_pool_le_addrPairs hc x).trans (Nat.mul_le_mul_left _ (card_central_addrPairs hm Subset.rfl hM hl ht hr hQ))

/-- No divisibility of the tag pitches. All left central addresses share one macro and
era; each has at most `2*M` neighbors per represented right era. -/
theorem card_central (hm : Monotone P.era) {T : Finset ℕ} (hl : TagOK P M (n/2))
    (ht : ∀ a ∈ central P n, P.era (n-a) ∈ T) (hr : ∀ a ∈ central P n, TagOK P M (n-a))
    (hQ : ∀ a ∈ central P n, (P.layout (P.era a)).period ≤ (P.layout (P.era (n-a))).period)
    (hc : Cap P n (central P n) del (C_B P n (central P n) B)) (x : P.Master) :
    (((P.host (P.shift x)).pool n) ∩ central P n).card ≤ B * ((T.card * (2*M))*M) := by
  let A := central P n
  let U := A.image (fun a ↦ (P.addr a, P.addr (n-a)))
  have hL : (lefts P A).card ≤ M := by
    apply le_trans _ (card_range M).le
    apply card_le_card_of_surjOn (fun i ↦ (midEra P n,midIdx P n,i))
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨_,he,hj⟩ := (mem_central_iff hm).mp ha
    refine ⟨P.tag (midEra P n) a,mem_range.mpr ((Nat.mod_lt _ hl.1).trans_le hl.2),?_⟩
    simp only [SitePlan.addr,addrAt,he,hj]
  have hU : U.card ≤ (T.card*(2*M)) * (lefts P A).card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun z hz ↦ ?_) _ (fun d _ ↦ ?_)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ ha
    · apply le_trans _ (card_rowNbr_le (d := d) (fun a ha _ ↦ ht a ha) (fun a ha _ ↦ hr a ha)
        (fun a ha hd ↦ by rw [← hd]; exact hQ a ha))
      apply card_le_card_of_injOn Prod.snd
      · rintro z hz
        obtain ⟨hzU,hzd⟩ := mem_filter.mp hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hzU
        exact mem_rowNbr.mpr ⟨a,mem_cell.mpr ⟨ha,hzd,rfl⟩⟩
      · exact fun y hy z hz hs ↦ Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) hs
  exact (card_pool_le_addrPairs hc x).trans (Nat.mul_le_mul_left _ (hU.trans (Nat.mul_le_mul_left _ hL)))

end E66FarGlobal
