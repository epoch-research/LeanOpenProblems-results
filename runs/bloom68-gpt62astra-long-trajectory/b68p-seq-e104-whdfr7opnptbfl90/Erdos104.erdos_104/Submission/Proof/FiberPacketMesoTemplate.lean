import Submission.Proof.FiberPacketTemplate
import Submission.Proof.MesoPackTable

/-! # A client on numerical MesoPack children
An input child need not already be pair-linear or have minimum *role*
degree. First choose representatives for its three ordered pair projections
(at most two physical sites per pair), then use the dense-core catalog.
Only the chosen sites need have their nominated pin in the input C-list. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical
namespace Meso

abbrev pairKey (U : MesoPack.Table) (a b : Role) (z : ℂ) := (U.w z a,U.w z b)

private theorem halve (U : MesoPack.Table) (S : Finset ℂ) (sub : S ⊆ U.sites) (a b : Role) (ne : a ≠ b) :
    ∃ R ⊆ S, S.card ≤ 2*R.card ∧ Set.InjOn (pairKey U a b) R := by
  let f := pairKey U a b
  have bound : S.card ≤ 2*(S.image f).card := by
    apply card_le_mul_card_image; intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    apply CrossPower.two_circle_card_le_two ((U.distinct e (sub he)).ne ne) (r := 1) (s := 1)
    intro z hz; obtain ⟨hz,eq⟩ := mem_filter.mp hz
    have eq₁ : U.w z a = U.w e a := congrArg Prod.fst eq
    have eq₂ : U.w z b = U.w e b := congrArg Prod.snd eq
    rw [← eq₁,← eq₂]; exact ⟨U.incident z (sub hz) a,U.incident z (sub hz) b⟩
  obtain ⟨R,hs,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) (S : Set ℂ) (S.image f)
    (by rw [coe_image]; exact Set.surjOn_image ..)
  rw [← eq,card_image_of_injOn inj] at bound; exact ⟨R,hs,bound,inj⟩

/-- Keep at least one eighth of the actual sites and obtain injectivity in
all three pair projections, without any assumptions about other neighbors. -/
theorem simple_restriction (U : MesoPack.Table) (S : Finset ℂ) (hs : S ⊆ U.sites) :
    ∃ R ⊆ S, S.card ≤ 8*R.card ∧ ∀ a b : Role, a ≠ b → Set.InjOn (pairKey U a b) R := by
  obtain ⟨A,hA,la,pa⟩ := halve U S hs 0 1 (by decide)
  obtain ⟨B,hB,lb,pb⟩ := halve U A (hA.trans hs) 0 2 (by decide)
  obtain ⟨R,hR,lr,pr⟩ := halve U B (hB.trans (hA.trans hs)) 1 2 (by decide)
  have p01 := pa.mono (hR.trans hB); have p02 := pb.mono hR
  have rev (a b : Role) (inj : Set.InjOn (pairKey U a b) R) : Set.InjOn (pairKey U b a) R :=
    fun _ hi _ hj eq ↦ inj hi hj (congrArg Prod.swap eq)
  refine ⟨R,hR.trans (hB.trans hA),by omega,?_⟩
  intro a b ne; fin_cases a <;> fin_cases b <;>
    first | exact (ne rfl).elim | exact p01 | exact p02 | exact pr | exact rev _ _ p01 | exact rev _ _ p02 | exact rev _ _ pr

abbrev Vertices (U : MesoPack.Table) (R : Finset ℂ) (r : Role) := ↥(R.image fun z ↦ U.w z r)

abbrev PairSimple (U : MesoPack.Table) (R : Finset ℂ) := ∀ a b : Role, a ≠ b → Set.InjOn (pairKey U a b) R

def slotted (U : MesoPack.Table) (R : Finset ℂ) (h : PairSimple U R) : Template (Vertices U R) R where
  vertex r z := ⟨U.w z.val r,mem_image_of_mem _ z.property⟩
  pair a b ne := fun i j eq ↦ Subtype.ext (h a b ne i.property j.property (congrArg (fun u ↦ (u.1.val,u.2.val)) eq))

def physical (U : MesoPack.Table) (R : Finset ℂ) : Frame (Vertices U R) R := Sum.elim (fun u ↦ u.2.val) Subtype.val

theorem width (U : MesoPack.Table) {R : Finset ℂ} (sub : R ⊆ U.sites) {n : ℕ} (sz : U.pins.card ≤ n) :
    Template.Width (V := Vertices U R) n := by
  intro r; rw [Fintype.card_coe]; apply (card_le_card ?_).trans sz
  intro z hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz; exact U.pin_mem _ (sub he) _

theorem physical_proper (U : MesoPack.Table) {R : Finset ℂ} (sub : R ⊆ U.sites) (h : PairSimple U R) :
    (slotted U R h).Proper (physical U R) :=
  ⟨fun _ ↦ Subtype.val_injective,Subtype.val_injective,fun z ↦ U.distinct _ (sub z.property),
    fun z r ↦ (dist_comm ..).trans (U.incident _ (sub z.property) r)⟩

end Meso
end
end Audit104.FiberPacket
